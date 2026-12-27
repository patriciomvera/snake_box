import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 35736342700049)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458745999)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661834789) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322573461)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56630687948871) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933703852103) (.fork (leaf 44535120453641) (leaf 48933166964745)))) (.fork (.fork (leaf 48933703852101) (.fork (leaf 44535120437257) (leaf 48933703852041))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595131529) (leaf 128107132035209)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 114912724033677) (.fork (leaf 121509793800333) (leaf 130305886822541)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 61028331806791) (leaf 61029271347279)) (.fork (leaf 52232238784527) (.fork (leaf 61028197556295) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 46734814781461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))) (.fork (.fork (leaf 119311307415701) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426781003847))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551)))) (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 135805189939383) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4210959) (.fork (leaf 4227345) (leaf 4292881)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4325665)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687))))) (.fork (.fork (.fork (leaf 4358455) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4325717) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4309351))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4505989) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4407751) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x54947ff96a79130e0e8603b081e400f34879c079f59b4824a215251ffe5a934230812701cfc076003b921dd01ddf66d2092885494653a3ffcb49e852c0296814b814bc0e9603a603b580f240f9607cb81f440fa48fa703ea03eb81f5e0cae2d2a01f390fb48679028011b9c0a92da622d35a2918149c0524077fa1f0109840b8e25cb21566bb9c2618b4ba8aae02ac82ad872c08a0605b781672ae7c21dc1dfe89861cb022bee5afce58116de4b96452b0295c0a5207b8477fb3b083e0415e40fb485c52971b4a0a37d41525b4028b6f2d2521d0acf8c3ffcb4828e9f03ab21d601d6e5a422c8a075182e28ebb87ff968dd1db40ee643ba81de0b47285c51ded076e46133960ac88815251ffe5a3047dfa3f180fcb66d20a928fff2d04968a90c6059b40ff30fff2d1183fbc1f7c591403f4a2e1c7fb41525b39405496cda964bcb4165a0f6d0d01e1ac8a564510a928bc64653a18600c32061a07fb81794179c0500b02512bd2c5021fb10b8a3ffa171c0ffeb37d0fff061781f840ff807f86c8a03f590b8a3fee178e8fff2cde167d50be40be6061781d640fc207fc03fc36452a01567cd0f3364460a92d9ef43ca03cfec86c3ffcb3c48eda077321dd40ef059a8075f21308b228076e477b219e59e2c3ffcb3ac0fef03fc83ef81f7e59a803c2b64501ffe52ee422087e98200b6731104c0e9f075b94dbdb39a8c262a328751acd9874082a4b67251f8f66d20a928bc76cdf22f9c0c600ff7028015dc1184c07ec6a32d9bd895ed8a0acd9878882a4a3ffc110c073e03a101d551d5e0eb6028058a082a4a3ffcb3508e9f076d01e501f760fbe43f083f1c0a0160ba080284956c8622918156c0ab702ae16438b2f48414025081dd40eec049442a4a1400aee08c2603080555d0edc8ef646bf235fd0d8086c26971a14a414ac0cf6033e033ec0d00086603b423b391a1c0d27035501a981a2e0da6067f9207825a21467a4970401424aa15251ffe5944441302238111e04a204a301d590eb0075903ae14dbd0a0006546c78214a414ac074a43a4230982aaecec902ce01d451afc8d7f436124b44117cd2e3467b019f00d000dc74373221981a1c0d270353033fc1b5e06dc240f039b80e4c091742f0a178911ee0b9f0a110ea682a4a3ffcb222593c07f781400aee0d461b1e1054945e3b64d10be40c2f028015dc1184d500a0a92d92f2c9821f96c8f564b6c8ec15250fb3647a0a928bc7432a215e4a5c6b33446d7236bc1ccc5912431a018d41fee4321028057708280589682a4b64600fd407ec028057ab82a4b64511fee0500b15d0549428057e7895ed89682a4a1fd00a0162ce0a928500b1db12bd05e32329d1ffe58ed2c7f163fd185e0618030c818680eb00775b1d958fdaee107f4b1670fff2c7ca3b99b1ea3bda1ffe58f443fc23fed0cf363921ffe58f06c72219e6c7343ffc1fec8ebbaed50f3aa0ab07d503f103fdc0bca0bce2c090fef83fd03efec5f43ffcb1b88c2f03fc35dc1b1ba0c261fad0579a8070bc76c599633117ce075c03bc83fdc3f0ad7704733236bc1b5c58cd42bc8ccd2971c30983f6412551ffe58c3425003b990eea57704613150343b743ffcb1720fef07df95dc1184c054947ff81fa5149d4bde0802d8a0441314dbd184c151bb1450fff03aa01dc41fcc87f6b1410bc64653a3ffc0c300619030d01d600eea07d502f282f38b01e3fbe0eb052f70ea35896475381dc00f300fbb03ef03f9c0fea577046135463820022f19b0ea8817026281318131e0741075f81e441e4e0f3703cf151200f2ad879077ba1525149c07a16a2c351680b8a0a56078f34b8d0f1a8866197d09be82e314b8d0f428679aedf0bc64653b60e90bd0063103190319c0eb40eee03ec01f90b0760fd743ff219e4b0c40f0f4261016665afc15258d880877052716144b0788b6f04c3016709b82cdd44557036d80e682ed503e42e97cb12414a414ac07c843df31aac09c4c68d433d233dd19f48cf6033e033ec1a1c06a103530345ca5ec12d11fc82142a6e54170a52ad60c03ff41001b05c8409074b83a781d5c5770461301d411d74867902e2d79a85e32329dafee8bcf030c018640c340ee703ea81f880bca0bce2c0901e190984581a42bc83fe9171c05998cb307ea42e314b8d53cc86da46db01ce0200ccd22b01e07ea6bcb0ffa87fd219e4130c059902a4a309810ee0a4e03172ed510d948d9646cba2dbc19ec067c067d819e81a6c06950270a13897ee240f89a8957f043b501f300f9a57704613151707cf55f990af257e7420022f19157e056002b08309abca4309abb841001092885496bd5a205808c408c6046381db01db6d7706bdc01d790b8c04c22971aa7992aae86da46dd21de91afc8d7f46db036ec0cf20a5726e5b36d419ec067c039c039589d829f404767a1a840d4c0c862609814903dfe8a3643b3213780a946ad20a928a4e0aaba1de91afc867902e2833d8a5c68d0e04330245d09735b66af4e8abf03ee350f07e755e65af440fb7293d2170896355e7ca6100986a345579d433c87e6abcda17143f341f9916755062aee08fb743f32171496434b8e1f6e87e6433c95e2516de0b8e03c0a26180a92859c0527365182a4a2618aefa07814527021dcab0c94674368a33d81ab6059915ff0a5726e0a2ab80ab20a061d8fa16706de80db614bb4ee682ce04a79116cec1aaed35d920a928a5726da951610a483c7a1f6d4696080284954208825181d0d4e360802849542a4a3ffcadb08ce702a602a780aa20aa70a33a1b450da48da6467b019f019f60d0e069381a841ab60d760353033e80d80572d420a011840942073e03b083b990eec0779077b22618ae788b6f02e28ed529e6d5c200edcd2da44330fd947dfa15650270a13891d9caf0803b421d95a10e0502a60b570742bc92b1c76a88b6f2b85a2618ae42077a075d03ed81fdd4696ae3eb648895706546b8c95c590cbc0cbe0777d14c83b601f340fbd440e080084946b8421188118c07702b86a243c0b331ba60ebc9542122f0fff03aa81dc80b3340421ffe56f703fc01fe80eaa077203cd03e981f7e0fe603f4a3fd9a7d0d6f845b7d3eda6f4d2f784c30cc18add68e97074f03a9c1d5e0eb6075d24d5c0ea085c5a8310bc76b72a17c80ee80fd669818ffbab7015b890b834f36a5f687e5a79d076a03b601dc01dde077a476da1714167519160800854947ff95ad10814046103b501db00ee0077243ba03bbc130c56c5076da2ce8a8ca55a74527075e82a4a15e476a8877a6ac322dbc0cf20a46267522ab8149c0524029301d791d9e876664fe46588200a12551ffe5687420a0119408cc08cf0250012840e7c0761077321dd80ef209862b44215e472c08ef645b7819e4ad324ec746eb236d80e4a7e4e0a9285b9076fa29380b380bc76964236d80e3c0720039481cd08d808529052b01da194563b3aa8181dba178e865447ff959610be40cbf033001e700bd80bde03fc22618acf2538c1fad05791cb023fed16de06792b392291ab37c1525acdc8a4e02ce55a7878721670ab4e85494314814981ef6d65d46d7836b81bb42f9719a8b0b341bae86dc0397565a831481cb01ccc0616063f8ca6824aa19511ffe561a42e4017240b940ea703cc01f781fcc87f604c31586d0af2396047f722dbc0cf20bbf4723a1c910e4a872646d781b641b6c06dc06d7038f81c9e0e3b06eb01b98ac68059cac5b0a46052b814a414ac078443e2b28ac7bbd588c0f08859917cb82499124ed2f50d1e311f0140c1ea2178e85b907edaba118cb805f6431f017f82d454f643f4415251ffe55b62ad3a2918ac1c8f2703cd351200f2ad46505270ef782a4b5715130c5605474f0d2440ea0d46505270e7f8200a1525178ed5cb29e6b50c916de55e94563015940f9a07e505ed817c01f9c86790a0e8503c763e8a4e0292014981b6c078247c321ee90e3c4d172843049542a4a1951abb48530029903ed90cf20a4e029301e010f72d5db17cbc5f88dc30dae82a4b46950cf255d3621d27e15ab5e399a97c08aae02ac82818763ea97606db01cd2773415e4a80e55c743ecd45c82a4a293aa23c3ffc0ff4075507d303efc9bce857902a4a3ffc1fecd5b945c7c8b7a97722198a89751561ffe05982255956ac0b3807fa07d3546786d7829381b5c2f970f110fff03cd3512016741e56ab44559e475f81e440f3955520800880f074b83abeaaa556690ed807cd07e35554aa4f1565d0ee95276178e865447ff95619186c061c03fc23fed130c067923932166488f8121302e681789216e2c7aa8ec549d2ac0a261c0e85515a092a865447ff955510a620a66074b81e440f9807cd07d321f641f6cd43b44c31527da956067905b7955a114ae36b8450301e950b3311f20f00887702cc911f097e007a547af25a88aaba05cd02271ad782e6811380bc48e475b16a36bc15bc0dfb270435f587ff955140ff4075503cd03ef81f7e4de747fb350ed0af253e845b794b8d10cd5126130c552f455f83a781e4e07e507e7350eda93e867905b78166488f80f4e45031351114ae0529052b01e091f0cca2b0f750bc7432a354050c680635031b03ad81e7c0fc705ed02f7c1ffcd43b433c82dbc887488662a8981fb1aa308a5717cba405e66dc1e210b7207f143149107d9be415e4a8ca333443c4236b91b5e0e3a0733074250ca08529052b02c180f928f7e5a428fb0025a34c1e0800d4f74204010241d74c4ab6a1da19e416de46456c91040045e3353310ac0056102b1017a8101c07e6433c953a116de0b8e02e28d9343c0d53988c8a3ede0af205992a6901e0510ee333f4cd43127918760d5f4ecb230fc0d000c4f03d3234b82c44508842712156189bc295c9ae49622462787658a0ae2bfea9564aed29bd34dc4a93ed1a5433c8166466b2311f2a5fa243c5f2f067e83ee88662a5722ad80aac37bb02e6817891c8e8daf2a3c8eef4a96085b92a5787b2877db06060b8d062c83024171a111040045e3215e4a93e84c502630263c0f4285c52a2c34ac910cccc0ea79c8b6fa8770400424a23ffc08140816023102318118e093703b001da80ed8077247778201c0ef4d43b44c3019e416de54876322c29e9d8facd6452ec0db61aab03b6d95b0c6e944330be5c0b720ede593d951dd156c0556a12b2b85845b0fff02cc112aca8e2859c0ee5546f44c3d45687ff951b10b383e9a0b380fff03fd01e681f7c0fbf059bcde782e301106971c1fa10b834a021ffe0a56029481ef190781f1a0f9853081f6d07a14294815e40b8b4bde0f2941560a928fff077303e981fec878569f42295c171e4ddb946f05494527137f697bc15e6563c2f1da7a6867902e2950f117ce1f8543c434b8d1ccc901753cd53daa6110fff2a14215e4a85454355cb00ee687ff950c972c01dca1ffe50551cb001fe00ff40fa607df83f9a6f3c3ffc72c01d561ffe5417439f01d081d2e0e9e075381d551d5e0eb603a823ae98956867902e281660130d1916092a8fff29f294154a79ad40b4250012841dcc877604c302ce9a9bc3ffca80c8fbf47e301f969edc3ffca802d38c0ff109868e3546378e4d0fff29fd03fb81fec8fb628d2b4f199cdc19511ffe53ed432f01fe90cf205c52971b4f180f108a5714f333ad0fc2c3ffca7b2530807d314f181ffe53d6452b878587ff811840ed4077003b921dd01dde0edb43bd2171652ac3f390b8b471a1ffe0fe669840fee87ff94f481fecb39ba34b0fff297bb4be40b8a1e16a38d4a021ffe07e943ee03f580fd0076e03f6537287ff8d740a77a0ff647ff14de90af205c128e3527a87ff94ed50f9a0fa643ec94de976a805c5a5cf0bc7432a23ffca73e8be7031a018d40ff4867904c30ed50a70e87ec42e294b8d10cc33345a5a036b90f928daf0294b2ea87ff94e60a6fa3b5407df9379d170f4e2a1ffe098607df9379d76a839644377236d80db4333405c3d2ee83acd36f87fda2cea9bdd4b8d10cc39719d650bc7432a34675a6fa8be7031a018d80fd885c51acc52e39f96a17169bd417163934152572c007dc07eb01fa00f2c07500280149e916de05c2a32f0401424aa3ffc08240826044302238111e04a2073f01d300eac8758075b81d70a6b68b6f29ae215e5cb0417043a8c15250a00533d42cc016640800849442a4a1d45a59c8866075db4cfc9d668a570294829580e80874a43a432d447dfa4ec91a428519c25a251ee596cc87782a4a293a751d4cb00ea2d2e3443303aed0a92844103a0229389d64c1810294829580e9487485f7e91986346c3aed0cf20986298d81d0114ae46e61f7481670a6425310a63f05494293388ca0c581d15140c35b8117d0549443b8293883024bdc07472140876a8859c02dc929507534519d0da28da6467b033ec1a4e0d5b0360501082e2d280a8f7211a05ab42a1c7ed63b1e092a85c5297da25180eb2075c2971acca6759d4b9ca5d345320af20b8f2759d2e3a704854982a4a29380a4c052403c223ddd20241f161ffe07f803fd03f98a5b41fa60fe807f6a5010fff07d321f580fb34abe0ca88fff296d232f80eb8077903fd22ce8130d10ea1ffe0b37296a21d301dac474e0fa50fff296723adc0ef007d828f787f987ff94b250eb0077523a70fefa954d2c4832a21c940e703cd221b70401424aa3ffca570888e0447811200eac845e46e3a1b918e321b961ffe52ac295901dc81dcc079aa525049563a72128237dc1da80f2207cca5010fff039f11d383aac3ffc15740abb2950222180e7c0e9703aaafbbc75d412551ffe529b42500d4dc77343ffca50c5295474301e447e701e6a1ffe529003ab03e981f7d233a0802849563a722238111e0448045da1b910db20e2f8df30fff073f01da87ebc1dca1ffe0b3a0fa5527a43f4349f0166d1d3a166c4711a353527547cf23ed90cf209867767514c02ce01525a3c6c70e0527012510a928986290322198a48692c64aaba18400cf20d7e46bfa1b010d848cf6033e033ec0d000d0e069381aa80d4c0d17067f84b44763ea97606db01cd0a48c4d454294829581f0e8f76640f0245d08f0047a049da831e410c2ab80ab20ab6a3eb3f2d69059489882349aad259021568200c8e6e439ca1ce91b5e06dc06dd8371c0de006fa037c8377ca2ba07b142729385477640c4f27c7018b51e9e8c3b3c4b0400424a215250cf24d454294829581f0e8f76676492d4479a0b48509688349da3dc8cf602350122411ae06a5049da103114fc09af02aa2283c28cc28180a040f4f43d8b38567c753051258c9557433c835fd0cf80d3a1e252ec7d623e297606db01cd0a3e84d44455701564140d3b9a156c0529045fa3e1d113e90de130cfd7a0800849442a4b2d4479a0b485034a21a590cf80cfe0351474284c31464c1e0cb35919f9236d81bac073402a4b46950cf20a5726e0a15645f2e092644770ec187894d1c747c3a30782aae85240329235fd190c067c9ddf3ba595b1040145e3a3ffc158c0ac702b281f340fbc0fbf440f01f71a3680782426102cd895be8441055d944784878b9b4130c3b1f46db037381c4c071e03968fc210cf2d54a092a865442e401726389c3ff81f9c0ffba32b0ffe07e703fec1fb485c1a3270ffe07e703fec1fb487f245bf519487ed24b19d0342618a3188b3a1faf2ccd10db48db6039c0401a6ea43f69257a514c28aaa2198258c3f2d68ac145c0891085b9208d216e8a2e6859802be015e8355a4b344281028181edc8f5a5dd911c8a4f24fd8c0b381aad9669055a055d8401994880e6e439c21ce90f128daf06db036ec82348dc7037801b681bbe059925f803db9092a859c02e6924a469e642d20a928a4e25261d4382a4a4b187e5ac29d4523029380a4c1d4356f9449682a4a339c0a980a9e02a88519d0da286d246d3233d80cf80cfb069381a841ab60d760353033e80d80510307fd83ff81f9c511304c30555c7e5ad12f28080fda82bc82ce8a22c4b4c689322198088207895707bf698814236d80db451211e6d3f69820022f191ffe235a03c4a2de916f6b48f029403dfda0d61f2a156c51084433343882cc0315c130c3f2d688314420a214c6fa02cc8fda82cc944107ed414082aca3dba15f635b41fb547513e6d0bc7432a343110be40c36061b8187018741557287321660a1ec99dc8e4915651e6d0fd9409c484e143da23e3d1ef68997026a1421c150e0f564280814e021a213baa0200fd644c302ce8a1ae8866199a2559409c484e1436d21ed1a10e0db6028132e3a863a8d6877562e0f1fb28138909c287b447c7a3ded5e0a5087028102a1c1eaca34b34a30f0e452b8d084e4c42f1d0ca8d09f45f3818d418dc0986285781e212aae235a1dd58b83c7eca04e143db21f255e0a04d41afdacb28fc2c295c3f0a8e66439b236bc1b760dae06ed01bb05f2e443a59a882ce81efc87ec4aaba2e78aab9421546b43bab17078fd9409c484e157829421e844412550b9a412742f12391d1b5e0dda1bdd8d8e06c7404a45afaa1768925c5a8a7e5c10018ca02f1a08008bc6683c2261833b822e71e6d0138909c295651782935fd8ca05a8a08008bc647ff826187e5a8b7a45bdb419114ae0a561e6ca1df97dfab31904dfa1064133e040c45eb21919f75d35fd0a04506002ce505b8200a2f1d158c0ac7256f8782a82b01ec51e0c956544332dcea759c7558200a2f1d1ffe041502640132409940996074381d881e4c0799079b23cec0f40040e0208017b80be2503945b7940f00f4485c51cb00796861301e890b8a1e5a092885496808a555d0c2007a246bf235fd0d8086c2467b019f019f6068006870349c0d4206a6068b833fc99b44fcf45230295c0a520a5603be23c7d0f1ca35a096892078122e8478023d024ed418e053504df2145850b41672806c677009c2bcda97a14fcf452302ad8156e055c02ab015600f44bf2d452b814a414ac077c478fa1e399d9212d1244593f600f18cff725158796988f8ced813ec8c46032a33fa510cc235a4d9707cd437080f164330a19b25214f3417dfa4b510693a1a510d2a8cf6033e033ec1a5e0d3606cb8271c0c5abef7061d8c34c78b415250a7c04d52391040547ea485544693a14d0d7447e2c0f44cfca427f0261a6bfc15259f660796461313ef5149c077c42610503c9f7e8db69ba90e0707074c8484c31335d140c0502078b21e310b3210ac0a9b86771a0cc15e48c708db606eb0381c1c1c0710071301cd0130c4cd74557015649ef48866279f05c459ef6844103be338549f1c8c1e0aaba19491afe86c0433e033ec0d4c0da60a339329c1e3e864d02bc015a82c24dbb528c847221dd90349d0d2894670627833d80cf8062d4697835f81a6c0c3e061f92745732e12d935130a061e2d1711462793cf5140c0f16679f13d3c0ef88926447713d9966ee8fff060f0327c7e5a8a3f078fafd04167c2dee0ca28ca6428903218183c078e5ee8013307c164ef405e32f8740c5a8f1f461f0193417ac8f2f44d7015d0137e860849a18d27a6e993d201e3e8a3f4326815e00ad416160a92853e026a932dd9d92235a443784b440cf4ade537813e980a930549450303c599e0ebe98278e81df1689c954e060f0555d9c2a0b0e4329235f91afe86c04360a15e1190c0cf6033e033ec19fc064d069381aa80d4c0da6035003c7d28cf3246121e092644770cddd0a928bc6460f0327c2a6e3dd02367228fc0c5cc182478fa30f80a980a9e05538135417ac8646947905494328a32990a240c86060f01e392a6e05261a270d0650ef889265ee8023b883049092677721356361c519d0da49464433e13bb90d4cfdb20da28da6467b033ec1a4e06a1067d034fdedec2f1d0ca885cd02f12391d0e488daf036c837680e280e6e073d01bc41c5e0e5e073b816246db848d302c622c790cc2856e045b0435d0becc720574582ed8a7b4345d5cd8b8a20802849542328119870163afa0b752daa080284954583832991ccc873646d7836ec1b5c06ec14f32119408cce02e59d236ba10cc0401424aa3ffc9caa888e04478112009440e86074f81d59103e0679059b13a8808821d020a928ca7432a339d5183c24354727a1ca51b5e0db606e38391c1ccc073804c3022f9140c05e142f1214080e8a85d50747251909c2a47221b76aeec828ce0d27434a233d80cf80d7e036a834d893a2854a0537819690cd80c4e066fa1985190c7f469ce2ae8446db01c6237cc19519cb68e4f439421ca51b5e06d906db01c441c8e0e66070f81ce00ca48ca659b5831e80bbc866142d2819240af016128df28e2e438c236bc1b6c0e6e9c27065447ff939290cf20cef033b03e980cc2873846db01b6999a412550ca8ce0c67082243c9c224e0e4298814c80f98093f059b01525178eb334443d826181b5c86d846dd27d011b5e06d906dd832181c2c07110723839980dd00def03830395865c485e1521a81408194c8f5e670c01f050a7c04d50b4506c800fa08c9705b3017d90c0216120c98064d04dd14a782a4a2a9e65ec7cd15d16fb5e0f23383a9c1c84410f010b3a04c3257187ff83e989c0accd208f085020802842c042b04fa836d236e91b6c0dbb039c0395866ba24359b53049442a4a3ffc0a520a5603e321ef17dfa4b5117140f34125a206966429a33f811ee0689048bb379108d478460a520a567ed10fff03f4b28d9119c329d1ffe0a5603de2f34190a69015032d2191571e4a7999b6a86da45578156815760db69477347356650c570a33a1b451b4c8cf6067d8349c19f52e6214aeccba0928850c42350235c1276908f468b219f00d4cfe0a178c8ca765a6335fd0bd005e90318818c818cc0c6703ad03bba6cfc195153ccac0e46d721b693e808daf06db032581ccc0738100f866186d721b691b749f4046d7836d81b760e66039c039597484cc501fae859c236212f7876028f0f42cc815250ca88a4e043b816e40fe0859c265f86ab47d9e8db60380038380e400734174231a040f90ba5f03dab1b2c8d760661632fc5ea820022f199a924d45455f815800ac2056203a701e501f2c07e00407015250a000456198a03edd184c054942ce0cd6497bc07814527021dc9ac64d4b1ebf05495d142deec352292a302cc8ccf114ce0555057fa19d4777a8d5b4357236bc19ec0cfb072381a080d640d5606cb817850baabe5a0b320c4f427f098703c803c9c66292bb6257a040145e3b2e5899d48ac60563815941d3c076c03f10207817b605f02695216607d9e8db606e7038980e3c059903ee2facd9a5604410f05090f6aa54cf11f96b3475121e059c1f67b34841b6c35540fb93ecf46db01c780e412b5e0f04cd1903ee2110631b415e49a2134320a928526029201ee91f0cc5bd0473380b83148ec7d1b6c072d0c2d049542ce0ec7d6a9a0db60951837580e683ee9032926fdd092a88660a078129199f40f864326c5bb82a4a14907dfa146720b2911f00f609222022a08be860f133ac7d9e8db60713016122ce43099736c1005178ecc744264013240994099603a101d801e74040e0208017b80be2059c99af062999b30c267dd5072c07331fd09f67a36d80db40dce06eb0381c1c1c0710039681cd09934890f264e01e590ca886290613018587e5a86524653216e41e5eae7e473730fa632bc15250a9c12d144bb0b9d82aae55c60a9284d50b45132bd0a9c12d144bb130557145329c09c2befd25a88eec81a4e8cf60697c0b1860f0555d0ca48d7e4360a321819ec0cfe069381aa80d4132460ad405cd8e1b077c6645a110446961b2e04932249d37e64aea7cdf0549426a814f80a3489be5fa1055483cb23098281e05992642131ed10cd2b82092a85494292014981e3e878e5f800129111befbfa83024bd720c583c5982e2078c422734b2a5f0130450b303ecf46db01b681b9c0dd60380038381c6e071e039481cd098b64c5d262f03c195f2e09264493a6fce570c243e62d4aca498b4cc8266281d4266280549476d81fa8149c4c4a443308d6919f48cff467d81a001b4c06c20a338555e578530dd18ae14674368a36997dfa0cf6067d83e1d1a4e0cfa0360055947eca0f765e25318e56f764c30984b4c340d9712ff65784deec984ac65725de2e93824aa2f1d0c9a2db55d36a305c120e04a44920a155428ae6a5a092a8bc7432a303188dc885f6463d017340bc48e4746d7837681cdc0e7a025232e725f14b9d8aabd0529f96c2f1d7d6a195266280750076d81fa8980c890f2604a3079d7cc16703aa096f45f2f054947832293897de886625fda39b91b5e0e473f270729039a4bf19d8fa167066b2297606db01cd097e2418125ee0ef083d8c3079748d06064db4f129763e859c1b640dcd47432350146db017851e9e873409f6a3079a2741ca40e68ba460af2059997b33ecf58ceb95c885404b44978926c696be4bcf742f14674368afbf419ec0d2706ad813859732138a8dca059c1f67a36d80db40dce071b81c780e52073425df4b978a33a1b451b4c8cf6067d8349de32d2eb95d08840142e68deec0bc4b638232b81c91082c86d9042b838bc1cee4b5e464fc457824aa2f1d0ca8859e02e68deec0bc4c4a94723a31e80c7c0daf02fb237681cdc0e7a025232b210cc28bb6054792549fe346e183603bab86133f2d824a2329d0a5a052e052f03a580ed2079207cb83e9c195c331403e732e11970a857e057dbf2da5af953e859f0166496be0eff42a4a19518dce3f2d4527016e41f3e859c1f67a36d80e682e8465b481f0196d407b8463f9197c888e864a0330ab92a32bd19bc20042f1d5e42864d10782305c18f40c7f0d4b24e550a8ab92a121f291608028654486bb111d5ece90a102b701928163e8661441f92b290a74844a0d548d56467b033ec0cf4f38295fe87a203ed015250fcc07a1075d01de81f9c0ffa03ff0140096040fda42ce0fb3d1b6c06da17cb84b18892c9d431f96b04690802849542e6817891c8e8daf06ed0deec6c7005990252210596c7405da0925b29510a8c12215a270f6e859b46fa82e6815250a00059c0d56817891c8e8daf06ed03798080284955b1c0deec082c84a45b1d0215c0bb44a54637bb1bb4089c054607c3a3d3d0f62ae28239104b4608ac2ce86668930e7d9f07a203d092bbc1f9c07e602a4a3ae81ff407fe07ed214008b8692c61f96b0a1a08d50a75f96c15e48c6cfd7a08008817256387958200a2f1d95c284c80265010400be21c054da69bb791a3234aa56e854983ee2b9b5e7d414000b3805cd22ddb292c2f150a75f57419510b720fba596792b380bc485a84723a31e8a2dc19510b9c0b9e232b8661824aa12a023b42dbd748c1001178c8fff04c381314098c098e04c781d041d0c0ebf03b081e441e4e079803cd23cdc0f38079e079f010100bcc07a1433c830980a9292bd25532154428ce86d1467b0349d983426180a92ca9625492156495300ef745c7069d50a480f1e42ce0cd645f2eec1a0a928a4e34eb0a46052b8cc0d10ee3bde0b324a5f19832349d0d2886954697233d80cf80cfb034001a280da206a206ad035581b2e0d5f062f2317d94ba887709689296c0b384a7745b7b67b9f67a36d80e684a7217c405828653a16e41e5cae84653323318187e066603c52285c0f1ac6bc7f170ca74d44819691e2e8cde16ff8e87078f41525149c0ef745c73af982a4a329d14f6055443330b99c32d42619f96c22f90ca88dc74373236bc0db80e6e03933cd3a52244968723a1c951b5e0db606ed0375a24bc2e1a310440198b6afcda194e867a467d233d819f606ca6d09462b0a9306ee038601ce08c5ce5ca0a481f1a1ffe3b5445b7928a9148c0a57052b014a40f0a87bc43e3221de241c15251ffe49e565118cd74943484c1916f0e6e439c21ce91b5e0db606dd81ba40db40ddf91b74a1002a4a3ffc149c0524029301e150f8c87bc57cbb99186d7236dd1b5e06dc071d039980e38054947ff829380a48052603c2a1f190f788c7f0473019458dc8864d91af0bc743268241893e42f9704933188d0dd29f6c460bac2085e3a36b90db09f6546d781b6417ae06e9073301c188dc88492450fa11082ccc9c982a4adbb528c80d27434a233d80cf8068a06bf034d81b0e0d9e09689274514de0534063b8a560732f03d60a928ca742aa215040cb48c3f0316a64f483d43ffc9246078542dc81fb9937084b902af0e5910ddc8db6043b9060488f849b103d4b261c7b3525e091ad26d2215012d193630fff24d10f3887b341525194ebbe123910317d18bc9040031292695208606661fdc13718653a19697de28856092a8fff043b9060488f807a964c3a36d80ddc070c039c01cf01cf6498a42aa829d80a701a9a425221ef10c940bb7173e07428673412550ca8c97a157d0fff039a0ba1182043f8b03e321ef15cb4c6e2573e0f3410c4810437f710546054748d187ff82abc0ab40abb19aea19d872f00e6e4737a1ce10e72873a46d781b641b6c06dc06dd81bc00e0406fe0383038fc0e440e5f036d01c000df20ddf1f7484b3492a407a942720d13877880f66462f324a5a2fc1138092a8fff1e7103d99925208ba649b01291928207c643268241c2b2e052059cc91bc4282d1b895cb48c460312027e909a804e1434aafee119f60d9720870401424aa18a4093c48cc05dd0105910ae042c021682db913f48c970c510401424aa229c08a80416646604a4848781304923a85ac07ff82cfa24fc3ffc0fdc85b824728cd7491ac48fe44330be5d1b5c86da46dba36bc1b6c06dc223e106040e040e16037701c040f529dfc07ff815c082e219a847b3306598dd02e7c0f790fff197b08c6488f807a94227022e9113e1dfc1f74815c027fa99dc0cd423118189e056620cb23d995cf83a0f43de236d818fe08e659ff0e6e439c21ce91b5e0db606dd81ba40db40ddf17cbb1f782a4a3ffc916eaf97916d059e8b850fff0503111f03d4c31e842251b920948866145d32e8587ff923287fb42e9808e887960a92c8ac19ae9230091868ab7028048a582a4a14008eb520560a928fff052310b1066f0c2b706db01bb8916c0a4e0f0b0401424aa15251ffe462e19a882499124e87bc4523c7ee873721ce11b5e0db6038881b680e52d6e60a928fff244c229180a4c0a4e21620cde10f788785615b836d80ddccd461ffe4815455b0295c14ac052903c2a1ef10f8cc83c171404b44910c946746d32fbf519f60cfa46b50400424a2152590de34851e683214d0d2a8696447b833ec19fc0d5603448245d11ae046a0206224ed135e0a7e0ce72283c2aa415251ffe235a433d233d80d54486102aa214f81ecc9aed6327036d80db51caa0928854947ff814d00a6a07a9449da7cd5095c0dc74372a67bc1b5e0db68e57040042a4a3ffc690a3cd05cb8a1a510d2a8696433e033ec19fc06a206ab01a240d780b76446d0245d08f40478020631cf082cc15252aae861006bf235fd0d8086c2467b019f019f6068006870349c0d5406a6068b8369819fe12d10a3388d68903c0917423d011e0418e105944df214d4145e155208008494446b811a80818893b44d7866ad0a1026fa1ffe42c419bc30adc1b6c06e5037701c300e2a0718039c11de88fe28c1e0aaba32990ca48d7f4361232180cf806800353033fc8fe4b53007b331fd80f8c8c960326339987ff8fdb1672a08f70fdd0fff8fdf0fff23f690b143c2c7df83e3415251ffe476c1a9803d998e443bb223d5a8d6919ee8cfa433e033ec189e0d3a036b0345c0d300da60316a4b448fa607c6426a814f881c213d60a928ca7432a23ffc8f1c47c6464301934192c07ee4330a19888ddc196a194e865447ff819450ca4a435461381ca10e5486d9036e037bc0e0c070123d7a1415143c0c7b055f21985140c066c09c407a98200a1481147e84301375040147ff91de00f8cc78a23c711e250ad40c7a031f053c40ca4a43546138393d0e50872a46d781b640db8071106f781c180e020585428281481147e84311375049545570151025be89fe18fe0ca64328a90d50c28064d0727a1ca929e28daf036e038e80e38059e02b5017482d443999856a1cd61ffe2e28096891dc835181f358edf0fff0281028181ecc87a96391411587ff8519d0da28da6467b033ec1a4e0cfa03600eeac46b42e0f07b32138509c487c65fac851103de41578156e337846db01bb9cb2419e48e6ac638455bbf5f99ac836d81c4d1bf6092ac73844a391d250cf23eda1f6c898619bba90d51c9e8daf0388b45383448245d08f404780206224ed133c053502aa2145450b51ca4130c4727424aa19517dda85c802f12391d0e4a8daf06db036b81c9e0e266b73055e033c83fb9faf43ffc0ff08986238dc71a83552eec06ab41255705284a45a028116498442aedaa5c1736286c36bc0db20db60727838bc1c4cfcba177c855e0bbd0e4746d7836b999a51bea37f417893db687245b16a1b64089a044e072f019510c5212a8031124dc10cd4051208ed09867e71373508033cd784c3353784c3347982e6815a82c6c1255177e8e4746d7837681bccfb860802b8211f68841682a0c62f824aa12916c7405da269546200ebd0c7f7dbf0c260f9d3ee933b9461f0ea10ca6507846d2a36a0ca78368a1b491b4c8cf6033e033ec1a4e0d2603600138909c29564231f84da9f7e8519e33042f1d0c5205f64d68861687ff8fcb58be22dea0c9406515bcdade450bb20e7a45a3b32c86130fd782a4a15304288519e5d08c5c202fb2325e31241934dd44fe2c0f7cc69c23558138909c2c68d433d233d81a1c06a103650317918be8c46061dbfab82002349d0d288696467b019f019fc067a034501a940d44068909688fe417f04b9420a92854c055391a308d1a8d27434a21a5919ec067c067f01a280d4a06a20344c6829ceb8400833d233dd19f48cf6033e033ec1a1c06a103530345c2ca0fe4208028654576aa193474da848402aa815140ca28416463d031fc272a866162f522e780898047472f734851e682349d0d288cf6033e01a940d440d9e22f9a235c0912040c44d785198a33b1119727865a85e3a31ec0a74fe22178e8c97060b05b4a31007ea82ccc5bb824aa39b90e748daf06dd8391c1bbe4e5e099c04cd49530e4f4394a39591b5e0db606dd8371c0ddc0dba34892b3246db01b681c4c0729199a2baf820022f19085404d9057fa2fdc5eb4fb1868e6cfca166c3f5a08028bc7456302b1c0fbc0fc61f8b07dc82eb0cdf824aa25e812fc12920a3886a54353233d80cf806aa03691985860b05b690f2085345c36ba4e8c3c8c2689570495432a317d90a5805300298814c80ed4079103ea81f601f6c8679052b917f510cc0c2602a4abe5d1b5c8daf038103858157c8502050303d790f4a95371a0ca14980f7288e66a1b05cd22dda7e491c8eb2e90e4b08e6063f9fcea2df917b47e6d178a590e063a461b0d76467b01b4428ce89fa8b94c5e162da900685e32329d0c620bc64653a319c0f7caf301eaf05cd89f745d4032a2be5d1b5c86da4d56a36bc1b6c08b7037801bb80e7044930cc305d917cba1b610db49aad436c836d808b40de70848c5c6a2dda19e419dc06788b750495437701c9624a4309a24b42f1d0c7c224116ad0ffb433cc4a5824aa1242245c17362da516e01f6cfcda1f6c06544330ac67439c5163d183c45b0461345208200a12558b54888e02240309a2b342f1d0ca8c5a445f3032fc0cc1129608028bc762cca2b18158e07cd03ef1166c184c1f72166c14d70b090c2622c9116510fd0b3d51fdd453407cf44fb83cb2fba80882cdde092a86546255915c50b9205ca05cb01d500f3207de03fa01fd8196e0bbf439221c950db20db60717838ec1cbc0dd602ce112a01fdc8a572254a249d0c7c0b4f6e550401424ab15490824082604470223c089004a203ac81d722b1c1d450ad40b36227f059c02f12436d0e48872646db03aed0db206dc039a0295c1c5e0e5e037302c79117c8a066db90654629523c980f9a07d603ec819700b3805e24723a1c910e4a8daf036c836d80e280e360717838ec1cbc0dd602cf112a01f6c8a572254a249d0c7c0b4f02c4b72a859b017891c8e872546d7836d81b5c0e4f07130a7999a9c1005178ec5072286914808a328ac6056381f710882fc5a178e8654431a018d80fd8b35f459b438c8200a2f1d89f6841002f881e597dd4056a086da36d80e20057879f50bc7432a230d80c380fd6459b35b585e3a15e48a068be6894b44ff44c383c9c1e7d13ee89ea8abf03ca03f1c0b383b1f6254036d86a028dd6834b44b72278113b91e7e07e489630f3a03f144b1a25c9130d89c4859c1d8fa17891b6c0724438f01b641c5e0e5e6d330bc74314912c50ec0079202f7017c41e5e859c1d8fa17891b6c0e47439221cb40e68061606d781b64194c871407178397818f405891b95215c07dd21dfc02b306770cd441670763e85e246db01c910e3c06d90717839786d33125a14ae0fce892d0ffe452b874250e688db603929f92a25701ff81ff5125a14ae059c22542dce875701d699504cd8086bc16705f2ea0ef0bc50bc7432a217c8186c061c02ce36b0913f05bc820022f190ac0056107cb01f8066783ede3e18125676a8c48988fb13ac177f0495432a232d80b9c333742ed012910a78866a11fe13ac0b530ffb03d101e255f2e86da46db3b1f9a428f3415cf80d27467b01665f7041e8a23dcfc4a208d116888dc8ffb214ea1de80f1287da02cc8fba40a5014674cee0fbf43e54167088d6059988cd0bc7432a230d80c3836b01e1d429d43bd01e250fb42c394a33afba40a040a060cee03db928c83d6a3a868ffb165d33f485e3a19510c520720039681cd00ca48bfb030b22f78182c05b645b72176418f40b47273344434328a17683dc81cd2092a8651473321cd11b5e0db606ed01c94396c12920a928bc7432a218c00c680635031b031b819760eb6077783cf81f5e0fc707fb82f6817be0cba220801fb13f0c4423427f441c87ff218a40cf2102146db01cb40e68d42a156c0502050301ed90f588c26220901e21149c0599689d42cd3f0b19dc83170495618e10e4587e687114713236bc1b6c06e106ed01b940e4a440021aa212911576682e08028495424f10fdd085c381e445da2aec12ae178a27c008bb42302140822ac12553f0c43d0424f10f7887c68aae055b0140887ce8daf07239cb686e7837b80e0a35f4090b04014810a36d80db44335082d0401421890e2c161cc3d50810a6fcc1b6c071e86450629055b019440c2ac38a0e5b0495431490ea1877e8967025a817850e4a872646db01b700e5a07340373022fd156c06510c2b0401424aa12911bb48ddb4377236bc0db20db606e38391c0dd006da02f0a178987588431021710e382c2c1005090c841645b393a98200a1255161e8b0e421890e691b5e0e4702f0a12d416ce04a4424324cc86edc1005092a8dae06ed03878082c84a461960108493950e2115760ab6871b0b16117735a33f0b35311c77073446db01c94e5b50dc11b5c86d8436d236bc0db20db606e381c441c8e0e1f071f81bb8117e8460422681255094888a604b7016d4177c8578058b0585a18ca19e4868c435421b1018a486c608bf42302d8e985d88daf039606159ad106e48200a1255081a0ad7044b8161508c08dc746d7837681c3c0e3e025227e502bc410050e2287124713236bc0db20db6071d81b94117e84605b1d21084107e2d5a092a849e0200b0cd4082c943f46e3a1b991b5e06dc071f01c840e4c05d005df30cb40b6c2eee0894046046e3a36bc0e2805d0056b81624a25415d85ddc12551b8e86e646d781b701bb407260252217850bb50c7e173c74e2183c06501ffd04014206815e09d4d0c59156c055c0810a36d80e3ccd7e85d08abb033c90bed860a092761870cbd8d1e412551b5c86da46d7836d81b8e06ee045fafc88230412550dd28dd646d7836d80dca08bf42302e07812ce4f820c5209264374a37591bae8daf06db01b701b5c06e5071381cb8117e8460430a81005161e8b0e4210b406a1668194485c009264493acffd1b5c90b067f90495431481ba51bac8dd746d7836d80db80dda03928389c0e5c05e142f121854161e85d0058b0498c252412550e6887364e83a36d81b76072503761cf6a158892685e3a36b91b749f4046d7836ec0e220e56121a82c3d161c8ad6030605f68374a375d1b5e06dc07278389dadcc1005854a0416444b90a84124e86e946eba36bc0db80e4f071392bc8200a1255085c08fe70450495444b82378939c166476dc10010928c1f7423102318118e049c077383bb8100e04060497012641db69f0302cc9098d2a848877057b821d884761f04850b059c824f0bc643bd30a0017acac7a58730ca7432a230180c480c5e436521b3119ec0cfe035481b140da22ede432a8198857c28c86030421360135c0ecf43b222a18192c050205439077d0cc28a677305422a02a4a329d1ffe327b211d01d79847642422105308880c480c5e4365236591b2e86cc467b019f019f60cfe0354835f80da20695068f8355c5d302ede4271212f00caa131534ff0ab6029403b3d84443fb80270a135611747c1166b416e40ef48ede6119abaa033ac3a191d8d422d455b014a41d9ea3641d140764a105230180b38ac360b34422603af2fcda111cfcdd1a1c9d3e0d111f0484433ed53e010ca7566b077f08414862402b88317915fe86ca46cb233d80cf806b0035f01b441ab42ede432a83ffc0b10056960d7216e02ec42f19194e8bd65fdc035f90d8084e2467b033ec0d2006a103650369818beaede466301998187e1add09a304944653b052883a2852d029703e9c1f5c0498049b01f391dfebf361bb39076408ac41db467b019e81afc41df467f01a586caeb0e60a928fff068f8355c9e5c15251fff074e0a928fff0cee221d80cf48cf6068f01aa89e5d070d1fae8f0f5f9b1071533b8867a467b01b280ffcba14496e16249db20fde561cc2f19194ec17060d6218600c3405e505e704ec90f0cbfb80365236591b2e8cf6033e033ec0cf40d360cee0fcda004c189046348636830041a442ce0cfc91b6c0dd61d0b22ada0a5c17340b3835014b49216660c34fba433b8417120c585a8879a8c1971d140efb852bac39820022f1918be8c5e5f70217e00c480cf61fdc01ab07fbc138a178c8ca75de20baa06122c152215819d54cee0ef102a6eba9a7f7a2f1a15761006473721ce11b5e0db6037481b680b323ee90cee105c40b381a4e1a3c0efb9df092dc83f503c197e6c4161455b014a01f0ec16742cc3a169f748f129189e0c5e43652fd5c6cbcb0e50ab2050203d8b053c21580a0607a7a54dc6832aea643652365d19ec0cfb034e01a54189eef1a0b3033f246db037587e2a249e178c8bc75fd81048546b48877033d233fd0fd407ce067b01a000d9406c207ed219e47894954e42cc0313c0c5aa97619f9302cc1b6c0bd6471b81c78180c05f660633049d156c0a061e108f4f832a26cb86d90350142f0a2e7ca115041c822c8abb080323fe88230bf5b79c50fda42dc87f287b721670db7d043c7ed415250a7c04d502aa229b80a685e260b740ffa03ed01664800692d148540fd8de6a419e481f88fa703e721672080c2a1dd0e417346a02850203d72eec896e502910b3040f642cc87ea8b11a2819fb9416660704152509c28d27434aafee119ec0cfb0312834bc0d3806c506cf81b441aac062d4304302c40c9085410d1b24b642aa42f1d81868c061e25226b8776404e14693a1a5519ec0cfb0345034bc0da20d5614bb0cfc925a240b102fb236d81f0e8e37038f014a45b6a059e031f017359b0502f87f7004e15e252e65e05942f19817004e242fc8f12977644d8e0d2a8cfb06cb8f12926c68c3e20020f4f82a4a329d09aa053e02aa3029c0cb49a89462704b64316c1525202a0a6f333f402d03f50ceac80c2345c203a2baa01e9ec0934693a1a5519ec0cfb06bf01b441b2e10927895040045e32138909c2ae0b09d70265c0bf2099f07c3a103118beaf0807bb21358085006ca46cba14e00f628cf6067d81404150e068a034404e1425a209174234031fc513c1525178c8ca75fdc02f5909c28d7e4360233d819f606aa03650345c18be8c5e49688f12926a289e77d6d0400424a22f190bc83ed52017031795ca81df30365236591b2ebbb21de2033d80cf80cfb03d8a3d3d0d0406920359035f80d8a06d1034881a200d2a05010271213855c1e3313026a0fd641f0eaf080268a3dd9150e0837029c0245d730408ee1f5d2193477308fcf425882d696e241895e2542f190b74401953459009525a2ae545fdd068a9a2e04b45178c868a468ba669d19ec0cfb069381b0009c2bfda17ad0bc64653b000d0c30061a02f282f382764bfb80365236591b2e8cf6033e033ec1a6c40060b118e8a07b3ce6900f548a06743331110271213850800854945e32329d7f8c345c1fea2ff6817ac8d7e46bfa1b0119ec067c067d834380d5406ac06ad81b281a4c0da6062faff7c15fe842a1feea1031106e0626048ba1969145efada0800883a0ad3040042150313c26d41001178c85f905fb813402b34ccfe08008bc6572d031793b2c06ca5dd9033d80d240d7e026d22f5908540bf715ff040045e321814181e04d90ef98765815fe883a0819067a4ef9a660d19ec060527470bc64693a1a5519ec0cfb06bf0365c27642f5a1fae887703ff219e47ef2e85e0800849442a4afdfd1b6c0700070381cd05d08bf801fc581f210a0c07be44d78fe1808188cf7467d219f019f606a6068b84b447f2084890235214182a4a245d0a188478029a905285e3a31fc0a7010d745ff2e1284cb826780f7c8c7f3f0909af023d1eff8543aed5837701ce00e780e7b19b38c9f970a45891140c12dc47aba365d19f6069528bf39a40f550400452b014a41ef4b3161f1d34860a93053808ceb3dc9fb2af08970788d681ede84e25fac84e18281028181edcb44e1eb50db666f13f5a455d8fc5c80341661b9ac2ce9a8b4100149562f1a19ec0cfb034e035f80d2afce60a929aaf4270a8d690914067a467ba19f919ec067c067f01aa80d4c06a002aa28d91141c281e1aec86bc467b033f80cf4069c06bf01a5868d0f36a6ee0d6d25b3015260ab81006473721ce10e748daf06db036ed97c415a9a2f4fab915761006433c839b90e708daf06db01c440e5806da7e4304a837e93af21f8eaed505cdafc220f443f19599a0e8187ed4ed501fb48b3a6e6b0b3667d105cd16eb26ac02f1419e919f48cff4f02233d819f606800365036980d84cf8608028bc7431482b18158e0bdb02f80d5303ee423fc0a8828fa0a72529a0da28da6467b033ec1a4e0cfa7d7705494653a14d0099805544cd019b686d3233ed7554cdc9166cfbb266e4a976486b233d08010b360f2d067a467d233fd3be68cf6067d81a000d9477fa0970129267f2317a092a8538055f21518150e04a44283011d451341ca40e68acce178c8c07060708d0c62f410051076e60e0e180725086da1785092a86545997a48810ce4697e1b6c073406532194918fc0c7b29e3068a468ba33d819f60d2703603cda854381489157c91090e0b06660aa90c7e063dae878200a2f1d158c0ac702c287dc8200a1525178e84561daa0f479082a04c8026481328132c076003c903ce81e7e041002f7017c40f2c8b3a1f42229187d2c0a4e0ef905494487811040a48052603d123c7d0f1c9f830e838fa21155c05591ef2bdb191a586cb827c493f73a8b054942800f6b80ef884411f3587cd91b6c072d1f3a81e3168928629052b818559bbc13c47ce48a570f4513e24ea2a6fcc092a9ad64d548259c45fc10010a928aae02ac82ad80a040a0603c623c590f44bdd01f242153028ce86d14369236991b4e9464467b019f019f60cfe069381a841a740cfa069f81b000d323dbd426a86abd099a1d876649040042a4a2f197bfc84cc029a0f82c5d4cbe1d078faf7947c668cf603408349c0d341aaf427121358135c3e220879040045e3219e80d3c1ace1f10a1a891a8c867c067d81a501a6e1aaf427121358135c040c5cc48bd6850b211a0124e95d033f9054945e3214f809aa1aaf4693a33d80d3806d50627818b53e6284f5461f04e310b240bd643220cdf86bf21b050d848cf6067f01a001a4e06a10350033fc355e84e2426abdbd82a4a1e39339284ae1ef283c7d0a7c04d51ef2235f91afe86c1467b019f019fc0d27034301a980d401aaf4503813340a32851a4b351f08847fbdb082a4a14f809aa0bc64627818b5187c33f245eb236d81bac09264477012002ce68f2f467b015d01a4e3881355f05494365236591b2e8cf6033e033ec0cf4069e06bf01a880d2a15655edea14f809aa1aaf426681330c1e410010a928f1f4d670f6c111fe3db14266014d0355e8a16426b233e8ada878e849324ef851f4d74073ac3d7b455701564156c0502050301e311e2c87a242a4af62d10cc235a4437810d00cf48cfa467fa33d819f60680034d01aa81a2e0da6036104b444b5684ae02a0015510a6819c90f1d35aa1af98da2c2b4039794ab8811a025a234ef048f2db6865b22b3243c7236d81c0e14460f44bd5742ac014a414ac0f1f43c72b8a025a23d6f44330d215cb4c15257a440f16429a0f56946b4867a467d233fd19ec0cfb034001a680d54069806d301b080aa8bd55053f8271cc7e4d6a8699c348565b73d311e973d4291ad221bc0868067a467ba33e919fe8cf6033e033ec0d00069a0355034e81a2e069806d301b0825a2f50637781e32092885494627855390c5aae2c0951822fd3e6a089f078b296ad187e049602a004b69999cced87a56078c4627818b518767b6e0b9a056a0f6da17896c5a8c3b022c018b5188ccf7e3e6a844e0372242304edc12517a1c849c03b603b9c1ddc0edb459d0f4480ebc844118fb077a82a4a29380a9285006d87040145e3aee1c79ce8ac6056381594103c0bdb02f80b9b40fb8bcfa03148cfc91b6c0e260396816116aa81856092a844102c2a511d0e228e264713a2ad81b5e0db6036e037681cdc0725086da375c0bc289274255146d9e47a2918156c3ccc459d3ce19dd910509a3cbcde86bf01a55e6d47cd91b6c06da07133cd797068bc6877f214a43c4c10056d94bbaa6a033a281edd05e242f0a1738a114138509c489af026c20c782a4a1f380fd43cc4455303f6914ae35d01e0d05495e5181400797c0f06452b8fda82a4a3f690a520a5607c3a3dd95c5012d11e5201ec50a7c04d51e5128d690cf48cf7467b019f01a4e06aa035306abd0aa885350507066ad1a7c13c5e2542199e4c43f6914ae0529052b03c191f0e8f765cbca135411ae578e0a92850007ed2295c0a520a56078323e1d72d83dda0a92bba502800ef0d78c688661e3201f380fd43c8103d8a14080b38335977853c6c02ce0cd6467e4af9706db03c196c0c0fcf4200a313c78420f4f4503011386f7612a3045f22158082c85cd6c7114674368a369919ec0cfb0693833e80d805596167495c60a92bc37433a019d478babbd80f9d0ca75e1c019690da286d246d3233d80cf80cfb0693834e819f406c01e240d74078948b3a198a2ccb4b4941ec50a04e8a2787635d00ab2a3c19189e346807c3a167067e4ac3946db015642d36409a167419b5178ea9839dec07ea8653ae85d0ab2050205030f0b50cb207ea49d92e759dd0cefc50b303bf21e140ed583d8c313c76ac0f4f59f9236d878422dce1e0d05494653aeec80c5a8c3f061f0f03028c83997032d213850a820d27434aa33d819f6068a0d44a355825a2131c0aa90bc64653a8d690868086f033d233dd19f48cff467b019f019f60680034d01aa80dac0d1706d301b0825a2065a45eb296ad3f548c0606431ee39dab07ce824a2329d77ce852d02970297c0f9c87ae43d22d135dd0cef5477b23bdb4627842b018bc86ca46cba33d819f60d7e034a956583d8a2ce9a2ecef5d1674ed5a0f62954e1e0d090f1dd081ec51e9e95370627842b06832aea643652365d19ec0cfb034e01a5468d03b071f0f2ea85e4d3bb31fb537bb095186a450aaa1b860200a12551bb404a4422a022f9112e044e020b210b1afbc2ce9ada41b291b2e8cf6067d819e81afc069511ad156582e802c58112e12a31a03858582a4a29380a480526773d0b3a1996895c5dc44ee640f128fda459d011059fbc1671dc84329d0ca88c860326832581f9e8661570439619dc6a95c468f63c1a7710b32d07c3a3dd967ea404a76ac3c1a178c8ca74318818c818cc0c6703f203f5d16743b5842a4a2918156c05001db1a219820508db6036d038980e523b640787a1ff90a5224351add21f2168c60adf11ad21fc119ee88f7096e8b5f852b87fe83ff214a414ac07c843df2e97c5e6007b547abad6f06b9e6aae0ffca5710cda8cfd54c1c2f19194e8fff02bc8e8190c60063103190319818ce065803ad03adc1ddc0778079f81f600fc807f503fe01fe5130c3b01427f02aec0ab20ab60503058911eaebb1303ff21708763c3a5f179801f210f7cbb1f46db01c001c1c07341d9003c3d0b323a2609688e91511dc3a681d3687f09d8b101282ce33f282a4a29380a4805260787a1f210f7cbb14445b0117094f4ebd88094219833b88439043b810d80cf48f0f467b01b2875fc3b030c6da1670253cb3f2444ba13e82a4a154496e4ebd1148c364675fb0b8e0ffd05495d79029381e1eac3957cba1b691b6c059c668912bd1d78a19e43ff41ff9092aba1402e10e86974ba3a970787abe5d10fc0dae436c21b691b6e8dba46d781b641b6c06dc06dd81ba40de006f5037d038581c8e0e66073b01c180e4406ee039c01c041cac05991d5ea23b80920210603f821200120c19e6425221f21116e045a0d2d8e97c095a87b542e89ef5824aae02d756e0abe42548167091041255178e865442aa8ea840f90ba5f03daa1518151c04a44330a12a811be04a8108901ef9134e05f65798083c140b23d5e092a854402a28129159fa8bbb446f819340a0a21103ecb05991d1304b44748a88ee1d3401fc175148db6037701c940e70059c6975049545e3a19510e000e0e039001cd074da07c85d2f811e074ac07b5482921ef9094a2e84463f8e8f821ae86515d2682ff80c9404a457092377d0a740dbb211b064d16daa194542208c7f0a0b057002c0a356d1abc8cf6067f019e80d1232cd123f0549429f3a15852b814a414ac0f0f43e421ef90b3205495d1304b44748a84780829214d408d4336c0a190bc742ed0115065aa84b8460b0b6fd0c947b8e0800891e4b3d81a2519fc069606af3a1e824aa195114f6055502a302a387454847808292129409488dda46efa36bc1b760e76039d0198518f405ce5c7d091e59820a3682ce0cd65a36410010d148d17467b033ec1a4e0d5b067d07dc8698210320c9a379d5b6b05c2742f059c022736ca82ce01735a80c1354be3c219810ee0f0f452b82e3961cc12550dca06ee03860b8850948845402a308cfc45d41525178c8ca747ff8e675185e0618030c819641d5c0758077381dd41e7407d507f383fdc0bca0bce07f7a26180a0039c71cf4a67710cf48cf60365016643174152573a2855109d921b291b2e8cf6067d819e80d2406950357015250b32135442920d304656410027310138a0d948d97467b033ec0cf4d72208008599031721b291b2e8cf6067d819e80d2a06ae5d37054942788e6e50a98055102cc818b90d948d97467b033ec2c2e869503571f7289d921b291b2e8cf6067d819e80d2a06ae0cee03fe9735807864a8d930182a4a2e3814ae05991cd2a14985ed63dea3ee44b0a0a92b9a0096122a58b0bc1525099a122969810fff1cb001d540ee407d2095eb98785e3226b809ac0bd65b2a84e186bf4171011cc2c1e463f87a11124e856e0326acf684179007998b04e182a4adfbd0aa2059972bd041e144f0e6e439d236bc1b760e1606ef8e59055f412b52afc39ba6a50d4aa1b8e86e646d781b701cdc070d19ae8abe87ff814a414ac07c643de2b8a0690a12d119d20b83d0d2c8cfe0344b2db824aa25fc12f612920cc4196a130c059c72a31dfc1b88b84c824aa243c171c23190ea2a4f892050a34a46db012d00db48d120802849542a4ae071148c0a9f02a88d24472508827020a0119408cc08ce0250012840eec077902a4a1951149c0524077b23af90ed0867905c7012490dd28dd64376236bc1b6c0dbb0382839b821b68736108802e7c29607db27208852c03a681da81e4c07cd1c8a221981f6c86791c8ba36b91b5e0e16197121408720c3d7a0a92af970527078087db219e4721232e24386a1b700dcc08bf444f816643bf8e11a0a040f5e5bfd016643bf8e3a60a928bc7432a2e3710be40be6065f81d640ee807d41c7403fed0cf205260527014901ef68f0e47c7a2e3820248db619be03f7d0b321dfc1b88b4948ecbb6fc843303fed0a9286791c710293878742e385f2e86da46db0d25066f83f7e0a928bc7432a2e33917ce05f4032f01d701ffc86791c68029383c442e386de87426716a8abb033c833b80cf00fce0200a12550ca88fee0330a1ce11b6c06da1c5ea2238111ed7620a92b8b94ea121e897cbcdcd50ec007921b963727824aa15250ca8b8a042e4017240ea8079903ef017811c8e8daf06d70e298149c1e120a92af970293014901fdc8b8e2795385642a4a14980a48388c1c2b82e1867e48db606eb01cd07126886670e5389103d133f795a122f1d0bdc05f11c41078e8200a10480e908ebb45c70173411cc0c7f0867215b8996c508478fc2f19194e8c3f04e7013d51a748d3b433e033ec1afe06d206c702f590cb48c870c110401443d021f870d4879203ed21059171ccd66178e86291c2d217b80be207a2478fa2e3867e48db6039681cd00c2c065243268d250797c1005082cb6f666b314760f75151b03af03bfc0ef8078203a0016643bf838484433016050ae21e224593b8469c222227c6e2234bd659305494293014906e22077e43c4a3bf9692805815b478e0bd1e0e857102ec817680c9a36fc17038e0a42d243735697505815b47815c40bc2b6fc0b4936c8824aa391d0e4c8daf036e037680dcc350c09490401442b810b029141005085c490a69220401424aadfe06fe884610232811981dac3811433c8ef682a4ae031089c0ec744ffb7ef9c04380a852b849282a4a1401b74c152510cc37fd023021b951b6c0dd61bffa1401b81c124410ee3afa09fc050203b2a67710b3241de1cfc074c02a4a1401bf7c15250a0037ee43b801f446e26dba609288ca75b9fa14b00a5c0a5f03b481e481f2e07d407d78ddc910cc3776077fa1525178c85991bb981f696e98367b19ac8cfc91b6c073417518ddf56f1637bb1be022a9c6f828529052b01f010f70b4851707adc801a5c8bd64340015c41abe16066f606a46178cb10105eb218900ae248b60802844d02e8017890e4cb62d436e020f80dcc0416442b08be832a215540b9a05e24723a1c911b5e06d9038a039e81c5e05891bcb019856f360f9f5284a32583dc6865144db2ecc85e3aba110c94327e43049ee385e3a19510cd035fa512090d785e3a17640c9405b4432923058f71c12551cdc873a46d7836ec1c8e0ddf02f0a17890ba004a442ed03e7d0ae0d9b2178c87ae4a898dd05135c0bd6587db71984878be5d6cf8cd660cf21f6a0b32376e455d8dcd48034dd5c1dfeb67c19ac8cfc91b6c3766452b87da8200ab0e50ab20502094f21eb92a260897020b24098084807c0426a8dd0508725a360ca8b67b1ba60db206e6a350142f0a2e7c0cc285d91b370f9f85e321408339a87ae4a89821dc5d46374144d702f59187cdc6609c295f226913717455d819e46e56886607db0dcb06e6c8fce6e6b0ffb6e5b0495473721ce927448daf06dd8371c1bbed3e21ffc401a0ec0dc4e0ef4dba60c52058d5a85858c82cc877f00b0285711b7e03db91ffc6dbe65568d5e46afa33f80d0006890697332b8627868417554dc096e06371043b5016643bf8370b178d0bc65b82a1db00b321dfc0cee2cabc19fe9df3434001890aa24d9f50ec0db0e6cf6da066dd2876003b501db06d86b67b6d070bc64627842b03c44b2ab0d13946785c701701b03c39990e688daf06db036b80e4a2f97677104e1427124228135cd956178cb68c4a33a1b451b4c8cf6067d8356c19f406c002cc8160565567772214212a821af0494433d233dd19ec067c03428349c0d0c04e142712422809aa09ae023f2831c092c11ba08c093a66a030e474393236bc0db806e66c7d0400424a21188118c08c7023201dd01dde08070203024b95e3ccb896d688e16480baf979971238590e18b2f00e1b05cd02f12391d0e4887254393236bc0db20db6036e036b81bb40e2f06eb01b985f2e058c458f2cb9915bc044d055b0d8e845fc1005178e8ac602b20159417b6058c42c6a16a1089c4aa269280f0745bf878982ccb2a48200235f90d848cf603400349c19fe4afe1b4c51720ef48b8e0ebd34911b3e0d9f5170c1d7a6c0a6772170c3bfe121e3651474b01da40f200f9607d383eb80f9c87da45bf83e7d0b320570043b81525178c858146ada1ab91abc8d5f467b033ec19fc0680033d035f81b2e068906970ccad09c28aa7062f2c404cdbc14082aca1eba08008bc6426681338819cd9350f2a87a145bf9bd09b25a17087fd4d91d0eb432a042cc87509b22a17083ff417086c200f9e03f403f580edc07dc6a4508bf42302225c089a04014dec04958200a1255112e083e041d8d8586c5a05e042ed017646c5612921c8e93310e4906545b0fa36bc0e280e6e02c4819850b1a853c038ca12b50db81bca0ca886f007170d3c5095a8716429e01b700e7219861bb48dde46d781b701c5c0716255d3609421a810e00ef407e602002d81420641f980b7c34940fe535d56be7067a467d233fd19ec0cfb034001b281b4c06c202ccb3dd85438a3f832a22e7c0cd416320df00dfb692134b7080309ba147f049442a4a2f19258495a0067d8345c1aac0d97096882479123e84791966a24ed0cf48cff44a7033d80d000554469381b0809c284e244d70279cd67c2aec200cb2e5117d05495a84a153812ec2e762ae935c50a930dc74372a36bc1b6c0dae0727838995d7c1a280d10069568f50aa70a33a1b451b4c8cf6067d834381a4e0cfa66573334578e86da82e2a880921ab350837321b700e4c6e166a646be60b9a05e24723a1c951b5e0db606d70393c1c4c333466a70bc7432a2d6510c6806361ad0074251cce86d9071db35f852b014a41efc87c9446b826785c5012d1358b333446d7236bc1c74cd7e08028bc759f92cd6452ec33b606db0381c6aac84c8026481328132c356e02e6815a80bc48e47439221c991b5e06d9036e037680e280e2f03730d58d6ae435281a9501e310b123510092b0468046b84dc118fe1e3a0ab20ab6050303c59099a19a7096886b1508d008d70288878e824a212553e6a227f478b21134099a04a44cd3812b825a2093b42349ac5999a090d59f8c37380e3c354d02e68d4bd0b508c7f08ed044d228906150b090bc7432a22f98186c061c03bb03f5935f285c102b5017341c5c8e2f46d781b641b5c06e403890ccd0681216160802849542328233c0ef2d4be1c5e90890bc50502351905cd02e0815a80b52932b21b715a00ab8934486bf21b0119ec0cfb06870345c9a242f1d0ca885cd1a8c218d00c6c07ec42e08178925a4cd7e0f440fda42e08cd1166b20db6199a03899a29c16352890045869eb0c7f144d044d1177044e0c4506160ca10400424a25680123c891f423c820dc08d2ce96092a85e249a02391d0e4c8daf036e037680dcc08bf42302229896fc12910a8c13ea0bb412df117d05d002c494488200212510a92b4ce048fa247911ac16831a6a895950818908f467b033fd09620d27035501b280d000554427121b0809d00a6f02670bb20316c100109288428047781385127694f91a4f040045e3234390d128cf6067f019e81afc069602062138909c284ce495105993e29040044eba20d827541605164c05713c450495432a22dfcd5bc1109082c90170dc12517571412d1824aad2991b8e86e446d781b641bf60df604eda155414ec1a5209f50495445f2115009488a7604eda1be91bec86fc46fd236bc0db206dc06dd81c500e4806f2038d328982cc815c03bf816060b32ca8209c813ea0a5431f54803239b90e748daf06dd81ba41bbecd460a7ccd02178c867a467fa33d80d000d2703610138909c2899f3a2f33595f2f12d1665733596669055c080324f89124c9be41cdd0495432a21bb80e4a105542e4017242ef4d13135fe1a8c4d311bdd820021354137e9f31420c90358200a2f1d161eaa74161d0c4609f91a0f35f30ab668790bc6433d233fd19ec0680069381b280d84197609c505cd02f12391d1b5e0e4f66a7154e685931a968911a8c4d6226fcc951c1408dde4d1190868d0f6178cb1a91a1ea8d6910de0cff4b46a1a00135c55125e4c414268728fbb03f0b4309a15812550ca8b43042e4017890e4a8db619bc0fee99f92a5d81b6c0e2666a7153768330bc7432a230bc186c061c065f83abc0ee807fc1a09828180a040f5643da254dc6832954e1a0b0f0e8a320519c5d50ba6268148db6036d2d2582a4a29380a4c0524078723ded1f1e901246db01c60d7cc1005344608bf442f8416824aa376c1c5e04a442e8012a058f47b2566be90ae0e25049542f0a12d4d03c35f80da274761fdc33f446db33f2852307dfd18ec1ce19f14cdc966b21006473721ce11b5e0db6038881ca59a8416150e228e2646d7836d81cdc100666890ca759d7938884fba2ab84fdc7474ef9c2f1d0e5207340f9a290d40c98158e194d0495432a217200b92075403b881e640fbc07f403fb01e11166c0a5702ef2391d67521c960802849544138105008ca0466025001dd80ef20ebe459b0295c3390124a0bc485d03a0f0dfb437f236bc0db20e4706ed839bd864c2f1918bc8c5f4623955886832c7658a0436bc1b6c0dae14f333788cd3893b86bf21b010d848cf6067d81a001a1c0d17067fb2db83c4a17187ed42f1d0ca8863e063d14ed99bc236d80e70338b473321cd51b5e06dc07278389d9a84100108028fff0653219495d1e864d0727a1f191b5e047a038881031161c882e66930495437701c9453a6178a1c4ca60e0b9a056a02f122c3d288a1c96166c297619a22cd641b6c0e2666a1335a123f065446532194918f44fa6092a865442ec817680cc284a4463d1af182b705a882e6815a82d44195119de06760cc31a451a1f06da49b5236d80ddc0738161d90db82b50683cf6dc14a96f341005178e8b0f458722b5815ae2b960bed0576082d29e6459b01b691b6c06ee039281ce06190436e09aa147210ee0c2609a999a88653a309833508d5b4d781d96832a21c940e7068aa4ade10060a928ca742aa24dec95a4b8f49104130832e2aca621602efe46b4332509c30529052b81d295c1e1d026616138a13de84f4483d213384e341e081e1c078803c4a1df01d7c0986662b0400442708cf938b4267934842ce98c342ce98a1c1001178c88af519a08a9c5ba4883602f204d1820022479123e8428041b840c82002b7185e344aa46874152514ae0a56029483bdd0f1a8f1e4280013811a4e9aa50d2906e906efb2e686e3a1b951b5e0db606ed037598fbc36bc1b6c06dc06d7037580dcc68fa1ccc19461b5e0db606d732e485c331f789c68dc786eb2340996f0f56824aa19510a600531157d0df71710a29d972ac2479123e8400424a211a811ae4c120a8c045402ed012e116dc864a5b7f064a02ec85b482002125111ec4b8a59d21c160800854945e321490655e32a8467b0349c0d940c5e496e0189017ac8d7f4361219f00d000d26067f867700b04858142b90103109b4083a09c132ad0cee32ab902b21878f02410010b049dc20b030bc64359035f864802f5a62020bc658798ba8c5eb410010928854947ff8203c0810040904430221c088804450223024e80e7c0742074b83a781d4e0755475783ad8080a050064e904954227022f908a805890252229d80ba004ad42f1216902c6c1764151c064a19cd06a54353233d80cf806ca06bf81b48e8f4c6e910cc31fa04c30c7c80a928bc6591f2339c0a980a9e0a33a3ae90da286d246d3233d80cf80cfb034d034e81acc06c005eb2c90464aa99d94281013a50e8c89bb09e9102846db01b681bac0e2603948c92914ae0e7f443b8aebc3a84125562860750443b8c8e11cfe8dc74df108c6519ac4d5d0c4805710b2d3235455d840190b380bc64d273229843b839fd38ae4f8a0b38321d1917a21dc1cfeb22258730750475d266d453068db619111f3683a32c89417acb1f91afd09ae03128689462f4140833b2874658ff0b75110ac2f19194e8ab6190602f591afc86c0467b033ec0d940da6062fa317918761aee58ff076683a242f1d180c31cd073fa21dc0ea0902846db01ca40bec856c0a23a2b7c0c484db20a928a6f13ce230fcd2ec2fb98fa433d80d9441425bac249e14aeaa5646328cc2130c31ed475d21714171c0750443b8e7f98e40167063c40c5f46cb219f01a6c31e30cec8c3058ebc13384eb4152519ce0a9e0a33ac75d0da299d9467b01a684ebc33d80da2519e178e902846db038980e5205f658e62c72d10ee0e7f452b8eba98e50ae503a8421dc587239fe187c07444cec81670089c046046e3a1b991b5e06dc073701c98200c13a60bc5054958cda29180aa20a9602a681498149c0e8f475d239fd0cf204c205c70c69d63521e140e890c3e02671a8182ce0c67d33b2850203a3254dc269a907a35052b3249ffa36d80db4be5e178cb17646738519d1d7486d143692369919ec067c067d8349c1ab60d6603600138509c4899704c30c61461042f5a0b8ac50e178c84ce05fb8267c0e8899d90747a14e014ac059c02270c4c916de05c502c10750988d81d41130c135718b1abaa033b205c118608c48018be8d97467d81a5409c4899f0747a3ae914acc50e178cb13618608c5611a4e8695467b033ec1afc0d970e9c8bd685e32138509c48997075d2171462868558052b014a41d1e87494266013600e888bd646bf233d80d940c5f461db0d392b8866d4530840861a0c8d074342233d819f6068006bf01a540d9a66fa132ec34e33b2850203a3254dd74c444810ba005e24723a1c910e4c8e4e46d781b640db80dbb037c037d80dcc070e04eda22f93fe62afa62262f1a0dcc92a3436e0174094fc2f1961ee8bee175401d1162028b6f1887a17e409c48d274e9f0695862fa365d19f6069504c301389133e059c022703a3d62068a561d751212463f8eba85e32c3ec18be935446cba2fdc9b0c2f190bf005f909858582986001d1161d085c21d750bc65877a18100c0a4566178c8c5e4ecb0365d0b028cfb060792a485e32c30461b68624062f21b291b2e8cf6067d81ac80d2a04e14607859685e322f591afc8cf603650317d18760986618f059c0227013c10df48df646d781b641bb40e6e039201789587617860b38044e02e6817891c8e9d6a0e4906791d750bc643148139861003095455782aec19dc10064737a1ce50db206dc037f0397c0df204e4185121b291b2e8cf6067d835f80d2a0bd6574c01385180c0746426a144d85e32317d18bcaedc061f8311826a20bd643a3235f913ec8cf6026a13a385e32329d60a8b08c062fa31795db80c3f03371a2885e321b291b2e8cf6067d81ac81afc069505eb21385181e06050b2d0bc645b78c1cd0d948d97467b033ec1afc0695035702f5909c28c0f0b030bc64653a317d18bcaedc061f8783426a20bd6432d235f91afe86c1475d2336819ec067c067f02e3816fe0d27069301a980d400e7f43a92138509c484da4266023dd6f1cc0f0609e8e97075783ad981acc0005e06304817930317d18bc8c3f608b063003ec01ff180fcc0455e38aedc429601d300f240f9703ea03ebd7e842f19194e8ea703b801f440fea2f26605d049445e32329d603e893a03ad0c0a818be8c5e576e030fced842f190d948d97467b033ec0d640d7e034a82f5909c286055cd70fff18000bc0c603407f9602d3016475b83cfc0fc8bf425e4c0c5f462f230fc601a0bc64653a3ffc0fa4c006178c8ca75804a1d31800c2f19194eb00417e821e49800c2f19194e8f97176e1db08200a12550a928bc64653a118408ca0466046703b580ef02f26062fa31795db80c3f09a88660c17ac876546bf21b0119ec0cfb069381aa81a2e0da60270a13895e56065a426a0133009d00768466f03b39149e0a8702aa228f9097212d10382a3af91b5e06e909250bc64653a26185e062f2743188319c0cb02f3003df2bdf809c284e24266816705f7e8a560ffd040057c38317d187604e817c7810310cf48cf7467d233d80cf80cfb068701aa80d580d5b03430345c1b4c07fe57cc816050b04856957cf03c3d25b805700b1201fc1355a2f9758731bcb4b3da5a0c0b581acb08fd2f6a17ae0f0f8d320401824a215250b2a92dc0ea381149096415520800842a17c0a33d80d580d5b057fa2cf82b4c10010d948cf6033d01ac00d64bb2e0d6006b202c42ead8693a1a550d2c8d2e467b033ec19fc0680033d01a281b2e068906af8317d187607fe452b0bd941e1e859c063f8173411cc10ce42b7135b820024b445eb8058142c12247d123c841c0214840c824aa19510b7207f0463f817345e8807c84326819451ccc8e67439a236bc0db20db606ed039b81cee072505dfa17680bb2230509490bc7432a214500b382b324867217891b6c0bd70723a1c001c0e2e844f71a36bc0a0c0bfe0325039b834a0144a0a9284cc029a013894636285e080084e14271226bca974bc8d178c86ca575b92b6862f2189178e416e40fb48f9f56daa36d959941001178c8bd646bf235fd0d8086c2467b019f019f606800693835980d620cff0270a13890b1004cd1756840c978281f29149e3dfe0a520a561edf0400424a2329d118c08c7024e03bb8080c2ee646bf235fd0d809537067b019f019f60d270365034980d4c0da60270a317d18bcaedc061f81369208c8cda5aa90bc645eb2bb710d948cf6035801ac80b108636208c866c5b690bc64653a317d18bc8c3f03028311ca7ac2f1d0b7207fe43f82b6d55d08864d10782305c18fe6a5a0818884f021513fa824a21525178c8ca745eb2311c0c0a04e14693a1a5519ec0cfb0368835580cb4852d02970554820021b291b2e8cf6067d819e80d2a04e1427121364a9741001109e042a0b2b069509d712c2861f013389144317d18bc8c3e20f5040046bf21b0919ec068006938356c19fe04e142c0a7dc8acd42f1920f40bd6462f226b91a1c19495d1e329a0ca4ae8b194d0bc7432a21928192e8d46178e8654431f031e80bec86490cc30c7a254d0bc7439481cd00ca48ca6464b90488325031e8330c1b291b2e8cf6067d835f80d2a8b9e0928854946bf21b0119ec0cfb03550345c25a24dce16741f722592555e08008494422201118597415255cc20500078f2b7f0150e3c5e0800854945e321314098c098f02802dff82a4a140010ee0c5e4ef9ae4c822609df82a4a154825a294f218bd08d708190626102b031791b2eae2d5bc5065445cf017891c8e872446d781b641cdc0e770330a14f018f4211221af1a610ca905494693a1a550d2c8cf6067d833f80d3c06a506ab01a245aa88554448ba283c503c4eb5705c16600ba0044d0d19a27f83452345d19ec0cfb0693833e80d80b83e092a86ee06ff012910a8c045409f90e66439b236bc1b760dae06ed01bb0fb74b3f50a8c6a6a0e000e070283051285e328d6809c29d17420021385275c9a420c4c83da0ca88dda46efa36bc1b760e66039d08aa0328c15250a482dfa355f104049a4adca8653a349d0d2a8cf6067d81a941b2e1a8b0a350679080323dfd1cdc8738439d236bc1b6c0dbb037481b681bbe2dd7124f0cf6029a1a8a8503ad5485e321b291b2e8cf6067d819e81afc06950cee02f5909b013863f141256092a9d043f1d104049a49ae4820027c7d33981a2609b52b3246db037580e68ad0a08008bc6426302638d44c1314098c26fe08008574030422cbd109e114a0ca88de646f3a36bc0db20e160723839bc157c9214177f064d3dc70400424a22f19194e840a040b01188118c08c70232024dc0ec0076c040381018125c049916cba336819b60c5e436527ce019ec1f5e435801ac80c0c500212ee245e349e8bc643652365d19ec0cfb034101a940d6406b806bf01b540d1006950357035dc17ac8c0606238b5501d9ead5503af2b59c58faad26432a216b00ef4864d0f71a36d80e4a07380330a15251ffe0b3e02e702dd9177e85d5066fa2a5c0a822342448ba10e82294152510cc0917454b888050baa2d23076f21de90c9a1ee346db01bd059faab0d42a20241c08b412e2121eb54a0a928a7f146d0ecf569081d995a808866169321de90c9a1ee346db0138909c289ae026601d911d8c8a8702809a9a85e3a19515a4c890610f208534124c866142fb21ba50dd48dd646d781b641b6c0dda071d839dc0e4a049542e702efd0bb404a4423808c490c7cb48c76f437581c4cad360bac05740b63065443bd2b4402024ac1e46db01bb80e70073c164781985124c853a0376236ec0e6c05ce42250866167403b7959de0edb45730239818fe05b1457fa17540acc2cf60249223fc59fa8db6071b81c79678412550ca886ee039281ce0094893d2177f06e94375236bc0db20e36071d816785ab4b03953cc8c7e030a036b9194c8daf1ccd0401424aa24180c9a1f6c0fb287b8d09248db6046f811c40ddc06f40252210590a8805da042b04b882a4a2f190bc80bee028001de9194eac9e165681d99133e2bf8467b01a480d4a06d1165a041195978050d4351219f01b2c2cb8462f2b2bcc72431bc21ae8db602ce2b32834a03658355e904009b505494821a14d81b2c9a45590f054956428ca785e3a19513d0888e60493a1ba50dd88daf06dd8393c1cdc073602fb21924455083c20a92854c054f0519d0da286d2467b019f00d4206a6164381d9959100a36160f0ecf824aa23fc090204a4518ca14e4155c53ea190c7a12178cac7e142d054a053f819692086863806cb2691428642fd82864b1c80ebc9f0358ef19d64281054dc3b24546c578e8b3a076da5509626415253e062c4d160c0b0590a4c052403bd21d991d9e901246db01ce058ba8c0615f1a33d80d702bf4464301934f8142f19194e865445eb235f90d808cf6067d81b281b4c0c5e4313019690cc40661464b1e8485f72c3882a4a1d79588eac4442a8aa5a82a4a12310aa0123a1a1c86884344a33d819f60cfe06bf0365c1abc7fca092aa96b0ca9231946770549561621660578e8a4e029201d791d9e877a42cc83b6d581caa560a92ac1802ce0af1d149c0526029201d790ecc8ecf43bd2b06560f436bc0e0a148a178e88e60f422249d0c98850a10ccb0560a92855102ce2bc782a4ab0210a4c076642ce0173418fe4336178ea9e646dd27d011b76064c32d70bc655e3aaff018be85f802fc81389166c0d2e476da1a001abe160a1b2e8cfb034a81ab95ebc2f190d4206ca0a8d050d824aa7b8d3eca1f6c06db02499124e86ee039287d481dbc85740f3d816b91d9e85d5047f9f7c8f690af8076dc7d955efc1b2954d41005092a9ee34fb6036d8124c892743771f9185e32219809c4899705fb8267c099c058203b323b191db688e6063f814e053cc93da144f2b2015b58261856648db6036d037581c4c0729039a02f19572aabab05eb235f919ec0d0e0f8201d79091c88660aa103b6d0ef48bc7521a8ae6c42f02c3e178e8bee02fb21de914ac0a5703b321d79133e2b9d076daae6d10cc135e091d154209af1e9b8200a6829486a0ada058722bb820b4ae4c3bd415a8d0542f1956faab29076daad0910cc059915c282f591afc8cf603560356c0ad2160a17dc10d74637831fc0ecc899f0286a8c6c27142f190ebcab6e0247234390d128cf6067f035f80d2c0bd6427122fb8133e10ad21af08660aa10a60c76dc3018130c0bc755940acc91b6c06da06eb038980e52073402fb2ad3d56b60edb4f4a077a82b601de90c7c2435029481941161e8ecf46430219809b0168a3dff2b3d55a4877a94f30249d124c847046512b29076daabf519ec0d2703650ad00124e84703a2d0bc644330166557f41d79566c954202472343919ec2afd0ef50edb43bd218f8486a329a092a8654437701c940e7010db42f0a1738173ca5aa53ccaa5628ceaa5a43bd21b4914ae067c035301ae5587c2f195476098615442ac2d28ce877a43692369914ae067c067d81a980d7206c005eb23018561a28c51dbd0495557b865485e32ab6110cc1f0415762301855bc859903bd2abf519ec0d27036506610270c12550ca886a5035c0abb41dbcaaef0f71a36d80ddc0725039c0436d356a1786190c064d3e030ae655630bc645eb235f919ec0d2703560356c0d680d7a036401b280d9c04e2556d83b6d53cc99710ef50599062faaa802c142f193e082a96076daab1417ac8d7e4360233d819f606a103560356c0d6806ca06d30166418bc9eb918bf040146030aac119ec06b0035901ae00ae22ab1076f26ab40b321ec442ac81620431a929e42ea8225c3dec4ef251862d7e178c8d2703560356c0d680d7a036401b280d9c2a9e0270a13890c0a0c0f0316a16013d3e2a3c3ca10ca747ff8aa6915f4557a3d888c5e4281018943b241de9092a99c80cda8a60d124e892646db01bb80e4a10db42f0a12a8096a12920ebcaa574433055081db6877a4200a2f1d52f42a6f455b014a420428db6036d01ca4486a0b0f45872a9c10aea057602fb22b6c20b4a60476f41255178c865454c1a36d80ddc0725039c0436d204285e145cb8a97817ac8c06146886ad476f435f919ec06ac035a1ac782a4a2a9c545c519e178c848e46872343d0d108689467b019f019f60cfe06bf01b440d6a0d7b0364836781b2e069605eb2519c09c284e24302818b53d3e1ac602d0a6c0063b42f190bc80bee14e883b79130c05494d568a79454588aa70a33aa54c0da2931f360d077a54f4a219854360edb443b8550914ae296154a6a36d80d6a9021433e014081b2c12dc0ec90bc754bd0a7b40ebcaa10455b07cd91b6c072902fb290d4b27c1525529a86b4435aa1ad919ec067c067d81a480d4a0d0f034a036581a6e1b064f2d0153853e81aaf54c1a36d82042a85b0ceb21369187c04ea4279062d8267026ec33ac05190f9b23b3d1b6ca3ce178e8a570f7ea85350baca67c091c29ad0ebd29a208030bc742b302b381db6a97602fb215d453b605844613877a824aa1c451c4c8daf06db037680e4a10db42f0a17409cb42f19178e85ac14c70a65c53628bf70567017e809c48edb434a21a5952ec067c067f017d90d4406b50344814340b42848e03b322e5c0ebc877a42950436d29a88db603249f3494cf812380ebc877a452b8a5350d6a867c034a01389133e04ce03b323b190a70a682087c0440082d044e253d0bc64687a1a250cf80cfe035a81a58264c168a178c84b9026101d79360c9ac54687a2fdc17ec83ca10cc098614a4a145052d2877a54bd0a60514ae298046db01ca40e68917251781d7a0e4a10db42f0a2e5c0baa297651f90e264cdaa36d8156c4086092a86544727a1ca51b5e0db6072381bb80e7010db42f0a1740a35c43b825243b6d10ee154245670a54c52ac8db603bd2295c529a90d746b7231bc19fc06c414ac06758e52c1338187c17f22042a926461f19d68a33a1de90da28a57067b01ad00b4085a245cb831bc8a3415251d9ea935433a02a9c28ce877a4368a1b490a520cf6033e034380d7206d00d832323c51e20b5f42b80edb82a4aa381156c2918076da5509159c19d64267030f8524c8db6080901d990c72839e0e4a10db42f0a2e5c0baa05a0435a21ad519ec067c035c036580b5c8af618bf0bc643bd266d451e68db6039281ce021b685e145cb8175451f88e4f46d78399852088cf6035a016850bf416820ca886b806cf82d79190c0c8f4328a19b125242f1d0beca4350d0522c390acc0adf02d0283442d741ca40e68a34a0802849545e3a6720336a19710493a249911fe0481020b22378084404a44d0501bb929d417da20428db6036d037581c4c0729039a0a34c1db69542429404f8937cc7e360ef4852948b90549455b0140833ac8764483d0a31919ec0d0e146122a9cd8341ae00ae81efe46431ee8835601ad01af406ca0316a30fcd64410010928854945e329a15154e0a9702a7025d80974268b14152118408c408c60463811901cfc076003b601dd01dde0ecf541d2219810ee0edb459d0a1cc511c8db6039287cd90bc2850202ea81d9146c886a64354219f00d000d7f035d02f590c8c2d7a178c8e26039481cd050fe0bd6426c014650d508680035d079ed0ef48adf121a8b0e86bf235fd19ec067c035081a983cde877a44dd8917135740a560ecd0bc745f70a16c2042a85446db035f91afe8e26039481cd019ec067c02fb21ad00d4c1a0a451b215980ef48c8602d1290d418de19420a0419d643b22133809aa236449551aaf85e322f1d20428db6071301ca40e6805f64d0521598508605194352a33d81a4e06b414159aaf826a81d91377c05e245cb89d340ecc877a452b245c85e326751091c84d806872343d0d128cf6033e033f81afc06b5034b02f5946b8138a17ec168a0800849445e329c45110c08870222011141274073e03a103a781d5e0eb6040301d2511ee279b0b3609f0c4fdc048e46872343d0d108689467b019f019f60cfe034f01a941ace06d1035a8365c0d2c0d5e13a42138909aa04d8075d21d1917ac899f02fc82fdc17ec0e8f45038317d0b448a56051b216603c0a27d352b8816003a842f19194e88da0b3aa3a3d09aa04d803a322f594f9e8cf6034f01a940da20a07051b219141d74865a452b018784fa6a7d442cc04d5d159c4d524ae29f4a494c07504567016649aa42f191a4e06ca027123ae90bf20a56062fa16600b32075052b8a4a68653a35f91afe86c04360a33d80cf80cfb067f034380d200d27034d01b280d4c0d1706d301a80091c84e142712236809aa0eba4747a281c0e8c8a56051b219140cb4866213ce013450e889043429c016604ae66fc6187e275e10cc0877048b01d4126ae276746bf235fd0d828cf6033e033f81a4e06a1035601ad01a7406a6035c81a801d74a77a027a01465355e87464503a267c0a1205020ddf01789172e6c1609aa09bb03a321408377c10215253217851b6c0a5602ea838980e520e8f521a86ae9161c8a2e056f85b085e322f1d4e7c8cf6035281b444e9084d5026c01d1917ac85020ddf02fb8204285e246db02e5c1c4c072902fb268290acc274d0747a9bb875d49c590c7206a445a321a006b7c2f192ce69b204323090d117ac86a244cf819f00d286abe1a4e069a035081ab00d6806ce075d29ca91b6c1f36486da6765172e04e944eba133809980c3f02b4031d85a342f191c4c0729039a090d448b88b0e452b02b7c1d1ea7160d57a267c17ac86460d902353d19fc0d8f0312060885e32136013760bd6431c850e824a2329d4da08a5e03a603b580f240f9703ea03ebc0f8088f71376a21980868087711ad224580f9c867a467ba33e919ec067c067d81a840d4c0d1711b2028d90fb487ae43230140842728a56494d040045e329a6c339c84d5026c026bc0f5c8bd6428109a3c0818867a467b034381a4e06ca02472138911b405f903ed21ee118be8a5602cc016643778a5710f9d0400424a22f194d1a26a407c781f241e3e076803a503e18127695550aba01a291a2c8d174cd3a3d6d0f948cf6033e033ec0a040d2706ad81ad00d9006ca0693033e809c2a531020624acd09b2042a046d02f591ede8bf7052b016004a60932a08008494447b824ed2cf6068a467b034381a4e9a4e08008d7e4361233d80d000d0e0693833fc091c84e14236026bc206411b03d1c4eba0868086f211f0ca7432c83ab81dce13b24a7912d185e32329d471e262b4617818640cb20eae03ac01dd41e7407e207fb817940cac0caf07c7223dc4cb88866043b88d690fd4867a467ba19f919ec067c067f034380d4c06a00246a23681ef48a0707fd2295846c8162312530f67820021525123c967b06872343d0d108689467b019f019f60cfe034f01a941ace06d1035a836781b2e069606af04ec9210284e14271215300b3004d504d783fe92c460f675264810311ef48a07063b011b010740a56051b21689168c9e0505cb816000bc487ea52b89bbe9303098204c14235713118945c0ed0074a4b330866021a021bc10ee235a433d233dd19f4867e467b019f019f60cfe068701aa81b0c06ca035301ae41b4c06a0130581da00e9491c211ee91da0e980ed64b330886039f25998200212510a92a5a1421a021bc4b9688f712f5a1110088a093a0ceca14080e8c84d5029f013d11a748d3b433e033ec1a7c0d4e0d3f28d910998281e09288ca751ad219e919ee8cfa433f233fd19ec067c067d833f80d000d0e0355036180d9406a6035c836980d4006c20246a235811b425ce452f08d900a041eba140e146711d1908f82a4a2f190e9207c002810281846ae235a47ada3d1d0cf48cf7467d241dd19ec067c067d81a680d5406ca069d01a601b4c146712d5a15002cb885544315030f825b21ae509eb05494653a423d14dc055442a08196931f88c3f04f3062d9284859b04a2e05020acf03d6d2ad614522ae9049445e32941510cc250912b721d081d3c0eaf075b024bc09340749447b824791a1c86884344a33d819f60cfe0345035f80da20d97034b0519c09c284e2426c03ae917ac899f02fc83a3d18be8a5602cc095c40b328d3e08029971043da522928b83e3c0f920f1f07c3056784aa095c6126f810010cf4069203688103128ce046c048fa6b151a1e86884344a56800cf80cfb067f01ad40d920d97034b094c4270c1001178c891e4b3d834391a1e86884344a568019ec067c067d833f80d2406d1035a81b241b2e069606af0519c09c284e243e5294c4081884d9129822f5914ac099f1edf046c4a4304004200a2f19084804d9021502f590bf20bf7062fa16000b300f874cb8821fc20b41001178c840209d7020e8099a04da4302818b53c20188208008bc6447b824791a1c8689467b033f80cf40d7e034b01385135e04d82ac10400424a22f1949fe329e0800849445e32329d48f224ed4297029781d2c07c0447b824791a1c8689467b033f80cf406a506bf01a58146c9e6f4323026bcab04928c1f1e07c903a483e182b3c24c34ae3011e449920f6f43e52295849b88cf6068705148aadc10010928867a034501b440818893b446d8247d0d1086894ad0033ec19fc0f5b46cb83578494e24a61f0f0400446d0247d358a8d0e44cf12c4820022f19123c967b068721a210d1295a0067b033ec19fc0f5b43688365c0d2c0d5e0270a13890f94a4a707c3a929914ac0f6f44cf0267c081884d917ad05992a5b0579059d1bbc86678661820022f1911ee091e468721a210d128cf6067d833f80cf40d7e03688365c0d2c04e14271226bc09b004d505eb24eb8133e05f90267010310e888742074f03abc1d6c0e8f43a3214e028ce0c5f475d2166014ac1a790df8a67bcdb0410d010de087748e1048d4a338235811b4108f4503a3a382002125148548444049d01d081d3c0eaf075b01d410e9293570f9b223dc1b6c0e26039481cd048a80eba45e3a90d43e688ca6458722c3d0c1806010bed0eba452b091311d1e8d7e446d033d81a1c123614ac0e8f446d012351a1c8d0f467b019f00d3806b8036881a8848682435058722b7c0b6085d502f0a6ef80e8c8c4f026a9f318ac80bc782a4a2f19194e8646032282f590cb4899f031c814d82874100109288ca74206219e919ee8cfa433f233fd19ec067c067d833f80d000d0e034681a840d540d86036501a380d4c06b9068b836980d4006c211fe214b814bc079207cb81f501f5e07ce43e021f693e6c88f706db01235146c88da064301ee114ac7cd209288549432a28f1508f208f7024403e3c0f920f1f07c3a6b381f0c1f36449da2ce81b6c04a50d9701b680e52073411e881789172e07ca4acaa156014ac0f6f429a8253d142c844904cb8133008c08f474372245950db2066906fb04f08200a12551c8e872646d781b701bb406e60252222fd08c088a62735049442a4a123511ac08da050388ea428ce093b51d183e3c0f920f1f07c3a3e183e6c8b3a06db06cb80e52073403e525655377c0f5b45d7011440a80259a09289467049da8e8c1ede8a560f95054945e32329d33568a7e026c026ec146c855445eb219140cb4866403330410d0c5a85fc42c881640167e16ba0800849445e32118408c408c60463811901cfc076003b603b9c360c8ecf46872343d0d128cf6033e033f80d4a06b806bf01ad40d2c23614433021dc1db68b3a11b201d910a041bbe02f0a17890baa0b9705af216850b40864602fd0bd682a4a14f809aa79be178c9ac54270a136017ac8bf605fb85a28200210d010de1032080086c24acf21a000868086f2c4b05f6431e0661824a21f381db6075012770b3a287b04954fdf02af9343e6a4e092a84b4119b04a489528d978312015c4597c40f4200c276855f4106020641098109c14720b3812204ea2a4f8925467dea37c8376a343e488e08009f1f4ce6026bccba42ce824408db6036d037581c4c0927449321005092a84720e82010590948843106ed216151b5e05a635ef0549429207ca8d2286948d4106b2824aa1525093c22a042a882a98461c8bee092a84a90256025591824167117e414310d4286a2467b019f00cf40d7e034a22e78d7886618493a1ba91bac86d906db01bc40e4a1a5b095b1fb840f10fff07f781fe40eaa077203cd01f481f7c0ff64a33a1b451b4c8cf6067d8349c19f406c0115c01ef108e08b960800a2cd178d040045e323ffc124e86e94375237591bae86ec46d781b641b6c06dc06dd836b81c9e0e6e036f01b940e180e27039b08b1c0fd29aeb0cee02f5909c284e2426c9ae9824aa19513e9ca2bf055f214f012ac227c0cc30bc7432a219c40cc2a01f02fb231e90784237c0a7209274374a1ba91bac86ec46d781b641b6c0dbb06ff838180e18073610030abe863d866185e3284f53e3e99cc026c81389133e2f5a092a8654511fa1554095204ac053b014f012ac1fd80493a1ba50dd48dd64376236bc0db20db606dd81b841bf60e36071f01c841c9e0e6e073d038ec0dca0725039b0198544e08b3708c10d764e9f0d778200a2f1d3e9c864902fb21850194c860103010211c0b0ca199082d054945e3a3ffc44989a5b07f781d541f7c07a943f4a27fc3fc00ff64325019493ed88609060b827d81ecc840142788313c25b8a15e422aa1b29113e085f0217033d816dc86b00359017540b102cba0b3c224007ff83fd9178e85dc02d5218f80bec92540324865282ff0ca682ce1fb89098a84c0446422334d2b21ba51bac8daf06db01c840e4a1f813f670fff1fed040142d60853443c82212424108868157ca0f3446f0249d0dd286ea46eb236bc0db20db6037081bc40dca21ea432a22a3843cc19860e18a17246db023781bac249e194e865a49a89a83849321ba50dd48dd646d781b641b6c0dae06df81b840e1206f1071d839dc0dca070c11000abe8fed8ca78200a2f1d0ca8847010f7a19c40cc28ba70256a863c0bec864e0306818300a90889e102c04168200a87a5151c217442068112908bc19510cc2a1df45d382278256c39b93e5e8daf024101ba4493410050ca8a0f5049321ba50dd48dd646eba36bc0db20db6036e036b81b7e0dff038281c241c7c0721072b839b80de20e3b0398039dc0e4a072e020b219850cc421bb10df286f10cf43ffc0ff286b216747f3e178c8ca747ff818600c320fef4fe7a86790b30057903162365d167c0cfb06bb8b7787ff8869d0fa49fcf459b219e85e3a862c433c047005d38863c0bec8aef05dd0b6e82e887f3d177ea198023804ad842f88ba824aa12a03a4e85b210c7874d10c820b57458b8cd78964019005abc18900ae216521ffe057902bb02db9167c047005d382ddd095a8d7646bba33d819f606d106cb8329d0cb492bd10bb8bba82b605f68e7aa1660d27c15d42fb419510ce285be08028e164817070c8200a195142ba09264374a37591b5e0db606d7038f80dca070c020b22af90ce40b6e442f8113445d41005092a8482020b236b90db08daf036c8371c0dd20e1603710249d157c84a8054721178727a1ca51cac8daf06db036ec0dd206ee06dd1f6e828e2633836947b74374c24ed14fc28da3b2c2bfe1b6c409a080099cc02062267827141251194e893b452f03e581f4e07b850638a169001a81d50802a10c420682378124e86e94375237591b5e06d906db01b841cdc06f1037281c30157ca116424aa1951196c0a8e0fbc2255c08aa22ea0ca8866142e884f80256c18f02142335e178e864c03292305c290c1951413c2108465b1fb59058a83f9061c15c016be86b8435ca33d80cf80d5b067b9df4832a283b9204c890606db039180e4a073829f105d63f2f0401424107c4c20b419f00d6a168a21a62f1e216036ba0802a0e64241010591b5c8daf073320e3829a1fdf8200a8351085c8382192e0651463d1fb5824aa833c124e84aa0254022e91b8e86e646d781b700e42072629d30401420b24ccc48741ae119ec1ad20ca886e946eb236bc1b6c0721073701c94a7c41001178c899f04cf1033832a224990dd28dd64376236bc1b6c0dbb0390839b80e4a07360330a1744177e8bbb464b831e8328c2f1d0beca0444727a1ca10e528e5642e8836bc0db20db606dd81ba41c8e07220377036e8124e9f99124d0bc745eb8821c4088863c02e8882583f50194640a210a1066ba53a01cec8e77439e236bc0db20db606ed01cc40dd41f8d10298927824aa1951196c1fb04338819c0157c870c4387236d81b760dd607270249d09542efe3f8a0abe4fe79a568200a12551ffe0fef03fc81d540ee4079a03e903ef8257a205b055f238590e18870d46d7836d80db80dae06eb01b98124e8926446f012a102d411c101a4815c20b433382784229c21948114200c329d19f49dae3be709264fa90c9e8200a39990e6c8daf06dd836b80e6206ec020b2249909040481193d042e11750401432a219851cdc8e6f439c236bc0db20db6037481cc80db410260f71a24993dec327a124e86e94375237590dd88daf036c836d81b760dff073701bc41c0c06e5039b07f800ca88fff100301ef1403a7fda0c780614194d0549432a23ffc0cd805450547019c40f8c8f664fa70291c20ee07e94cee0135409c28d27434aa33d819f60d7e03688365c843c31fc144c945a0a0d04700493a1ba50dd48dd646d781b641b6c0e6e037881c30157c87a13fe3066142ea01134256c13e0272c781862fc3ffc0ef407da03ff03fd90fcc1fcf42cc07ec50a92865444ff027fc1edc8f5a454701130a57c1660a1fc17f10a1c86c4467f0d47862f27e5c26c41b2a092a84a9053b0249d09c886e946d786f886678651830b06528fe606548493a530c51341ba51bac904f46d7836d80ce40e6e34c10495438621c391b6c0dbb06eb03938e7b47ee024409d0706db037583a2c249e092a84a9025619fc8fd9236d8173c7de21bac695a166c7e0a092a9ee34fb6036d8124e84aa3ef1054942a11f98824aa39990e68873646d7836d81b760dae06ed01c840e4a06ec0493a249909541f5229d30baf19bf0c5e466fa5174365417682dac17340b38178a08e40416447f011c02524249d3f10249a0cf21e8a345c08df094904954fa99026833c8ffe8e848ffe829c0512829c94c78fbd8fda832a232d8a7bc4048d09423fc09027d3e2e0e2efe0af2789a1b6c06da34790654438601c940e700abe48888bbf8200210e40b04883a09c509274fa9092685e3a1ba50dd88daf06dd8393c0e6c7b82178e8dae46dd236bc1b760e66072b1ee085e32329d17ac8d7e46bfa33d80cf806ca03680317919b4323e11fe7c820802849542411f228f900416837627d251b760c27039b065285e3a1ba50dd88daf06dd8393c0e6c05f6430a065285e3a36b91b748daf06dd839981cac15900ca5064503221f1e859d1028859b9a34839a07b8d184e194a0a92853e13df0401424aa39b90e70873a46d7836d81b7606e9036d0377c124e8926420b2120011bc129233981386178c8ca745eb27c611afc8cda35050bc645eb2323926be35fe0ae41606092a8dae436d236bc1b6c06e903770249d124c8470024004a482002146011f6842609c30a570ef506790ef51efe1dbd0ecf426c079f82a4c15d05afc1005336a19c802c2a2499124e842202410416824aa19510ddc06f4038601c940e70066145470176421220abe4d2d84a482d721de90baa1ee3488085e185e3a1ca40e6805f6432922fec328c17d91b5e393e0b9a056a02f12391d0e488daf036c81c501c5e4c5e166c05cd0cfe2436d1b6c06da06eb03898124c840142b5011c80b0a8431082d0bc643bd219e43d2e0bd646bf233d81a1c1e9b02e107550f504329d0ca88626032d219880ccc0cc60f4f814300ad2076642e682bf911cc09274374a37591b5e0db6073701c940ae0066145dfa176476f47a703af4329d0cca0cc60b43151b3d310a46052b81d792a84123a180c1e8d45230295c0a52075e4767a550809b04e962b30123a3cda0c5f4365233d80d6006b20312079c9171c79f218fe08e60328a249d0e6c8dbb0dd90a3a454b0a3782b89e7a83230b5f82ce050013a8a93e242ea86fcc26d412a33479054943af22938a89415250a4a1466194e9e3403120765818bc86ca467b01a940d6006b2035c01b140da2065a4f2703b7916fe1e5602b89e5782a4a2a58152e6c1a2a8416060a929e4c0767a29fc0c8804d814750fff02e61e2885730321c5afc329d0ae21e48466d940085e3a182116be04d4076f21934120c09264374a1bb11b5e0dbb06ff81c141c9e07360290a17d90ca28c7e0a0b0ca74332833180c481d96062f236590cf80d5a035a816840ad2789e0b4215a60ae22bfa1f6c7892089c277e1d740fce3c2b040045e3276583be60c5e42c1216050d948572067b010311afc0acf17ad0ffa3be3053802270167094f429f849dc329d198c0665168d06d146d3233d819f60d5b036501b003a82317a16b62cee0cf48cfa467b033ec0d94198618bf0da603611d1d86ada1ab93b2c8cf6067d835f80da20d973a3b19dc0b03067a4edb8cfa85e32763c3b8207a207fd83ff83bb61de40a338317d275686ca42b892b685e321b451b4c8cf6067d8356c0d80058142b88bd682002773d28ce86d146d3233d819f60d5b067d016090b028acf3b8f0400462fa4ead26a886ca4567833d80cf4059c02062109015ce13420fe50acf289d0c3b0ed402f191ff61dac0ed982f593b640d7e4360233d819f606ca06d31d908d691daa85e32329d17ac86c0467d83698d77430fc2442059c02e69d6d85e32329d3b308c470302016051ab68cf6036881969187e0f5a47fd816700b9a044e3adb1d9602b8858186ada1ab919ec0cfb03688365c28ce317a0f440ffb07ff0761928ce8da6467d833e8eabc1094206475803ab68c3b0ec0218903ab4317a178c859c02e68759919ec06ca062f275b535a40bd649a881b091edc86800ddf033fc0bc492cd05c3078982302371d0dc88daf036c81c501c5e6882178c867a06bf04b3417ac8c3e39df0bc64ea98756d0c3c15403a930c5f4365233d80cf412cd03c4a2e180b3875420c480c5e4de086ca8810a4f891b6c0470036d037583552715e187e059c39df049444af84528810a497449341525149c1e26178c85824a8c8581867b033ec1afc06d106cb9d1e83120c5e85e3a19510c6806360b55040145e3a18a4082c85f64282830b83a540548426e052184db810c909f2183a178e85aa42d4a18043a42058a095b06544334014e432143179178c8ca74313018900cb4904317ad04d817ad04954e82012911bb48ddf46d7836ec1c8e073a02f12178538d01952188c317a178e9d010ca904954733273fc911c10050db40dd634630634031a8651824aa1cd10e6c8db606dd81c940dd805e1425a892688178927824aa12a012ae092742f1244046eb472950ab805580e74a3fed14ae3c3a0a929ccc03d101f680ffc0ffa075d01e840f128f5a47e703ff80a500c2603e5214000a928b860810a36d80db41cce0d54822fd34fa089f0e558f6e8226011c0e0b415250a520a57077f21e201dee0efa477f81e181cfe0f0f03c101df00a000c260e5aa113008c086e6436e01c980b840b9e0bc505c20810a36d80db412a302a4a22fd34fa089f077da1664189e053e026a8427526926762178e86544e4c072050c68063503c423ff90cf20b8e0810a19451b6c1cd2092a8bc742f902f981ff68f0e433c82e3820428db6036d03758124c89274d1e26fcc1b8e86e646d781b701bb407260d0584a4824aa1951380a1c6443c123f390cf205c2081426cb827c48db60238037580e681aa90493222fd12ce04a446ed236bc1c8e05e242f0a1738169c0661433806518e2b219e4200c8789473721ce1170c0daf06db04f891b8e06e9036d068f04934712c0f128f5a45c3040a127c48db60df981b681bac1be237dd05c2081426cb81b6c06da06eb01c001c1c1c3d077d24f89124c84700d549a3c8200a152538328555053b014e037ba1be20613016640a0a1b1f045fa67f41dee0eff03c301d781cfe0781078783bed113e041644ff042b0085c085e051f03bf90a7c0524026a8677009c2932733b11c12422606fcc08c086e4436c82e78d2f412550b841aa90a1e86aac117e8abe425b012911bb499fa46d786b509cac1255178e85ee02f881e890ef8867905c3040a127c48db60238037583552140f0493222fd12ce1292092a84a835b106544d2704528deb41255205093e24d0f836d8094899ef06eb03769124c8daf06e39a3c824aa4f89124c84a90d1e219510dcc9165436e0335894fc36b81bb4402634f20abe4a92a1c35114e06dc35b3040045e3213141e5c92511def049449688247d123c88d6049da11e4359687f007ef1467898399dc8b27210d0b504391d202e6bfe2050943d0d97036d80db46e86092a86544dd3a6e100cc28a8e055f250d00a7204a446ed236bc1c8e05e14338031fc328c6e10092a86544330a2a3837322afa092a86544dbd86e100cc28a8e055f26e2c37208724439321b640db807080373029e912ac1182092a85e242f0a12b0176c6d86092a9434029c812911bb48daf35f105cd0bc5049545cf817891c8e872646d781b701bb406e62885040145e3a139836e89b60426401328da4419510cc28a8e055f214e0dadc1005178e86290557833b8200c8e6f4d2721b64099204ca02f881bf81cbe5136361a129235fe1a7d42f12371d20686bda08028bc74d92a13200994041002f881e591e2c85c10814236d80e2007a2433c850f4365c1b480d9d9b27824aa29dc0b9c1a7902f12391d0e488daf036c837681bec04a4422609db824aa19510cc28a8e02ec82af90bc28a760723a45941b5e08bf46ed1a52873721ce91b5e0dbb06e38391c1bbe407a0af0056a288f1a4e080306c7d0b8205c21fb508f70a390495432a240a1287a1b0a06db019850db40a8e0d7f82af90bc485e1425602ed822ca04a44d3e8376914f48daf1c1f102846db01b6835fe6a4a357c1d7a080088da028722d19083215a2099818821c8e872646d781b701bb406e63489056a287d05cd072385e2824aa19510ba20cd60d3c84a4829e1a9f867b01b440c4c196a0dca143f34ab19dc04cf84e284cf040c867b034bc138c6a26135c2f5a0a928ca7434e01b440cb48c4e02a089ee82002125108c408c70a1906e6117f04aa0d198460823806aa4d69c391cd494516045fc30f8910c393d1b5e1cb22a4c18b609288ca7452f0504824a2152512bc4c16358c05680b410fff0b99159909c51a8c437224a8d0db205d002269a5e82002125108c408c6091b054942a70245850b417850bc485da2cdd0400424a21188118e285a2160376a0a928500137f19e642ed136a8810a4c38d3ec1b9922ca86dc02e7129f867b019f0353c86a2029a811a850b4174466bc12510d1406a50cd5893b832a21c300e701a65157d070007070141451fc488c70b417382f141255248204a442a3048d4d0c46a18200c336862f41aa82aa4329d0d3806d1346f08bf42302229c9cd41b452692317a18be938709d50a860aa90695137f0401445fa67f4114e105a0a8c0454055f2685045fc14081e2e85494653a6769137e8d27434a233d80cf8069c0368834d8346c065a453799a0853b8661843f021e820b417402f141ce027a4436e09582afa0de212b61a6c903718bf0495432a212b00a781422177f0470124f0495437281bb8a2641150252414e055f414e8330c189862f439b90e70873a46d7836d81b760dc7036d0377cd22419f035141005092a88bf42302229c08a84f72124c89274200a22fd08c0842e041f8416832d21525189c427a089c11820dcc93a70bc509264493a23f881d41005124c8927447f100c8330a17385dfc1969216c2f5a109e22ba0d9492de09ed0897058f24c582304162458f4125524408db606eb02499096a04b402f0a2af91c9c8dbb0e1d070d436e06e682a4a14987bfc489431742f1d161e9a0a05fd05f6825a85e185e3a1615182c2c3e092a8dae436d236bc1b6c06e9072381bb8124e97070bc5089608c10927492e90db832a237691bb68daf036c838581c8e070a055f217850ce41522092a8dae436d236bc1b6c0dc703770118108981292092a8654436d24da91b6c05d9037701ce021b693d209490400421c98c78503078a85030744869781a709b2428187634281877d41001092888c6046383b9c1ddc168a0a330a060f4904004433821b8206456d4cb541ba51bac86ec46d7836d81b760e4f073701c940e6c5656178c955702712540118bc84e142fc818145eb429fc32d41c451c4c8e2746d7836d80db80e4f073701c940e6a56560a928478053f051986130aff83452345d19ec0cfb069381b002aae138a187e13aa2d141992467b0349c09c28c560aaba35fd0d80867c067d834e80d3040da1a5e069c034f0367c2ce689c60503823dc09ea851a43128313864743698a33c519c2aa4181462f42f190cf48cfa467fa33d819f60680069381b281b4c06c202712519c17ac85f918bf040c4271220d8457c2f1d1b7496f446dd81850184e0e560bed04954cad82af9270a0e164386a36bc0db80dda0373012912a4a84954a53212a02304152509fc18384c66a293810de0877021a06519130e074203b003c7d0f240794079d03cfc0a040a0603c62647c78b4651132721e5631b619400c9fa64e43a8464e476dc64ec32723e1e13cc04ce09d5193647dba14080b8a1691322d04004206219e919ee8cfa433f233fd19ec067c067d833f80d00069a035501b281a7406a6068b81a601b4c06a0036106474c8bc14f809aa593a09288ca742970297c2af284d526a50a07320d0401424aa10591b5c86da46dba36bc1b6c06dc037a81c080ddc0701025221418140c60de0a9298e30b1185a89138e15570c7a215280a980a7f05e32329d0cb48c3f0275218b5099c062417ad054945e32329d25a2164e4a33813600aa88bd64537029bc187c108f432d218b508f00cda146d054945e32329d0a7c04d50b46a18682c9c271a0800854945e3217a00eb40eee03e4258910818853e026a833dd2e66867c0d4d04014c53862fc318a18c64c5a0f0f821b040c8c5e98b78200a3bdd0a040b8e0b880598c20b41005317639fe0802875e428102e382e201691082d04014c57a3bfd171c1710020b256292ba057120a9298ab43e121490c46c1525315085243115169d2e3d0401424aa2f1d0ca884c804cb01df1171c14c70252237691bb68ddf46d781b641b7606e903810391c0dd0073a0493214490bc2890e463d94228c4525c6d0a0459ae0802849542a4a617c082c97060b8b236b90db086da46dba13c40a7c04d506d781b641b6c06dc06e381bd40e040e66037101bb80e0204a4428306189132e09bf4693a33d80d3c06a50c1e2281c0872051a4a6103218b92c12550a2284a8277f054944170616d0a7c5a6a0a040a060c2b8598cb4941001178c84d50c1e233d81a4e169145c702dfc29848786077d2550d1e0e8c26021b02bd82cd409bf42062133819ee8bd6483d019f00c8c06c60c110400433d059cd084c10322dd860ce092a90db4a51012a8b8fc1525305e8a4e0292171e8200a12552cd817604c0283b3c1f1c07c8078f01f000f840f1f020b214081b5c86da46dba36e91eb68daf06db01b701b7606f503810391c1ccc06ee039c01c041cac15950252214182f048f87425282dbc16fe0c2603e225554aba412510a9296160bbd05f990ec00794079d03cfc0a040a0603c623c590a7c04d50b5021334137c8d27434aa33d819f6068a0368859cd1aac12d10a33811e00aa88a6e12770401424aa1525082c8dae436d236dd1b748daf06db01b701b7606f503810391c1ccc06ee039c01c041cac15950252214182dd204a50be3258911fae853e026a830982d9a5cce178c978245b782dfc2f748c260309018401f6e07ea07e7a55545eb415252f6a9622429f01354bc4c10010a9296ea4bce813852f128d27434a21a590a940a97029f033d80cf80cfe0b1185a891a5e0d36034481334138e04e9420d091f85e32135409b016230b512133409c48d27434a21a5919ec067c067f034bc1afc0d3603448271c17ac8c3e264b04944270a59d51a4e8478067b01a2849dc1255178e96f4486da12a80a228bfe050309a68200a1251092a8ca7432a214b814bc079207cb03e9c1f5c1579420b213540db4968a06db014650ddc0738047b812911f3e8b7f09b5259b486dc12510a928ca74b83058282e2c971e4b0b014f809aa04e14693a33d80d14069c034f01a942e66174c452f9352824aa59d511dc174443be22e38124c94c72baf0401424aa10591b5c86da46dba36bc1b6c06dc037a81c081ccc06ee0380812910a0c04a52e5f0bc64653a18c818ce146a09288a070b3aa1469190c172545c702dfc1e0e847c12770495486da194509540c7e050302698288c10051e3e17181dfd040143ca01e05082c8b8e2e2104014b4922e382e2004164281078c824aa36b90db48daf06db01ba40ddc10db4493a12a825241005092a8c1e0613053082de804164a63812911bb48ddf46d7836ec1c8e0e66039d0178927da17861b5c86da49b5236bc1b6c0e66039c04fb486dc1005081c5b262c2c5b9e2c148c261db705494b6c0588c2c4816a24b5705a810a940a97053f829f80a0407b1461305b14270c1525178c8ca7429f013542d988632063383f5d0a348c2609d206a58af825a81184c1faa0a04089702e105a3cae24100109288ca74693a1a510d2c8cf6033e033f80cf4068a069781b441a6c06890206224ed138e065a423d030fc122e84a613af040045e3226bc09b0040c433d233fd19ec0680069381b082aae57c60a040a061e8d04004b108555caf643bf9171c0897253d04954b4922e382b1495c44374a36bc1bb4415a0a043bee2b88889702e804a8cac5c10010818967019ef06a54353233d80cf80d2706bf8555c270c10010a92847a023c01031211e867a44bb159c833d233e919ec0cfb06870345c98341385264e069e03528281c28cc19f01a744d4a094885d927a516372bfd16630f03040046bfa1b050d84867c067f01a00aeb456290dd28dd646d7836d80dc213e0278105494653a19e919f48cf6067d81aa80d940d1706d304b4428ce55f6091228da0aea2c3a080085494206219e919ee8cfa433f233d80cf80cfb067f01aa80d4c0d1706d301a8025a214670503815510a328a6e023c108f8200212510a928408020481110088a0eae03ad01d252aae850206bfa1d190cf804d5029f034e827a433fc206414083dac14087b3c14087afc10011afe86c14361219f019fc0680035301a8019fe579a2aec10020800854945e321314098c098e04df214081a4e8f17467b014f89bec10010928854944630231c1d9e850203b2213540a7c04e1495505198200212510a928444022281d250a040746426a814f809c2900b496f0d278abd04e282002152509aa053e0270a349d19ec067a034f01a9408188a07023d0519820025680258484e1467d8349d1a2e0cf60968819e8123c847a081912230dd306a60350033fc140e040c447d0519824aa1ba51bac8daf06db01b841bb406e502522255cacb423d808f41f12092a90db42f1236d81c8e87244380036bc0db2050606ed01bc427b004a4447384ad8200a12552afe04a446ed2376d0ddc8ddf46d781b641b6c0dbb06e381c081c2c0706036d01ce8157c95880ac68416868724ad4ab5c35f92aaa8cf6046b13aa8215040c848fa514434b4193095f414089dfc2f1d0b8a05e242f0a4fb5184e06140bed0c7e0bed0502044b8516045dc2e3808e2249e08028bc7432a21320099209960289228fd18f652c20b8453ea1b5e1bc20aa8862d453792ca82670bd683c901eb90a0454960cf413bb081904944ab5854790d148d17467b033ec1a4e0cfa2acb0d0e4344a33d819fc067a034b0138508008bc644d70422817ac93ae081905a042d12331c2e642479123e847928a10c3e17ad0bc6430814d6824a235f90d808cf6067d834381a2e547a08008bc6421a021bc0818936e467fa18400c24068003610bd68aa0a21dc3af43098a9ec2f5920624b3610ee3bfe10ee077c073f854950a0413f91df70ca746bf21b0119ec0cfb03650369820801388217704cd08190bc64a8b0519c0b048581462fa17e0a8bc17e45eb42af91c2c870d46d781b7027c006e608c1093b4968811e448f429382a4c2fbc62fc17e00c082f5a15cc2f5a178c8611060f8bd6862787ae820022f19184c0877031721b291b2e8cf6067d835f80d2a06ae0271213850b0284c402b08303c5eb434190d088cf6034001b440d9a53560b38538619ec1a2a0cc285d129d312540ca504e1432d24c08693c4d2434542f1d0ca88c960326019850bec873846db072985dd8bbf832a236b90db48daf06db039d80e704df20802849545e3a532d099209960a432531d0b58090f295d144521b7061217ad146718bf0654486da17891b6c0e47486ba36bc18f60e6e0cc304014a3b02e782980436e0ef888df0493a529921101baa171c05c51e0d0db6036d0105911ce044a0256a1bc10de28daf036c81b841bb406e4070b822ed28881156192c198627a412b629528daf03810391c205e529a1b9e070502430a3e8200a2f1d099009960a23040145e3a31f8291e8daf06d704f80082c88e702690289d1c0c8704436c81b701cce0dbe0653217f8423c1255178e87020723839980bc48ca6425502ff8513c1005092a8bc7426401324132c0f2f4326828fd0e0a8e0e46d7836d80e0410db4255051185e3a3ffc0bea0fbf47e301f9417b60fce433c946a824aa195121de129218fe05c202e690cd82a4a329d0ce841ee0da28da6467b033ec1a4e12c2426684e2867b06d589c4062d89c686618328a28ec5134515824ac2dfca16c12911bb686d903710455846b091f867f0689847b011b0847c15c8206418a04fb4129108a822fe08c093160b1b044d0b1b102842c2a36d87134140827a022fe117e8460422a12df8226846082e6858c870b21c350e1c8daf036e036ec1bb406e60727101e824aa127808a808bf4373245950db84f920ca88dda46efa36bc1b760e16072381ce8157c85e1429d01764330c1255171c140f0a01a18a40dd28dd646eba1bb1209e8daf06db01b701b760e6e086da1cb80e6c50120c520dda46efa36bc1b760e470396039980e7405e142f1218589f6c249d124c88df27a305880b2908e605c313e282cc815c027d0317a0b101656086c043926dd13f2055f24e550a3c0c7b0ca30654429d014400cc28c960ca30654465321949199e06700cc306ca467b01ac00d64422e0e1a053a157d0927492e90288200a12551b5c0dda020b21128252436b91b5e1c0a080286d80703010590840083f0a2305d10cc308ff09490495422a02a1c09488539157d04bc0aa90495432a217200b9207de03e2a3ddd177c85280880901283728115445dc1ba51b5e1c16209e249a08008bc64653a1a701afc0bd6483d01868263a27ba178c8ca7430c01864316c1340271433ec34ac2e78252448b062fc343848fc170415b416160db81c9a0ba04a8e2654123a19ec0d2709c30401473721ce11b5e0db606e381b6808c08897082d05e24858866182f0a1768252412550ca8854402a2812910cc28ddf46dd873a86d78e6e8653a34bc0da209c6461f865a881b8d36867b131e8381238191b5e06d906ed039b81c2e10552619069c26a50cd70cc3049442a4a1b450da88cf6034001aa80d18093b42a005548986855482b5017349adc10012158103218bc90390b2d0dae436d236bc1b6c0e47039c104984e3100b8627862d8981065a867d81a54271419f036841a2519fc069609c50b574996a38e9206841561ffe0750459d075582c1248ac62fc313c27ac329d189c107a485b065a834e035f820f427ba0a8812e219ec1b2a09288ca742970297c27ac4b4448fc33d8362c17340b7c0401486da36d80db40416444b811811b8e86e646d781b701cdc072621b306d8436c86e886d781b640e280e2f255d10db45aba36d838f41a2519fc069609c30cf61a4f0bf609c5040042a4a275909d4841a02a7091f867b0d0e869384e2842784f584e7827190c408d2f467b06c882c4858c889e86e482a4a329d0d2206d2032d229bc0a6c13461b6c1b6a13ce1386200c2afa1abe8680069704e282e804ad867b067a8968891e825885548206223bc49dc33d8368c1251178c8ca7430c018640c340eae0773817941ece862d4365236591b2e8cf6033e033ec0cf4068a034e035680d1006ae096684b44123c891f496c024ed096204b013dd040c423c811a449dc1134252433d834e419f035cc313c0b32317a13dc89cf138d0400423482358081885690214858088448e3b824a2152512ec04ba12770400421a810e02064313832d433ec36042f1d0c004b16184c3f6a0c02335e19ec067a08190400467d01a5421141032136c148a0a001526178e8ad70587a1615255a0c160bed0bd6467b0d7e82a0865a8200233e80d10040c447b048e82c4858d85e3a2c3d17f448921a4e8cf60d4b0654431490af83108cd7867d81a54270c1b9922ca86dc05cf81c982f141005251485d0086da17891b6c0724439321b681bac06d9036e01bc40dcc04ad446f0105910f408bb421709268200a125522408502093f221e810fc0416436d249701b6c06ee0949049549388413c0bc289264723a1c991b5e06dc06ed01b980948896711770401424aa498c09488dda46eda36bc0db20dc7037481b881176892642170455824aa25b8096a08bb449321b951b6c375a0ca88dae436d236bc1b6c0e47039c043c086dc2f1d0c14060919cd059902b80309810ee04e248ab85818200a17851c8e872646d781b701bcc06e6025c2215c45fc19511bb48ddf46d7836ec1c2c0e47039d02af90bc485e145cf9111824aa25bc22208abe45cf81c390bc48dbb1c9d0c5e42c0a365d19f61aba0a9a138a09c48c5f434aa33ec6cbc16242c7440d0252411387a7411387ad412550ca886ee038601c940e7010db42522178512de0bb6055f23358330c11387ab42f1d0ca891cf42f9030d80c380c3a065f819800eb2077605ef03d591ff68a06033c847f114ec05d004efa1789211237da0802910046db01b680dec072d039a0329923b6853808f4822f90dc886d906fb038bc13bc858e442309a7824aa478008c08dc74373236bc0db80dda039310e98200a18a410ac0416443f8616824aa277d221006fa46fb217851b5e06d906ed0385c0948896f157d0401424aa195122aa11a9433c019e40ab40abb067703bd81f6c0fce07f703d6922640661473721ce10e72873a46d7836d80db80dbb06e381be80db406f906ef81181117c84a4442b01150082c84e5020f09db824aa19512322119b4298014c41dae07cd07db224f821ae90ff06db01c3055f4100523288414077b2435d1b6c05cd21b7119045030452487fc441c7f741005092a865448bba12782288117b486ba36d81b8c06e5038601ce021b69028445f212b00ba20856022aa452855f410051eb485d0053b113c8200a44011b6c06da038f043601f9c0f5a4890229dc22ca0460445f22158082c883e041d817345abc12550ca88dc74373236bc0db80dda073701c980948866145db05e182c0a13851abe86801a5d0401424aa2098111e0745475da28180cf208be486ba36d8372c2a38330c3d381eb485d0086ba36d886dc1005178e8ac602b2017400bc490b70b1b06d91c5f10db42f1236d80e488726436d01b640db806f1037311258200a19e40ab4100647e7039b90e7085d006d7836d81b8e06f0036d01181117c84ad442b020ec20b412550ca8910802f121785173e11100252237691bbe8daf06dd838580e740abe43390661824aa1951176c096f0330a2af91cdc8daf1c2d10e7092b0495432a217200fbc05e2486ba36d8392c43b424ac12550ca88a06055d81e941e9c07a807ad2435d1b6c06ee039281ce021b684a442f0a2e7c176c19860dca06ee0392822f90948896e0bc30e474393239391b5e06dc06dd837680dcc070e0252222f9096c2afa0e4a0738080305e282e690ce85e3a1ca40e6805f64328a1828653427d90df48daf1bf706790200a2f1d0bc48e47439221c951b5e06d906db0393c1c7607340653219450c1405f64563015942d441525194e9040083d8c5f88448e2f8360233ec6d341578200c8bbe4737236bc723c333831141b6471dc31fc3b342f19194e867a4852107785e32329d0d14906b467b018600c32405a178e8bfa05ff8ca682a084f582a4a410018bc908142a601b491b4e867c067f034e80d3240da2080421e09000a8f0971040048028494839d0661836c8df682c40596826b04e1836c8724836c8e0685e32329d21028619083d2410c32d41525178c8ca74317231790c3006750cb50bc64653a186482d41525178c8ca7433d233e919fe8cf6067d81a000d940da60361105f82a4a2f19194e868a468ba1a3119ec0cfb034001b280d8006d40820019690cea1043062f218945eb412511ffe07d2127705d009490495425f0130025241251208e329e189e317a0dd28dd646d7836d81cdc0725080305e1831f05f6832c093b824a2329d0938196a0a928675030f0c5f82a4a19d0189c317a124c89274241011c820b41b2919ec1aca0cf8365a138c13d608a010321b5e376a17ac840c436121a0067fc12a82f1436bc1b6c0dae06eb010590904249a0e70100620430401436d03758082c8481124d06e5037701c9408c088bf424aa17850bc4896e04ab84a486d78dae8365062e82a4a14d8148e1552080286da06eb02499124e84810238841682a4a27f827a41291114c105a187c13b2200219520818893b467d233ec68bc33b80cf01986

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19113 23208 == neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19113 23208 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 76, 79, 90, 113, 120, 145, 168, 193, 205, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b38 b39 b45 b56 b60 b72 b84 b96 b102 b103 b106
