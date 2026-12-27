import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 81000834017453136196747268) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 81605370723245044522893318)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 31337759285257) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 101715094462601) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 22542605918217) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173)))))) (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 131403384971431)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))))) (.fork (.fork (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65425170161687) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943860034904130))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 137221566992417901034094726) (leaf 1646665))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 1663051) (leaf 50033081294923))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710733) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 121510062301325))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945543) (leaf 114912858267791))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510599237781) (leaf 134705007206549)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804116164807) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 142057860575698924233867414) (leaf 1777753)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 144476007398866557538582734)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147497805479605312215908520))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867061)) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 2023543) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528306077785) (leaf 66527500640313))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4276537))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4211019) (leaf 4243787))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4276601)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4456839)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4522391) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4456865))))) (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4440509) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4424133) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825957966) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 1925235) (.fork (leaf 38119047188) (leaf 38253281302)))) (.fork (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38924746820))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 5210681))))) (.fork (.fork (.fork (leaf 43491762747) (.fork (leaf 5390985) (leaf 5472915))) (.fork (leaf 44968337983) (.fork (leaf 45639508545) (leaf 5571231)))) (.fork (.fork (leaf 5653161) (.fork (leaf 47116083781) (leaf 5833407))) (.fork (leaf 5915337) (.fork (leaf 49263829579) (leaf 6021709))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd912248328475530cc9042887a0265530c01042a875842ed223090bd78c0a411e61e0b0f98822c43da21f9114048331c2d8e1ec704ed85f6c18761edb04e3873ec3a0e3429061082d0412221fa10bcc82ab4182a1ebf047c87f44150a08ee9a14ca2c410a924298600874443c220b409814c3004109208550fb98262c3c3622890a978cb446e921e0f0e888784416821edb05ed8276c2fb61ebb0663821ec6b621f910668822c4185235890fb485c942d4a08a50ff785c7c1812169d0fb8856226e9308010fc4856946b121f31045887b443f2235b1066387b1c13b60c3b0bdd8271c3a0e378912248332410a21e810aee877443cba16ad0f5f4912610920855045482f44185208ef05428a1426f1317dd060d8286c2de61ef3046587e6c5d112d898654833226b1317dd0a8582c2c2de615f304658216c5d130a390b1c8318c10c60c030fbe87cf245130c010b888244416221e0f05a087b6c13b60cc71ad887e446e1308b10e8587bcc143633098e8e82f7246130c010edc883c47fe2152f048882c4416821edb04ed82cec198e3c091ad84e8263e6208b104e88882618a21e809e04c212415a217290fda8233270131f5d0be94a0263c1608b10fc88d6c27fe308010fc48cb4473e208f30fb98262c12b623d1042d857cc4be30b0b1ab84e7c62fba1e0b0ba58766c11620c63043187b0c10f21f3d1978c300c187122f198b8823cc3c16174b0ecd822c42c7208790631483c610021f890f0d8546c163608f30b79857cc3c161d8b04f98d5c63e6208b106288594452a13171840085f743ee61e1b04ad88f442f3616f30465858e4147216190f0c87a043cb21f3c9438c7fac143608f30f798786c12b61f9b1dd8ccb4447a12bb18e8e87a226763080916d848ec62bea0aac9ed8c5f942fa52db1864e82e226b631fb50566496c613e239b18e8e85a2253630c7504c64c6c6186a1d5290d8c7e243b360b9b0479873cc1316084b12188332416a215289658c300410aa0a210f108a2c629f209d50fbc482c619320ab89f98c2b845e631cf50f064dcc618c608630f618570c4c61333184798782c11613d31840085d2c119608f30b7987dcc2a161e810ae887cc25c631d0b1b18cc14417b926318bee82d4c3a4617231118c7cf42fa6151b0b798756a48631f890ab4875a41991303184c58762c2f1608f30b79857cc3b36151b0bad88f462fba0b5306318218c3d8615c314e8c7cf4124617d290e8c247417b93ed184d08e6025da308f30ad54db462bba175d06644eb463b961cf304854cb462fba168311f04f34610021e1b058d823cc2be61e0b04f985cc47ea31dd10f404bd4610aa0ab9045c85a142bb12b518e79823aa66a31feb040d823cc39e6156b047585e343a9929518664827443d01215195708786a7ca31e5104a64b9463fd632e1050d4994618361f930b798796a64a308550aca87494192617f50e96854b43cd1285193c88215260a31ef3050d481462de60c1a9fc8c757419912f91841c85c842c7127918f0a823e27723098d15c8c276c128d33918600821243fba17530eb182d8c3ec60c1f044f8da4417122c110bc44da46180208550f5d826ec177609db0eed830ec3db61e8705b382d043ca60b710eea823125e23286111c04dc463ee61e809388c5d4c78c21d530aa98578c3e260cb29688c788c10c53511840085f742cb20a590f9e87a047c230b1b0af9827ca6c2317db04738f18274231fdd041d8e044187616a7053e4b0461812157105b88ac02702317530f6d82f6c6ec209db0bed87c4c3cce08e706598578c3aa523e18ac187cf27bc3178916f0c5dc4168135e1842482e242f120c0904b8830a243c308f30ecd4fb8611c215e10f404db863b8620611ac04eb862fb609069570c23cc3fd532e1847987bcc3c361f9b16904d3863d3216991c70c29f415b20b409870c5eac18c61ef30fcd4bd86134e1efc9bb0c7b6c17b609db0bed8799c11ce3d619e308554a5ac30a7d0b3087c9c41420b8894b0cf1843aa531618bc68553242c317dd0fe58786c3e7a15fd1d30c5ff43ff12a618670877843d0122618b1a8f18610aa17530bb982dcc1965386186148a1867a020ca69830c766c18c520619950825e27f4316990f4c8f6826f4317db065349e862ee209209dd0c30043fba0c99054c8f68616822da1853e8d68610760c3b0b534e6861012156094d0c276c3e4d31a185ca830a243431f3d1f50c23cc3c352ea18e79824aa6d4315fb065c49a8613b615fa9d50c59e418c632a18ee588a8639e60b9a9e50c212410aa17bb0583830a4172a0a049850c7c9c414309db0f5d4fc863bb617069790c748c10c61ff90ecd823cc3f95332184ed85eea46430b891e90c202418512d21926085f726a4321210bee4948615b20a7c9c90c7f7412860a43053e48486121a1e0d04da853d43e79262184008786c163608f30af98572c2cd60a9b0ecd827cc121a0c630f4082f043d6a09b504e0829e417852bc1840085f74121a1e0d14e08200c3d0209b50f9e4a7062fba1f7304f9823cc2be6166b0ecd82c6c3c1a086306318200c2efa1f3c9a60c200c3e7924c184318318c2a4616c30f9e483062eb20cb89fa0c276c3db52f418bee8320c3d061f3c9da0c7e2416a6099d0aee48d06171217890504875c4185125418bee8218c18c62c410bbe87cf41006091d0f06499062fba088504318318c6882177d1620c2474121934418bee87cf418060c39051c85a943e313f818fc482d4c2ba61dd306644ee063f120a3f04cf8332247031fdd0b218210c14f935818ed68770c18c5398185d685e0c2c1931818f218310c14f93e818edd8ba063fb617fa9b40c7f743db6083b04ed830ec2bf616a7055c8790c14f924818a7a8783271031fdd0f5d826ec13b61ddb0f93828ec14fa157504904ac0616823301861482f6c7a0317db043d4b40610021f89062f8577c3b7e26009880c7f742ea60b43046185de42f5d26018f408332415e632018b798762a44031f890657876bc19913401840087e243ee6098b0f4082b7c1991) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x855046a87b5458ea23389cbacab642e6129758ba08234479a217af1ff889ee4484a3a758579823cc2de61d9b0ead88f4258eb08551fda85d0411a23cd10bd78f4e46a693fb586008215416821edb0aed8276c3bb608fb0b0385c1c4d6a17310f05823cc3ee61e1b1edc8d4d476aa0854935ac7b443fa2090504774cad610aa32a9187c87e445aaa0bd5046a87b5446aa1e0f05b48c0d477aa08550fda894d411a217af1e9c883c46a6b3ff11a9c494d618020849042a82d043db609db059d823ec2c0e09470663823342e520bdd0568878742ef2098d0a9c8cd52606b0c0104c089f543c3a3bd505ee49f564baa3bd58ff58286c11e61ef30fb98742c7b7208b092eacbb543f6a0c8d0afa87afc7dab1d1d1e7c4bb5610aa09470aa38276c3bb60b0704e3853ec3c0e20e90b988782c161608f30af98786c12b6085b1cfc8ed566202096519aac59942f3123558ab2821527aab17990bbc4b556688a1e0f0bb48200467ca1feb050d823cc3de61f7304c5855ac15d61e1b04ad8742c3f360b8d102a85d043d0230559a12822c240ab0c01042482154452a0b410f6d8576c17b609db0eed85f6c3d7609470f238571c10f636950e9487da4185136958424832741712178905948fe92452b3415064e87e24662a0a290668833242f5e23d10b9885f4411061ed10f5f857d47c71331586008212410aa35a516d285dd414c21e610afa82e243d7e1ebb04ae8276c185a17bb1d5287c8c18522c1585ca823ba682b0849042a874a415aa08350fb4830a42e621fbb0eed85c1c2b8e20e899f2c300410920855064e8ce942f5e08d106688e59415aa08350fb4830a42f761fbb043d8276c3bb617db04a385c1c17b60b4116d2830042eea0a610afa824143d7e08ef04ae87f443e46173104968782c11e60aea9cb2cd6946cca2da50afa87afc5ccb095d0aee4d9961802084905a087b6c2bb60bdb04ed8776c2fb61ebb0f238571c10f60b891fd2c30a410d20a09053485ab42fea2da499d2c76e45e4a36c49ed2c261417892da58fda832326b4b0c0104248251c168e09db0fed87b6c2f761dbb119082d02754b0c01042485b743db617bb0ebd85c9c16820c290f3082fd42bea0cdd0f344bc96109208551a928bf143a521f690568830a466420b3a9a92ce494524a3e449c92cb514524b08830aa1854bc7c4b27b91712c7dcc15e609f3047985bcc2be61d9b0ead82c6c47a134258e9085cc2484b08010fb98256c3d0223d10e90891e25f8b1fb5064e8f7143bb609bb0aa38831419193dc59d7c821225b8b1d5d0aae8b3e24b8b08ef0b42854ba538b1fd1047785a142a5e277913dc4db16116220f10f0582c2c11e615f304ad8216c47a208830b4e8f9145a8a21f89062c300410920b890bc48798416520b41056887b6c13b60b3a96a2c300418ea0a211ca2c26342f120b4710a2c7f6c3b753e458424821543a521f69061485eec13b60b3b04a38a6c415a1344585b48c1146e1138458f798742c11613045842485b8416c217e11edc854bc3ee60af304f9823cc2de615f30f0587e2c3fd61d9b0ead82c6c2e621ed11b82823443ea217af11e88220c5732094704ed85eec185208a9168082f7417ca1f090a944dc16180208551cfc85ebc3d0a0cd112028218c2a862b9910828251c7e820b409082c30042a862b99044e85d1c18761ffb065c825842bba3e39041687afa480b084904418ae64128e174704ed830ec2f761ffb061482ae41152089916808b7e63fde15e50638854a273f31db911e88220c43f308490fda8ae642a8e1ddb1d7cc5cec158e0ad10b948233279f3095d0eee4b3e6199217d30bc5857cc2eb528f99f708200261f31769129c8ace44b712f7999008546a6ef31f410f4049de610aa17dd05a987dcc15e609f3047985bcc2be61d9b0ead82c6c65a223d106318218c2f5e0a8504778c9e63a4617231e3cc7cf4158617d29a3cc7b142b0924798b988216c2be60b0a983cc7e2416a6098b04ad8e024199127b9840085d843dc21e8099dccf484168123b984ed8331a7b7308010b7082d843d0125b98fda82b34198e0ac704ed8776c3db617bb04dd8551c59721e0f0bf08ee642a5d2cb9842482154193a0c8d1f9c8c2e63ed208e906144fce618020b890bc4879845bc13b39863985d52567308551e9c88ce62aca1e0e9e9cc21542fc2353984b2854ba4a7323d91ad84e4e62ca208b0949cc776c137531398f038776c3bf53e398f46880e4155936398ff5823cc3c3632d11bc44c8e62d1222398b7985a2a787308010ff58286c11e61ef30fb98742c7411203995c88271a7fb31feb050d823cc3de61e1b04ad87e6c47a123d9866382b1c3d8e09db0eed830ec3db617bb05838271c2e4e09bb0aa38741c71b12ad98f0582c2c11e615f30f0d8256c10b63bb09c6ccba642f5e20f11ff8854bc54b23459042a85b743e6208b10f68831442ca22d010ee8857443d7e08ef055685ab43dea1685056e82e5412092a598b6e822a468b21f310f688e66268b31e0b0585823cc2be6095b042d88f4411062b989bccc5a242d521ddc9dccc550c57331fb5044e8263247330c01055c832e42d3208d905a04e6662fa21ebf055685ab43dea0adc974cc300410aa3429060c8b7a43c1e30190a978cc642e4a16a5045287fbc2e3e1599060a85a74168208f90b04820d4171133198fc4821544f5232d10b1c8d6242e9608cb0f98822c411e616f30f688912413160bab0664824a410a217551e9882c5411de281985428241260330c010424821543d0a0c990f32823e450a20b410aea8cec418512de986008212410aa24690a9787a1411320c99047c8a1443fde0b410f7287d5418521ea50a90822a476d208f30f0587cc441d31ed10482823bc3fa223b10f5f4eda610021f890fb98262c18561e810664821c410a208b104858542c3a161cf30b7987bcc1256168b0bd5831141112175504e28561248d315a513d48cb442c72174b047987dcc1316374893d4c20043f121e1b0a8d82c6c11e616f30af98782c2e961d8b04f987cc41162) (ReplayFast.packedGroup 6 0x1f3d0b61875325a270ab9065c87d64774139138ea68a44e56a2081a9889cbd043e3a3e138f0d8b84e55c20bdc9b09c754c3fb61d669d09c30043fba17530eb182d8c10de09530f338759c13b61fdb0f6d85fec5fc720b105a04df8e13b617db0afd82f6c194e0ab91ef1c2d0413320a7c9af1c7c9c14f925e384ed8799a73c708550b4287a142e5d21e385a987fac143608f30f798256c3f363b7c9971c5f7415d61e1b1d3e830b269c70bb504a64938e12aa0c550be24a38e73462d6317324838e10021dd1146e87a0413c208b09db1c2004116215290f848230414212d63840087e242fba0b530ff58206c143608f30e7987bcc3ee6098b0ab582bac3c36095b04258742c3f360b8d0fd1879f43e7a0bfd061682d742eba1dd1146e85f4c19921e8104588d68e3d6608c10a944e68e10aa17dd0f918548c11de168519ce87fac11e61e1b0f9e8260c12ca1e3f0ee885f445b7a0911138e4c28e2fba156b05758786c171a1f3d05fe858b256470bf10ed44cc8e16a615dd0bae877343a9a1f6b0475833ac11e61cf30f798262c12b61f1b066d8a88e42fa17d29911c7e2416a6098b04ad85f4c2bba175d0ee6833243c9a092917e1c33ac136627c38f798336a77871dfd0b394af0e18aa152899e1c215416b20995065c8b4742c0925c38a9487704176929c38bee82d4c3cfa09c30f9e85f4c17fa0b5d04964ab0e7c0624c30b988742c59871ef3050d8b99249873d8317a18b9925187156b05758786c171a267c97a1c20043f1217dd05a987fac10360c1b050d823cc39e616f30f7987dcc1316156b05758786c12b608db044d8742c3f360b8d17a087cc44cfa1f410a9182c8c17461e810fc185f4c3e42097d051685d741992092904d94f60e10021f890bee82d4c77fa0a510f2887fac10360c1b050d823cc39e616f30f7987dcc13160a4b05758786c12b608db044d8742c3d020cc917a087cc416421f210bae876a4145a092d062a831cc149a15230be98e37413653e03840085f74150609830f9e8786c163608f30af98782c13e617310f9887d0460071f610f404800e2fba152305d187cf42afa0b4c9dfec7e243ca23cfd0a9182e8c73fa08f304c58db4273fb1f6b0aee8c7f63f1217dd0bae8773419921d8b0b798546c65fb1f3d117ec55f43c993cfd8fc482d4c2bba0b5d0bae833241316178b0479857cc3b36175b1dbec7e8c56fb09c30be94cdf612b61d5b047985bcc3c160af31edc87cc252fb17e50b3c4c5f61252367c90bec7e2419921fe51b3ecf37417b9267d955685f7274fb0bfd0f9e4a9f61002388d1fde8548440fa17310f9887d043d022a1d1f1e481f62a86271c9fdeceaf42e621dd10fe885f4411de2dbd04798766c57392dbd8400830043f120849042a87dcc13161e81066485d0414522f5c9d5ecd2f4573a1d9b047987dcc131628dc9a5ec2004180217dd0f9887d045c7a0b411f1e823cc3b36086306318548c3e7a1ec30bd7832643ef21e070eed877ec2a860ab89f1ec90f410012e3d840087b6c13b615fb0aa182ae419720c191fee823cc487b1f730ab582bac3d020b8d196e4ff763f1217dd0405878ac3b360863063187c8c2a4608ef0f9e82d643d860b7d0b8f85ebc2ea208990b14824a43fde1f250aa24cb763e42095d05164f3762fba0ba304d98564c71bb097d0fc14a37610021f890ee885f4475512f5d85a08576c17b61ddb0bed85c1c10f631a1135a4b576180208550fc885d343e9a266d1656854841302239d0f0d82c6c11e615f30f058766c13e608b10b9889ee47b721fd10a978783c11de1e651e4e8220c573b086319cec20b42bb9239d842a8d474110632d10a97825944e3a17310f05823cc2ad60aeb05c68f27411de329d8f91825743c593c9d860085d64197215fb0ffd8276c18760b070ba38781414c2168c938ec7b443fa208ef0bac8781419722d1d935082c1a6a3b388d045885cc43da21fd10be8823bc683a1e0f1edc87dcc543b0af3047985bcc3b361d5b1afa4d07610aa25ed046a87b543cca0a65135a854bc160e1ee104ed8b404167608fb0b03828a47aaa0ad092f6c7e24109232ed0ecd823cc3ee6098b13dc833242a5e0a2915b64cbb6109217dd04318d7d418c615230ead87cf42de61ec3057985ebc4f720cd10a978adb62eb23ca10f028276c2e0e1f070afd8776c2fb60cb90fdd824ec2e1a39a10614499b610aa2c6d1dd68e234116229c50b984b1b610aa1e1b058d823cc2be61e0b04f9822c42e6227b90fe889712775b08550bee8cb442a5e1685047787f443e4617310f0582c2c11e615f30ab582bac10b60b8d1556c58b43f460bfd0f3e87cf2595b0c011eba8b1342e820a21046887d442c423cd10bd78c0b43c1e2a2d04418cb442a5e0ab90afd85fec3ff609db0fed830ec2f760b070b23876ec2e8e3ef49516c200452ea388d045885cc4484a1d21047985fcc1421302d93e68e234116224251d3a8f6e24f9b0801042482154110632d10a9782ae42bf61dfb0bfd87fec13b61ddb0fed830ec3e7617bb0ebd82c1c190e1d870b2382f1c144e1d670ba3830a43ada1f6d0b46829b43fda08130bba830745a1a1d850b6a828d464a226b50f3485c7c2e621d310f058581411e608590fb982fcc7b721e810f7885682589b0c01042482d043db615db05ed8276c3bb617db059d87aec11f615fb04a38309c2e0e1e47043d8fbd43c1e310d0bd782b4414520b290fb68e434691a08831968854bc157208130fcc4d2366e1a08b11c46c782c161608f30af98256c10b635f49b86c5b84484a0b611680823cc2fa21e0b0b984b4361106168d040e8554a721b20f10b708f342621b0849042a83344185208a9190687f44582a26b49906c7e242e621e0b048582c2c11e61cf30af98262c3c36095b04258216c199235f504418cb442a5e0ab9044c8b7e26beb17dd05a98218c18c6152305918f1e27deb0849042a8edd418521f6905c4821a414120c69048285fd44d6a08ef0b4685cc43e46088305858218c2be6085a9dbac212410aa08e9059485e227aeb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29070ff58206c143608f30e7987bcc3ee6098b05258786c12b608eb046d8742c3f361f3d0be98800c14a228dd0f288ad4c3d021f3106648c7f418aa0b210ed44a41e2fba32070f9e855f412fa2407047987dac3b362fb29903c786c11e6339d1ed985772680f1d1d0e7b4901e644633229c03c31345d56228b0bb4821542fba1fdd1cbd8d1ec2c7e3cbb0497822747ef61e2305918548c51b61f3d0b3e8aeac3eb20cb90afd85fec3ff609db0fed830ec160e1d670ba3854142daa15530e818b62a7ef717dd04ae857743fd60a1b047987bcc2ad61f9b05c687e8c3cfa32e29cbdc21242ea608e5067285b947976082f193d8aeac3eb221aa993dc208c15320ab9189c85de268f73e5b139d8f2ec415608010fc482d4c2fa21dd1173287fac10360a1b0479873cc3de61f7304c58786c12b6084b0b4d8742c3f361e8106648a37411621fa31ad18ff4a797732d119958786c2a360b1b047985bcc2be61e0b0ec5827cc6455273b85918548c1746313b19688ccac3c3608f30f0587fac673a1f30989dc5f7416a6162f146d87cf42cfa097d13d587e2415663b7304798262c2ad60aeb05c68b76c10360a1b0e7987bcc11b61d0b1eed85f4460660cc89eedcbd0c2e612ddb85ee87874673a3edb04ae828b42eea2d8a9f6dc7f742ea6094705a38276c3fb61f270bb38759c14fa34db86598f18416261552946dc2d4c3c36151b047985bcc10161e0b0ff585c6c3eb61d5b0be98ce7410021f890f9885cc43e82317d0ba84f96e3bb21f890424821542fba1fdd05a987a4c62d635eb1db9823cc3ee6098b0ab582bac12b60b8d184d85f4c16ba32e30f16859f43cfa17d115d587e8c19921f590514832e4185215fb0bfd82e5413b61fdb10a982c1c2ece1d670f0e8541478c209030aa94c26e2fba1fdd05a985d4c3ea60ab3148d820f42cfa246b15d58540c15460cb916d5832ca52370801060085f742ea61da30f9e8c28c13fa1dd115d587a0415321741055c8da04168215fb0bfd85d6413b61fdb15398219c2ece1d6704d1879cc78c217e30b294d7ae3f1217dd05a98786c1236151b058d823cc39e616f30af985fcc3c161f8b0ff585c6c15361d9b0b758762c16d609f30fd182e343cfa0bc30f5987e0c2bba0bdd05fe85d742c5a0cc90ee88a37476c5316b85a98788c1646152312358786c2a3608f30b7985c6c3ab61f831f3985f4a48d717dd05a987cf42cfa2bab0fac8a9cc156627ab8be989dcc12b52bab8fee829f4732625f30f934b6ae2bf609db0bb3496ae10461ddb0f3a85f8c5ec121ab865c8b47414092eab995589cac4456166e9d55c260c15061f3c9955c7dbc3e46282b1c55824bc4a1632d09c55c77643fa23e031055cedcc11e6095b1e598a30a4e57228b198589f2c7a55332b996888cae7c2227b89e95c88ac3b9e32d10f0d8546c163608f30b79857cc3c161d8b04f9890c44f72322b99f987cc244571f2314158edcc11e6156b05758b82a505717dd0f2a890c41316158b19e582e2a4f971dd912c585da4639533cb8479873cc3de61d9b04158272c6f2616b91d304c72e2fba2e650ff58206c143608f30e7987bcc3ee6098b0ab58786c12b6084b0e8587e6c171a274b0f9187e8c3cfa304a93a5c20043f1217dd05a9877442fa228dd045887a0419923db9046085bdc2d3a2c4b04fe87cf43cfa1fa3059185f4c3fca15289625c5f744096167d0f9e8548c6097095d19714812e18021fdd053e8e64c3e4e09db0afd8251c1972096116c5c7ed42d19358b974585d4a4b17176917328286c5e861ef30e8585cc25d171f2706538276c2fb61e67047388c2a451717dd04c182a0c3e7a1e1b0a8d82c6c11e616f30af98782c3b1609f312188838c7c05330b9a85855ba46173c61065985c4c2aa5350b93058942e1236151b0e7985bcc2dd60b6b1705c2e343fa2329c9305c7f4449e53a0b8fee85eec10f630d304ed85f6c2bf60ca7055c832e4153225209005c5da447e61d9b047987dcc131627b919f9ca374116123f39afa8256c11e61feb15ce497ce13b617591b504a7ce3aa631f38bf1829f243e717530f0e8554c3aa626f385898c14a75e71f2304318766c11e6156b057582e34653924f3842a8220c65a2162f04b285da460e62b7313b9c23cc76e71feb17324adce2fba0b5304ad8a30c3c461f2305918548c2ade17d30f9e8f9ce1566167d153985d643eb239929539c21542ea60cb90afd8276c160e17670a8285e54196530738ecd823cc12b63cb297d9c5f745d261fa30f268548c6767157d0f9e48ece39e608da9ed9c782c3ed61feb0b988794479fa152305d18c7f27d672d130a98857ec13b61f3a9d59c276c3fb617670eb38f582796708010fc482d4c3b360b9b0bcd87e6c10b608f30e7985bcc3de615f30fb98262c2ad60aeb06058236c3fe6089b050d82c2c171a1f310b988f6e43e8217510508831243e4215dd0b1682d742a462a229c19c766c11e63e3c9819c7f9413652033842e876ca7fa717dd1afa87e8c3cfa0bc29de9c7bf43bb609a699e9c2e24164a22d30f5d4b74e15320ab89ae9c7fac2bb925d38fcd8e74e3de629d3850d8577263a71ddb0f03873e27da71d8705c38276c3bb61f870fb38898265a71feb05ee48b4e13b61d869e69c2d742fa52cd38b78876a269a71723054a8201271a71f8916e282d4a61a70c010bdd821ec13b617db0afd82f6c5fc52b538bee82b0c55260c629ea9c90c43bb92d538439877726aa716c31a294954e114617d30acd873cc2ab521538ecd87e6c11e61ef304c58286c54a7243105ee4c94e15961fcb0b5c8201258a725e30bdd4d14e13060c629229c2d5448623f9304314c14e3bc60cb29029c23cc19153f9390f08262a5f272ae10eee4de4e2fba0b55121887e8c10c61d8b0f3e85bcc2a361f3c92c9c2c843d0139938fee8ee8414fa0ab9135087c9a5d271feb0ecd857743b9a1fa29549c25f41365329385a982b2c3f96095b0b5c85f4c2e461ff89449c5c8c2fa530938bc6823cc2ad53f138bee87fac103608f30e798786c11d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf30f358247414192e5f840087e2444be0a911ef38d87c422d225f918f8b67c643d2c5f98c087f7268bf1fdd0f5d8abdc13b61e4306218d78a7f3f08010ecd8216c11e615f30fb982c2c3d021dd10f984b67e2fba0b530f318258c3aee219e98cfce74c3a15219f84ae820042bba1feb050d823cc3de61f7304c58292c3bd61d0b052887a0411ea3f1f0f288fe027e3f1f89138f82aa42fd9271f8400820c43b520b210f9848c7e6a3e2e649e8fc296418b21e949a8fc206c14361cf30f79823ac3a161f9b116787e8a6c3f35530b5a82e6c56a20b4c990fc9a5c13063c1f97288b992583f0801042a85f7416a60ae90f74857a43bd20c170aeb82f5c2b1e1d8f0fc78753c169e08cf056785b3c1202163d173287fac10360a1b0479873cc3de6098b05258256c3e161dcb0495823ac14b608db0e8587e6c18c61fa304418760c2f061f2305918743c111e17d30b428a5f42e1e216f11674c5be41822d1290b7c7e24109208550f28833241152175d107385f443ac23a0b0614823a4575e0a5504aa876a413661cf1047182a7455ee0b8895d7c2a74739d33af840087e242fba0b53166785a043dd209e90ef487f9c2bae158f0ec78753c169e08cf056785b3c12020b010b1e8313c11ee2e650ff58206c18360a1b0479873cc2de61ef304c58292c12b61f0b0495831ac11d60a5b046d87fcc11961d0b0fcd8318c3f460883059185f4c46aa302f05088a0bc41ce23469417c2ed41699302f85c185a74779e09550b5287b8c13653bcf8fc487f643ac222cf0f2882cc41992175d1ce7c59c449ce1ee30547826cc10261f71062a8abdc3b121cf10ed448b3e3a9a0bcd0b984b33e10aa3c1704418c6dc5a9e3f4f0ab282fda7e9f2b4f042a8559410aa09650e7b4ad3e2b06269711a7c21542aca090e96a7c5f7416a639770e9e8298c2cc61e630ab18574c3ba608d7056b875dc2eee095f043f829fc187a1e3d0469824fc121e30f70b4e8e63c3ac2095d0aee87fac143608f30f7987dcc13161d0b19154e63e100231170e79853cc2b1616cb0ee5824ac19560c6b04758dfdc7f02175d0aee87fac18360a1b0b0d823cc2de61ef30af98752c11961d0b0fcd87eac3f461f230f5c8b83c3d020831147b4c43e10261f71157b85e225c1f080105008f5dc581e0b4d0b6087d043d82280e9607c200417820ac10ee08a03e3c8a1fd9040a875645fef1f150baa4dfde10020849042a828a449ee155105a682f043b821e45040f8204c3ee22af70bc4828d43ed21d531629830a255ef1ebb05dd8276c1876176705b38a58249ef0bb51c7bc7944169928f793dc87cc261ef27770fc18226c2de60c1b173249dde5cca0c1b0b798796c2a3a17929ebbc20043aa2212705e082d3272ef317717324a5de52721e8698bbc5f7410360c1b050d8586c39e616f30f79857cc11d61ff30e8587e6c3f563de7120b87e8c402e3a970ac1855f43c9a0b4d0ec682f3414a2080116c387cc43a020a109cdbc5d1c18761ffa98dbc20042e4a0955191b858043c021501185b89a5c2b6a2e65040d873cc11d60a5105a64a2de56a20b9a985bc5f7416a61e6304b18574c3ba60c3d0f1e894dc622e1cf304758cb5c77cd25378ec982f7442a61feb040d87e8c11e61cf30ef5823ac75ae3be6991bc5f7416a631170e79853cc2b161dcb0635823ac2ab608db1ef38905c6eae1e6304b18574c3ba61d77061e878f4176a1e4d1749823cc3bd632d70ec98854c3f463ad78ee6857343dd932d797328306c143616f30f798226c3a161f9b0fc187e8c2fb20bcd0f984dd5e10020c010fc485f7416a626970b3e8560c2afa097d0ebe8793413661d8d17328286c3de61f9b0fd187c8c164617d30eb287d943d2e1737045b82e3c153e1f9f062f8797c2c92094904cf857dc3f9e0a6f0b3c87a042e2239e3044e888042a422b27168982d042cea39e6934bcb994752f17dd0ff58286c11e61ef30f0d87e6c642d249784d985f4a712f3f170f26823ac39e631169f8bc2d4c3b1a2e931732823cc10360a1b04ad873cc3de608db0fcd826cc522f2da70fd14c45e10362e64908bc5f743ed608eb0479873cc3c360b9b190bc7cf42a461fa29e0bc318c59861f9a9a0bc7f142f492417840085f74126a1d350f264805e3f120b5305b285d942ea927e792f18254a77cf08010f26827043a9923e78bb3832ca7bcf08010fc482a4413221d4c9cf3c768c2dba15fb05fd85fec3ff609db0bed87f6c187617bb0ee3876ec2e8e086d165c4939e3bca0c449c73c560c39e60b9b06314839e2fa21f309fb3c5d4c3db60bdb04ed85f6c3cce08e706598f184438d2d679733877ea6acf24c712b3c21542d0a30a694b3c30042a22161105a04f99e12ce2e678eed87a1a6ccf1ebb05dd8276c1876176705b38f19e78c21e529633c5b642c1233d29233c2d4c5f4e17d316908878412b53fa7844a859ca5f4f0b530f0d8546c11e616f30ecd8756c10c62da7859185f4a6b4f08010b1c820e42e4231a785f087a02434f1d710bc44fa9e180208490ad8876c43b1209d69553c7f743d761dbb04ed87f6c3e4e17fb053e87d64197130a785ac832e2414f0855065c8a9cc2ff617730ef18d84a564f1fdd0f6d820ec6ec209db061d857ec2d4e0cb91893c2c0c14f921278ea8879e27c4f0801042a85c9410ca17cf0f8a82bc42f8a1da9065082562684f17dd0f9e87e0c3c3608f30b8d4809e3a3a1ddc9fe3c7f742bf61ffb04ed830ec3e4e17471ee348f1e3ae60cb29ee3c29f414ea168c9ae3c5f8c2ad925c78ef18799c3aa529c7855c8c4e416f121c78ef18754a7d8f0c01042a87f7417d217e90bc787d3c199e09cf0f9c82594498f15fb1d5985fea518f160905c44c31e3fba17530eb18e84c39de09530bac8759c668f2e81065c48d1e3ca20cc89ea3c20043f1217dd0ff58206c143621e30479873cc3de60b5d0fb98262c15d61e1b04ad82b6c10961d0b0fcd87e8c3cfa29c30f9e877442fa228dd0efe87a04199208b10b398230457852d87840087e242fba0b5305918548c1746) (ReplayFast.packedGroup 6 0x7e9104798262c7f021e5104588742c3de617ab0baa85794b1c2081ebf48c782c2e161e4b0f15822ac2b5608b11c5f85d543ca20b19040a859c43c895291842a8273497421dc30fd7904443a5e1e852b888fafcee2250911732562463c161d9b0f98820b410c550918ff58586c11e615f304c587eac94221754bb88c5d7496215711843d85f6c17b60ca714b38b17c74154b11bf0890c4492215311840083304163143118be885774ba2308010ff58286c11e61ef305258742c3b52173105908dde2922315dd050d87bcc3a1620e6a088db044fc231f730579823cc2de61e0b0ad587fac3b361d8b0baa9c84410c54a11a4f08fe02e4231f890aee85d74105a3f81049485cc2d82308010fc49cf841892175d13dc977842fa21e0b04858542c3a1608f30e7985bcc3de60a4b06558232c2f561da90b1c828e42eaa16a1307052f8661422380b9f0d57847f02098b04798782cbbc3080113dc8a3dc717e3f50aaf0d17844f726c60a2f0c5d543f5615f30b0d8b99293c315e5040f89dcc3ee6095d0aee8206c18361cf30b798252c11966ae10e9782a74b1c16ae1b67090b84c5c227b90b1c58b8617b26c60a170c200414720cc1041c5b38610021e810f8c9ae82a9c31f71040987824192621deac70c7dc41026203f1a2f8a59c2f1160e19d1f87a0281c31dab0bd597d8639e61ef30b4d87e6c17860c62b3b0c7fac10360a1b0b0d823cc39e61ef30af98262c2d361f9b0fd58fe0418c6175505f282f0acac30c1b050d8586c2de61ef30af98232c3f361fab0b1c8318c3f721754b730c276c100d4e6184538329c3bb617db0b838301c13721604b530c211410294a618b5087a02e4c308f30f798262c3a163f812e30c794411616c61840087e242bca092904588242c2a161d0b0585873cc2de61ef30af98252c11d608cb050d8216c2c7215dd043187c643b9a0bc104a65ae865f220800a5d0c5da4c74173a184798262aa7433aab0bee58e8610021f891f6f90804b5420c81054082ac42d620b490ba495a8412aa1d1d0bee82f7410363a97169f8b94439e6097d046d826caad431d1d3350c2a248d430bdd3d50c81442d155aa18fc485f74ce4216490f24942842c7a2e65040d8b4fc39e61fe504258296c11b609b30f499c2843ca21528b850c31c43dc550a1bd9085f745cca3a97169f8b9442afa097d0ff28e25ace437b812d909ec86b2023ed4ad90c7e242fba0b533290856743a9e3b4117288206c752e1cf30abe9548611d61e4cb290c20043f1217dd3a1087ba413d21fe70ac7858f42a7a2e650ff58306c143608f30b7987bcc131608cb044d8742c3f360cc906319b0843d261f830ff08839ad84315a50bf087f62e8431f8905a99f9043aca0b650bb287d943d2e08b705c782a7c3f3e0c5f0f2f91f043f9e15a539008fa8476e547c1a9e0832942eaa1fab0af98586c7da953c1850f93704ab821e1b2ee0c23cc3fd63ed4a6e0c220c5ca23ed4aae0de70414de1f233f605e70610aa09950b4282d64f982099f0b8e9db04fd831fa30fcd87bcc14363ed4bb60c5f742a461f3d04c18d54c2d6a2e510bcd877742de617cd04b583032f9830c010424821542fba1fdd1f6a8206c1436161b1d4b8b94439e61ef30af9859f43afa1dcb0fcd87eac2cf21fa3100b832bc3c461ea50b7782264182a17390afd82fec13b617db0f6d82c1c3b0e1f270bb38311c40fe1505053e8f1842c6a08930bd482c9410c23eb2bf20c7e242fba0b5334208b9943fd6081b1d4b8b9445a7e08f30e79820f42afa097d0fa98262c149608eb1c4b8878c19921e4d062a8c7f4179a2cd2b420c20043f120a9104c895e047da9404185a982bac12b617d3059182d743c5957818bee8ea5c107a3f12bdc0c200410aa172526c087c0411027d8104b28585afb033de704758e39c422d4d81842a9c204d1023b7304798262c14961d4b0e958786c2cb6768133408563c143e72010fd287f3aed03085504328747acd031f89042a833242eba2e65050d87bcc3f360c630fd187c8c164615232a40821943d1d5481842a8bd0465a21d1304b28f89ad103085504328787ae1031f89042a825942cca63010ac78753c151e3b731732823cc2c362d3f04c5857cc3bca0cc90fd58bfdac603710104008327c2a0217012c808905c2bba1f6b0bae823cc68015901840d873cc11d62416b880c5f7476e608f30fb9928043c5e1fcf05e78b9945a7e3a9717288779415c6157d1c4b5280651f26200b900c805c65a230e0b100cd8e45cc942018bee82d4c3a7a0b3d0b318798c12c615d30ee98235c3aee0c3d0f1e85b4c6f7e293f0fc48c9fc189221fe9bffc300410aa1fdd0b4282ae419721f590bac8f78a6bff08550f938d62c13b6177312e3487fe12ba1d1d1f6a8854c3fd60c1b0631823cc2de61deb044d857b43f0615f10ad28bdfc3e3d20ff8ff5898fc2bd92f7f8b6287e243a3a3ed510a987fac1836161b0fd1823cc2de615f30f9187dcc2d56168b0fd587a5451f217550f1487a2264ff3ed50ff5823cc13161deb1fc085d743a3a16f10af6481fe18020b11048882d026f7f1f1d05d285e4c3cb633bf8b7988efe18360bdc9edfc57ec2ff609db0fed85eec3b763ebf10d3830a27d7f0849185c821526d7f095d0a8e87772757f2429041d88cfc697d22bf8ba982d9c15ce34da9a5fc2154517e1fdc9c5fc2944116128bf8f6d820ec7ece376104ed830ec16e60b130f3385a9c53e5233f861d85a9c47012d3f9e1f82d4a6a7f0aeb04ad8b69c1859293f84ae824743eea303f0f768d8fe3fd6263f8479877aa747f1619048c82052647f1f2504f285d52787f1feb050d823cc3de6095b0fcd8a45a607f091d1e7c480fe3fba1edb05ed820ec13b617db061d8799c11ce16a71e308b17c2aa63f670ea982c4c63e521df9b33856227dbf33af156f82154469e156519af4ab7e2fba34df0e9e82cf411ae225e9a6fccd7c76be24170475873cc10360b9b05ee8318c101a3d5e9dafcb97c3fce2c1e99afc23dc17ee321e9eafc20042fba09350a9a8905c11d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb533c949b9243dd21639046585bccecd3179b3034559a610021f890bee85404147a6e49283482e6c2f361f9b042d873cc2de61ef30af98302c119617ab0585858e42eaa08b1049485ee42ea1506985a9981a610c64069843985772ff531751045857ea610020b5337149c2a419a60ad3225485bcc1196151b0b1c828e42dd27aa90a80926a418c608630f5985d542b5617ab047987bcc13361d0b2614526a617361f9b042d873cc3de615f3060585eac16161755045885f943fca1750bd54c7e242fba1f3d1b1c82b0c18c61d9b0fcd823cc3de6098b0bd585d543fca3f910aee512a616a60bab0bcd85d543d660c62b854c5f7416a6692927948563c3a9e163d209453ca62fba36391da09e4a4a65208f30ba58766c2c721f7d063154ca62fba0b530f0d8256c2fa62017390082eac3efa16f30465858e2f25317dd10d094122d25317dd05a98327c15be0a3d2094c5f4ca0925e2984798256adc530b533c1495f24193e0adf2a1485f4c12b6155b0479873cc3c16174b0ecd8566c147208632614c228c3bf21f30aa14c270c18c628b7120b5e0a6100217dd05a987ba42b1e1d4f0b1c85d2c119608f30b798256c2f365ec8abe4c5f746c723b413ce487cf42d860c630ecd82e6c2f3608f30e7985bcc2ad608eb046585e342c7208fd0f265e72616a61e1b0a8d823cc2de615ab0ecd8756c402e5ec995be8318add9317dd05a9874f4167a0a630f318258c2ba61dd3056b8257c2fbe087f053f830f43c7a08d30b6998d249e923f8104c58562c11e61cf30ba587dac3b3657490b1c828e410c66951282453d26f692413135a455d262b361f4b05cd9e8c2f6934b4937249ad26aa920bdca5a4def44e0a21e51199858d263f120c490eae95524d8921ddd22a49b922aa93091d1d5f824fa8a9308013d44877743be21feb28d8823cc3ee670d10f405f926143209e505225b92610360a1b32b097d82ac930855051a82b547d7e17bb0fdd821ec13b61ddb0bed8799c170e0a873a245b1263f1241313c245d12619261d250f298204c3b0978498ad487772b0934ef1045f9a02411065788a824c5d2c2b560a9b0ecd858e42eaa0c630fdc82f0aaf130c0104249e624527e093f11c087c9c194e16a704ed85f6c18761ebb043d820ec2f120b8932c4c5dc43ae233b8bcc4c26fcb512093f0fd688e043e4e0ca70b538276c2fb60c3b0f5d8251c10f6083b0fda8b2e2f51320ff0eee56a2610021f89048e9cc243aba1ddd0ff58206c1436161b0479873cc3de615f30ea587f2c3bd6099b0b4d87e6c3f5615ed0f768318c10c60aa905f887a8419520bc3045185d54cac20bb90aac85fe2e6132e130fb98262c3bd6099b1fc09c4243d7609db0f938b17c3a5e490905ee5642610120a310f345242682626760b884c20042f120b890fd887dc439e2081f0ef68579439ea16450f40824ac2a561cf30b79876ac3cd60b9b05e587a6c2eaa090d06318218c178209c105e18228c2df20a78b404c300410921fdd1a5f9cec42f120b890bb8875c416820809303855fc639ea1e80b3f8c7f743d760bbb04ed830ec3e4e176705b38f1842aa627112ef8c224c14f96df18b1a82454196575f18f9187f443e621e0b04798c94ab3e3098b0ec5823cc2de61e0b0579907c6100208b10f988774444114ef1862693dc48de2175d343851bc695e252910441905c48bc14af1862a98bc2e5e31feb39308286ac5e32e650ff58206c143608f30e7987bcc3ee6092b0e859fdc42f121ebb39d88276c3e4e2c5f2ef0874bafee31fb10fb885914103d4f718400830048b6208832c38985c418aa34bf18879cec4103e17890fd885dc42c8a0b410f15854ac2a4208f30b7987dcc13160c4b0f408fe042aa21528b0b8df1c482e30c011a5f8c43ce762081f0bc482e242bca17710e788fe041682158b0b04873cc3e3e0b2b0ee25f1c62eaa1dab0e79824ac621e73b1040f85e243f621644ac38c7574d0e315dd050d87bcca0e31d0b38e8581c6185217bb043d829ec13b617db061d8799c194e0ae73dd8cf1843aa617e30ef1956c2e7631fdd0f5d82eec55ee09db061d85f8c3bc61f272ad8c8afc14f965b18e798566a8b634a310fc49a2c418925eb12da8946c62c3641310af987eac2ea95eb1aba895ac411e61feb2da855ac610021f7304cd96d4410360c1b050d873cc2de61ef306558232c3f3608150b1c828e410c609190451831643d0158b1862c98382d163080135a88315482620bdd048e94cc47f02098b0ec5823cc2de61e0b0ba582bcc717e1f31051c9ccc619421e80a998c20043ca208b10f058242c2a1608f30e7985bcc2ad6084b0635823ac1196178d0a948d38c2b821638a098c7fac18360a1b047985bcc3de6099b046587e6cf4630a390431857e411454a318e979d744d6a20c553de896384103e68311fc08262c11e61e0b0f25878ac717e5fd0b418c7944dfa208b10485873cc1296092b2fe8c2c6414896fd18538855442c8a15290a9585bcc18957bd18ee18d6043b360b9b0479873cc1316156b04758fe042f1a0b510ea65d746115245d12ba887eba8ba30849042a87a14ae2266d106145c74610021f891c5f87cc4135209d10aee87a043fd656d1847987dcacda31fdd0eb885e243d760bbb1a2f8276c187617e30ef187c9c14fa2c5f115f533463f1217ab0fd587bcc2be61d0b0b0d87cc491a309a90aee5c346eea21cf306558e8fc2c7208cb0b798542c717d775184858e2faaea335810fcd91d463de60a1b2da8c75742bb96b51aaa887ebc6b021d9b0fcd823cc3de6098b0bd58fe0417ca1754aaa8c76e4d4a1655185708c69a8aa3080105e087c62b2a3091d049f5a5461002158b0ec582e2c39e616f30f798566c15e6176b045185e3418b21e8105e0969463d82094cb528c20049b221d2f3828823cc3c16174b0ecd87cc4717e0a390431877e4194208a30f408566c39e614f2b828c20043ee6098b0ab58fe042f1a1e5104588242c2a161d0b0e7985bcc3de6094b04758232c2f56094d0b1c85d54178215e53670536463bb2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52c52c6296c12f58b090d0f0682684958b0bc10f405cb16caa20800a962c20042fba09350a9a8327c181a166b04b5823cc2de6098b060d8a94ab18b363905f094312918b17b506065c3166c720bdca862c20043fd63639047998c12be8b17410468820042fba09750bb8905143dd209e90aeb82b3c2a7a088f219c9a0e43bb609db0aed87aec2f121d61121487f64189e08cb0bc185da42de65959060d8c0fa828b0849042a87f74b88a097705bb858dc867268390eed8276c3f761e0705138229c3d760a7d05cc91c12b88b1fdd2e42853bc2ede1cef0477829bc3cde0c6f26c28581c3c0e09db0eed87b6c3e4e09bb053e85e242cfa1d6112148d4442ade17830bb490be414721f310ba5823cc3ee6098b107190c129b0b1fdd2182940e42ade7e85053e87c9c13b61ebb0bc4875846c721769181f5fa1610aa0b99041185f8c39f234290eea856e4100e0c0704ed85f6c3d760c270f3387f1ca80a6a78ae42c30043fba4339341c8776c13b61fbb0f038289c114e1ebb293c85e2418425f052782829f2be0b1fdd258285d4a9e0b0849042a87f74197a470584119eee439f15b058bb482f72d60b09a9066452c163ac617630bb654c16937217bab182c2b846e214305860087f74800a09db0f6d85eec15f60807058382f1c3e4e176705a08fafc13b278050e77823bc3ade172f0adc829f478c208d105cc855d4104634290f038241c3bb617db04dd8259c2c4e6a790bb885f8ca80b1e530bb68287414d97805842a87f742ea668390e8282a14118609b8a002c21543d7616070fc38251c184e1da70f33973e4106a65f93f7c9f7e429de1dcf045285da4a3f17df9842a82a143f5e15cf045285da4b3f165f9842a831bc150a08aeacfcc2154a3f20a850b57987e2a3f31e6f30fcc20446c7221d0bf7cc2154f57266f9317c96be4150a1d6eb37cc21542ade0a8504d756be610aa62f90542823bcbef20b6eb17cc5ebca07142f98f058fa846b115cf9b5bc853bc39de08ef0b1b879bc3b9e1d6f05b7831bc114a17693dbc97de443a2156ebfbcc2a6c17855f79a81c87eb43f6a3abf1f5f8bc44131947799bd088e02f6f31feb3d3c8d8e2d6f30c01219c8776c2bb61fbb045387d9c16823ebf293c919e43fea7e793c3c515e6677e096abcbcc2d4c15a640e10bb48805ae2f316a5045282bbac2f308f30ba5828e2fcf31fdd0ba98768c3ac60b63065e999e63a860952a33cdeae4f0f17a798479969e63ee627b8b53cc3004171208210ac4549e618021fdd0ba982d0c11861f3f0bd78b2c411a21789061087de2f0f308550fee829f478c2163533dc856bc2aea17710bf185624ba721e53050e85db2cf730849042a9eee63c2a0c290bb8875d42b120a092e9c58ee63f5a098ca1dcc212410aa17530b72859bc155e55b99a1482a14d37145b9842a914e42aca71b8b4dcda0e4937309db0b035c6e63fba17533d5c9a2e43e8608c3045e878cc3e7e1ebf0f1f91ae63f5a32b4bd5cc21542b7e0cbf0e77854fc10de0a850fd687ed4d072433904ed8776c3d7609470aed87eec48522cb8b45cc300410aa1fdd2c1c826bc107e156f05429a0e413b60c27219c8776c2bb617c7045382d0414da0a7d0bb8825d4ca7143398b7d85c1ce0715d398fee85f1c114e0a6d053e994e62fc6176ca29cc212410aa16f7057b82a14d07209db0b03873e42baa52390a82827642df61efb04fd8776c2fb61fdb0fdd82dec2d764438a91cc21242e0e1f0704438776c2fb61fdb0fdd82aec2ef644398614854243cd15839a3ec940e2d0730afb05839c0e613b21504a81cc3004757e680911c087c9c2d4e09db061d87aec10763de0a3ecc21542baa08351f5f85eec3f760c7b04ed8776c3fb616070b7d85c1c140e1cf904ec826e4140a172eacecc5f743efa0ac30b1c94ca411e6174aa0ecc20042fba1ee90a9e858e42e9608cb047985bcc1336150b060d85774c5b20bf90f9858b6612ba08a2a16cce18447017cd984008262c2b161d8b0479873cc2de60c8b0f5582bcc7a3e1e810ae08aec2a1b317dd111882d4a81b316f30a8d5fd662d127aa10eee5bd6610021f890aee856a419923d1f0f40857043d821528a5acc200411621f310f609ccc286b3176704b38f19abab308010fc482ac42d6208890f6b59566171235e10b0482d02b2b308010fc485f7416a678990bb292664ef321d9b0bcd87e6c99d208f30b7987bcc2c7a1f730b5587bac3bd6165b04658286c2c720a391da0874643d020c59052c826842d4250590fd9829cc18da17eca82cc7e243d2a15a93624831b42a3a1d130bf65de662fba0b5306318218c18e641312ba48ed0439e6091b0aad85f4c15860bdd0f9e8305c3b1e1f8f05a78233c2d9e091d1d5f8313a9333080105a9878d4172e169f0b6f8577c17be1701354c8218c18e6413105ee82474f8316a998fc48766c2f36085b047985bcc2be60a0b046582c2c14721f310f54827e418617899840085f7416a65fa90f698274c17661f532ab4831348a3235810ee18766c1736179b0fcd823cc39e616f30f79823ac119617ab0b1c85d543dd217b918b8824d43a6a154ca28cc20042fba56e90f1a824d42a6a173d05cb85a7c2dbe15df05ef854042e020a3d0b5797ba42c720a39060c970642f3616f304b58e604f8333abf0eaf570661092085505a985d4c18c60863066185ecc10e617230f3782a14c5d216f30aa582d2c2e56096b0f8c8756473021d5f0e88890a43db60bdb04ed85f6c16761ebb0b03821ec11ce3ebf06598245439f21f910b68822c416521d0b0ac487bcc39e217ab0ee287e142ea95ee985a98232c2de60c1b3b3455ba616a650e926748218c10e642e90b1c8232ca5d316f33174c306c2bb942e9840085f743dd236390aee533a6100217dd0ecd85e6c11e616f30f0d8232c3e7a1ee90b1c543a63f1217dd0b618318c3b360b9b0bcd87e6c11e61cf30b7987bcc2ad60cab04758232c2f56178d0b1c85d5411fa15190aa6824a4102955698bee959a492d2163d1b1c9a5a62aba15dca4b4c20042fba) (ReplayFast.packedGroup 6 0x23550ec487aec3b7609db0fed87c9c168e570d0fd6821dcf6f22e64ab86c8e041319670d8fc4821542fba48f504798782c2e961feb0ecd8318c10c60cc30f11993d43ac25df513dc85d8429e60af304f9873cc2de615f30b058762c3ab60b1b3c5a8d7d4158644a90aee87cf4ae6a15a904fe8748c18320cc90618828a42e621f913dfa950342aca700caa06c7f742ea61f430461878cc3d7e1fad187c5c0363fba6ff504ed87c9c14fa164334045bfd610921ebb05c4940e4d0120809216c5efd610aa15d5041a8fafca60a1cf8a9fac5d4c2ece09e711e35f7d666423ebeaefac30043fba0be90bf487fa43f1208550bee89ee42ec214f30579827cc39e616f30af98582c3ab60b1b1afa9e2d489520ac30aee82c542b521f3d0e918323c18620a850b0285cc4160e1f9104ed8581c3ef164f58bee940542c7259e50fbe9919291eb0801060087e2410aa1fdd0fb98262c18561d2b0b558786cecea0be90bf487fa4f6f227b9217c8a3dc11621ed10fc88577413520cc90514821443d020ca10ae8828e4191e08cb05428f2842de609db0bcd8581c18c60cc30fbc5d9d64f723639217c820043f120b53147b822c43da2200b0fc8857743cba09a90664828a410a209290b1487a042a420ca10ae88228414721f4b0465873cc2de6092b0b4d82eac2f36175506318218c162a0a7306619676417861e23217287a5411da0aed0b59827f42d8a0bc504c285514183245b8acdac30043fba1fad06468263413ea15f5053e82d0415fa08d113d05dad63f5a0c8cab5ac2d4c193e0ad304e985da4402e15ab2070823ccb4f25328a15ad8254e2aa431524aa8318c10c60cc30f1182474d16978b585a9994d42fa568b584cf878fc149e1db70bb49e4d4c66a0ac32b9a89ee29e6b16f30ec583322ae6b17dd0fb9827cc11e615f30ba582c6c10720c030f9e58cd616a65a790479994d42fa61d5b0b7982bcc4f71653585a9821cc6ba57935840085f7416a60c19066087df4ec6a0bc3054d823cc3c36095b14e85d8d6100217dd05a987d4c3d6644350aee87fac11e61f730f75877ac3c361e81063687cf43e420b210ffe85fb2886b1f89042a8797493aa15d5041a8fafc2f760c7b13dc85d8413b61fdb0fb9853cc15e609f30b038281c11e61cf30b79857cc39f217790f058582c3ab644a9058d87e442b7235f50ad485cc415f20c30a4eac5f7446aa232b0f9e827f42a461d23061f99be42ade7a790fc48782c2b561755058a856a411da27b90bb0853cc15e61cf30b798582c3d561d8b061887a54199217310b62828a43f226f550f5d8276ceaaa17711c405bd56180208490bc482e242ee2755504ed9b55418521fbb0eed832ec2e0e1d090b18859842a096d558f1882024800975558600821243db617bb0ebd82d04b2120c28a4aade9e43b357155b78a90c5410021f89042a85f7416a63639217c90a5418c6086306618788c9d2a09fd041e94054180609230a9187ff43a4608030479828e43ee60bf304c5830ac3a5616ab0fa58232c39e616f30425824ac2d360bab05e182b4c2d661eb3121885d542bba0b150ad487a5411da091d0b76833242d8a0bc50527826142aca5e950aa2854a4183209190fc887a042a4215a10f689c6e2bd2b1f89374ac58a411614e958bee96794c8ca1f7d0b1c85d2c11e6098b358a855a43ad2091d1dc050a563b36179b047985bcc3ee6098b0465858e414724b590ab4875a477026e65278a933a2c12b1d61378a98c54123a0a4eb78ac24743b6d4f158ecd85e6c11e616f30fb98232c12d66c64b58ac2d4c18c60863203496762c62b7d15218ac24743abd7d158bee8d8e485f247e504fe820f4f2f26fe5280a823cc3ee60a0b0b558786c12b656150bcd85bccdc2b08cb270ac58e496b20a38ab0ac7e2410aa17dd04319b5946bea1e2304918300c3a4615dd051c8232c2de644a9058a856a43d2a16c50f98855943da20c310a9090c12a02b17dd0ba58766cffcb0a3906018218adfcb17dd12188914c13160c0330bc51f96b3ca64650bb482d4cdaca1d9b0bcd823cc2de61f730ab594ca41196096b05c68274c2c726765051c5679616a61f53056990b9418c61d9b05cd85e6c11e61cf30b7987dcc131616ab0f0d8212c119624310b1c828e4f5520c5537ac50b962fba0b53056187acc3e7a1e1b048d8546c163608f30e7985bcc2be61f8b0ba5856ac3d561d8b04f9858e4147224312bb2dbd642ea967658400821542fba083d0a8c87464e0ca1e810ef78328414ca40412cac5b5962fba0b5306318218cd2ca083d2cec831ccaad1696585a990384c8ca0bc3100b8248c15365e290be95b996100217dd0ecd85e6c11e616f30fb98262c1196096b1dc08d69c147216030f2c92b1473016c659ad39c19414717465856f97e92a8cb091d051f591962fba1f3d26748786c18c608f33fbc5c196100217dd0e8c823f47da21e80afd2c5da4f6f23b40a7d2c7e2416a65ba504ce82b7cf6f21edcadd2c20042fba66c53052854d4166a0c9f0b80828f4127a176928d291692ab4b081b2fb08286a8b4b0bdd10a98206c18c61cf30b4d82f0aa34b1f8905a987d4c17ba21530ff58306c2c360c630431823cc2de615f30f5985acc11161deb04cd8596c3cb61fab042985d54914a15a904ae8228c2e2a1ff10e89877b2914b1eed04f6857143a2560a585a99909415a6712527925bc9642a60c62a792c20042fba0bdd10a987fac1836363906318218c11e616f3056187dcc3dd61deb0f0d8232c3e7a0c6d060187ff4100642e10f4082c843bd97125840085f7448a6243110a98262c2b161d8b0631823cc39e616f3056185d2c17d60af304f58546c3e7a0c6d060187ff410061ded21708964c1471642585a9947149f8a245312188262c2f1608f30af987fac2eb617d3043987b729f8b2e1305a9829ac3dd61deb0f0d8256c18da17d30bee82d4c17ba2153060d8318c10c635f50b79821cc2f660923046587cf43efa6ba10b7a87bb2a38b1f8905a982d942eca17690baa93b163f5615f30b0d82f72cd8b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29770ba2593f6e7623ea70eb085c44106e5f7d387ec5a942a6e081304628f99c3aa55f7d85a99ede4b97a42f904799f234a02a0c63043185b0c13864069286c54df618021fdd05f485fa43fd217d705c78213c3c9e174f066787604b8fa7e7d19688546c2de658bd0ec5890c2fcfb17dd05a9921f44862245304c58762c2f1608f30b79857cc3b36151b0bad8318c84fb16c304e18a742b8fb08550aea820d411d23ebf0bdd8276c167616070b6882de290fb17dd05a9976f43f225cbd04798782c3b3608b106318218c4f7216c304e182bcc13e616f30af98756c163629d0a1dec318c516e154caededd6f43b3608f32e5e5d6f6109208550ba98318c10c60cc30b618270c3c4626311a148323c2c0e150705428276c3fb617bb058385d9c2af616050faa82e542f2a0c290659875c414ba1f28ae5ec20043f121f7304c589ee485f244bd84589ecf43e6158bd99688786c2a360b1b285ec23cc2de615f30f058762c13e64f3d840087e24665628f704589ecf6717e1e5114a85acf6180208550bee87f74189a0a9d35668220c2f0615830b4194e74847a0be90ff485f5c109e0a4f0f9e87ed43c360b1b3f4e823cc2be609690aea820d47d7e1e0b04f985eec4f7209db04588581c3f220b78a11ec200418021f890424821542fba1fdd05a9979742b621db10bd8822dc3d6e16770fc0876dc993a1f3d0fda85594e7620969051a82b542baa08350f0d8246c2a361d1b058d8762411e61cf30b7987bcc2be61d613dbc8f2ec3c16174b0ad5821ac3b361eab0acd8762c3d961d5b0af5827cc10ee08b10f98876d42d720c6d0fd687e443da21d7f0bbf82dfc3ffe17ff05ff877fc2bfe09ff0f7f90574199208510494858a42bba0bdd0f4085d542cfe1e5d0b76832842ba20a730fbf879fc3fb21e950f1b85f4c114608ff060c85b1415661fa30a7f8330c39fe0aff0e7c85bfc12fe16070abf8301413b653f505819a0e282bb48d10fc45f976485259b4af2ec21542aca34bf252e8fafcfd3a745d0fda855a43ad2609ca52ec5eec10f60a7b04ed85f6c18761e67065382b9cca39745d8400830043f1217dd3f4e911b43f6a09750eb08757c168236390f9e854843c360b1b354e823cc2be61e0b04f987cc43d020851246898272a73b1fdd0ba987ef4168617430fa18230c2aee0c5f0aef876fc117a1ebd0f19878fc656a1fad0bb48f2ec3d7d7e9d8bee932742ed2489d0fc89aa74109e1f3d0f0d8ccac66616a9d8bee911b43ac25acd0eaf87cf4f93b08b12e4ec786cd93b08f30f055327618020849042a825042b621db10ab29cec42b11489d8bb4823b4de39509dad66911b2c13b17dd0eaf8ee045ef21f3cb78ec2124bdda501d04ed87aec2cf616070f339a53418521fbb043d829ec3bb617db061d832ec194e0ae72c8e9947610aa1fdd0ab29eec2b23b0c01042a85f743fba175305f487fa4171e084f0ba78210468521f3d0ab28f18418461e1b048d8546c2aa60cb30479873cc2de61f130f05856ac3b36159b0ec58756c3a120b890eb08f2ecf7da1f30a80ec21242f760bc70614829b43ae20c5d34a6875b412f617db0b135efb63f12084905a9859ec2c0e1e6734a68d0a418520cc3053d87e8c187678b5057387d4c78c208a30ea982fe417a208130baa833242bca168eaf76c200418021f890424821542fba1fdd05a9822a41592646d05f485fa43fd20b8f04278293c2e9e1dbd0f9e855943c36091b0a8d82c6c11e61cf30b79857cc3c1615ab0ff58766c2b361d8b0ead827cc199215dd188b855742fa61fe50baa945b43ac208b10f98821443da21e810ae88323c11460a850fd18f284198609db0b038d0a2a2db154f0fd682634128e154705a38276c3bb61fdb053385d9c3c0e1dbb0eb38f18468520b890aa98330c181216930fd18263c176617150451591b6b0da446d842a85594d011586d8eb09feb4f55a5acd04cf8757c147e3cbabfd6c7e24109208550bee82c543eaa08d5066a87e54172a0c6928d6890a4133e1d5f051f87cf4e7621e1b0a8d8562411e616f30fb8856ac3b161def0baa9c6b62bca0cc8a8d6c5d4c3db60bdb04ed85f6c2c0e0c070473856e419660c23047c5eab6180208492de68262417420c090534821a4b59a0801060087e2410aa17dd05a985d4c133e1d5f061f828fc3e7a36391a5f8786c1236151b058d82d0411e61cf30b79857cc2e820c210f05856ac3b36159b0ec58756c13e61e811dc0822c43e6209290ae885d542bba0bdd337c855bc14e617d3045182acc3f460cc321168276c2c0e1e673416873e4194e1dd50bed8239c196621f30f5197d12845b1fdd0ba982c1c2ece09e71e30832cc3d4671b90a8282c0c3ae5682d842a87f742c0e1e670e7c877542aa61d530bf1829f41606090310f9854147e421f66ade6c2004180208550bee96b343abe1f3d0ab28786c2a360b1b39d88d2fc11e616f30af985624d4f21df304358762c13e61fb10fb882d043b6a3b810ef7854843d020851048c85f02b59b64cd042a5ab3610aa4fa53a3290ad43fea1fb52b5a999343d6e084f0aef91334c99b15651d5f5133610aa235539a6828d47d7e17bb043d8276c2fb609470f338329cae994f4d8bae85f441459574d8fee88e042d1a1d530aa985f8c3a060a7cb9a6c2124a072680911c087c9c194e09db0bed87aec10f6178905c49e5363ae23d20aca6c7e541965694d842a878543ae26e4ca8a6c2d4c2fa60bc304ad823cc15356e4d862e87ca29c9b0a2d0aee8ab8415d5664d8bb48200418021f890424821542fba0b533386825042b621db10abb87e04b11a1d611b1c90be411621f310fc887b44f91a0c6304318330c3c4615dd04d4820b410e659d934b287acc2d6642e504fe9405418061d230ffe823cc14721e3705058262c18561d2b0b5587d2c11960a8506188332439e616f30450858a4125644a9058a87a542aca16c505e295234867209850ac48776c2a8a15d50f0390a3618321cf8be46c766c2f3608f30b7987dccdc29548d8f5d8276c3e4e788d91c09cec2b11b) (ReplayFast.packedGroup 6 0x8f30b798786c12d66dd2b419c2a74113a1ff6b819c20043f1208b10f989884c9fa65bd3066453f4e10021f890428858a43d0208a1064456f4e195217510b6083222e7a708010fc4821442c521e8104f883222dba72f3115e05374e6a4257f10f065574e10061ffd0f765174e6f4208e6bce9c3004109209410aa0856c43b620bb10bd8857243b920bc90abb87ddc2b021f810b6487b2499a60bdcb569c24342efa0c62b969c7f7455ee62d385f187f8cab617cd3842a85754106a4a12a669c200410aa17dd0ff58206c18360a1b1fec823cc39e616f30f79828dc3a961e1b04ad8252c1196096b0e8587e6c18c6086328a982b0c3e7a1d2306019f08c3c6e1db705429c54c9f2609d704589414c2a860837061c87b0468817153a52982152a2a708550bee82d4c2fa617230491878dcbd860a850fbe85df4121a1db726299294e153a09d70f52856942a6e0837060a8550c9b254c53840093e4c13ae1f3128298550c106e6853861c8229419421d58a829c21549b265f13060a820dc2d4a1536a7c9c21543d4a15a50a9b820dc182a154333895ae4e10061e0ca5c9c2d4c12b63293054a85f4a87273ed3042a5f64e8d421688aec9c23cc13160cc8a6c9c21543fba16dd39b1828dcfc264493054e8275c194a1ea50ad282cdc2a6e08370f42822642e8a16870f438276c3bb61f270bb387dec3bf6084704b38f18419d217390b1a833643c4a0a7d0ff18594a8927085533898275c8c2608350f4285624106e08a533f882cdabe2717111f539d70ccfe208992d9159c4e10aa16dd0584832943d4a15a5059b854dc106e08990f4285d142d0e1e8704ed8776c2ece1f7b0efd8211c12ce3c61067485ce42aa61e250b1a5f84ee7c65c130e8e8215413ae7a130f429184e94264c9cbd09c20dcbefa6b3d0bdb5284e10aa0a35056a9fd8ac4271f890f289f04ee3a20cc8ae09c7e2410aa7ee30edb82f743fd60c1b050d9ede411e616f30f79820dc1316168b0e8587a143e6208b13df187a242d12162916c45ef8e13ae48830fda91ff297c709a90f985cf8e3c3a7ee30edb8327413ae0bdd36f1c20043fd60c1b050d823cc2de61ef30fb985a2c3a161e8912d8822c483c716c10f405fb8e824653233ce15bb8ef6f20bdca771c5bf4624d76e384ed85a1aadc770a3041b85a94114a1537059b9e38c7d4e64e3044888e043e4e08a704ed8776c2d0e0b8730715938e2a7668e30e9d5e38e3d7609bb3471c276c3bb61d870f439838e3a4a0c5304625fd8eed460a3739b1875847d4e1ebb04ed87c9cd2c673b13c469728a96c71fb531dc5cd8e10021f8910789318c47a2095b0ead85d6c11e616f30af98782c15e6178b1ab85a58e100217dd2431820dcff4673b11f53875842e2220f10edb9318c18c608631ac088f443d86095b0f9e823cc10061e0b0435859acc446160ca631c20043f121d9b042d823cc2be61f7304c5897c290c722f10eb09418e10223ea72a46876daff472c5f0f938229c13b61ddb0f5d85a1c170e3ea70eb0824e43a7209250ba282cdc2a6e09e532d18218c6e621e232730878dacb471f890ecd87e6c10b608f30f79857cc131617ab058585d5411621f150b2883322ed471db93a41876dc9a464b230bdb9728caa060837162f87c9c13b61ebb38915728ee14608370b52854dc102608c50f438776c3a7609bb04488fa9ae1472c5f0f938229c13b61ddb0f5d85a1c170e3ea7049c874e4124a17452d91c2cdc3e4a1536a591d4c8c123a79c2a991c20043b366d430479827843ec23710a691d250cb2460837359e82044befa17b6ac91d970c189a73b13891cfa9c3ac26123848e9048e2fba7423041e9f08c10020b9b0bcd8216c39e616f30af9831ac12d60b0b04869888e116209c10bda5f08e2fba08630401915e43c197423840095f0c3b36179b042d823cc2de615f30fb9825ac1616090d0f0687cc4116209c1055087a02af870c6304318b84c2fba0b530f0d8256c3e7a177d0561824342fa6096b043994ba29b8709e118015d70e7d4e3e81055c5970e8d8617b6a2e1cd8c43f3579c385a98318c10c6355304e197b0c124641c38be99fb0ebc5232d2af61c5f7416a61f3d286c8786c10e62f92a361c5f743fba73b11f5387584da860c6304318d54c198609c30f11898c43c6e4b430f1c82a64de8609db058387c9c2a0a0a7d0f68827f43e625c9d0f9e5bd0e2dba0a4706138549c3cce0b750ea9875b43bc6165ca5a1ddff43bb66b830f938276c1676160733fe5b50e10021f890ecd8216c11e615f30fb98262c161644bca4a1dc3f4106e4c4339d88fa9cad065d8304ed8201c3b0e1f2735c18776c2e761e070f4385b442e8a0b790a9b856e43e4a0b3705ac8249298871fdd39d88fa9cad065d8304ed8761c3e4e6b830eed87a1c134e17450a9b87c94166e09250e9282c0c14fa08230f3a85f8c3df96b838fee877ec12ce173931c1c754c2aa60b0318f95760e3fba17530afd85a1c3cce17390ba28754c2aa60b030a9b8778c2fc60a7d0f928329c166e17db0f898239c196556838fee822643c720a990a9b87c94166e09250ec382e1c13b61ddb0f338229cbbe21552ba41d040c2f6e1fb531819220c106e70fd359e5220e3fba17111f5387aec13761dbb04ed8776c3fb61f27051385fec168e176d055c832e42d1a16fd0b81829f2c60765032a81820dc724217110f93882847d4d55038eec9acf2ca0723810aa187c9c106e09db0b528309c2a6e08130bb65040e189a64fd250188e042a861f27041b8276c2d4a16870a9b8204c11894a03be018fa9c3ac217112fbe820daf8071ebb04dd8276c3bb61f270b9d8781c724216d1041b972f4befa08f313dc8766c18c60863066185b0c851a5734bbfec5cec3c0e67fd8b68873e28ffb1fdd0ba98768c2dba17111f5387aec137615bb0edd8276c3bb617db0fed87cec100e1f4704e38249c2e4e1f270b9d8781c3f4e1dc70bfd82d1c3f1a16d1055c832e415320a7d155382c0c2e0615030498856e42c3a1e8d047c821b414461ead0fe982b72a9fb)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b047985bcc3de61f7304c58786c2d161d0b06648cb442f5a546b0458832a413a21e810b60977acb59a6deb0e7b577ae697e207eb6f5c747419114debb7759a7acabd717ad1984597ae100216890f448228483c569eb9a5f881fc48521cf6a8f5c79f43f4561ebaa3585a244472150aaf75c7574404d6eeb8fc48cb443c36151b047985bcc3c161d8b066485eb43f12546b04d48d74a85d70c010424821542ed279ab05c18560c2f06093f0fcb8267c3abe1e3f0527828fc2b3e0c4f0adb8cb443c36091b0a8d82c6c11e61cf30b79857cc10161e0b06458792c2e9615ab0ff58316c3eb6164b0f558762c3ab609f33c3587fdc2aca7c6b0b52822943bde151f3c7999fc42f5a20f1279e822c494ba1f711f5f8562417420c0905a0830a42e820a290ba85f1ae2f5a20f1279e826bcaa06083eaa35c5eb43e61646b8fec8d1e41889786b8ad287e24c0d65f8b26d5832a47361606b8fc483124db56080105a99f6ac2eaa0a730be98aec410e20c71385087a0413663d1f0ae187c643fb17dab8fc4878a457616dab8e8e827729b571f892fc58757459a60aa91cd85e6aeda9617ad305587e5c3abe0c4f0adb87474bd557eab9d70873e2bd575aab3755c2f743fd60a1b047987bcc3ee61d0b225556aae5c621f31045882f743fd656d1040087e243fd60c1b047985bcc1316168b3455512ae3e6208b1235093f4ad1573b812455c32a413a241e30644582ae10021f890ec18260c2e3a7b2b0f8082204152208d73f255ecae10021f8923659072c9a560c81054082ac42d620c89385994e829a5769cb32955d4ae164617230618594ae10021f890bee82d4caf960c490b2482f743fd6081b060d8286c11e61cf30b7987bcc3ee60a0b0fe58256c18d60a5b046d85a2c12d61d0b0f98822c4e7a608510f28858a4125209e90af482c042f6a1e890506829543d4a1f750f71830c43ff2172305d18925aaf9747cb0ac79752a8f9708010fc482f743fd6081b060d8286c11e61cf30b7987bcc13161f0b0b458742c19921f31045887574fd9569cb840085f74126a153522bc8283283971d4f21255fb2e19527f59064487a942d821e70ab65c2734974166cba5f1877728d9717dd05a9874f4167a1e6304b1875dc919562cb840d8286c78721cf30f7985a6c3a161f9b05e187cc43f4620e305e88228a919750cb05ee5c32e14da156ca865c7e243fd60c1b050d823cc2de61ef30fb98262c3bd6168b0e8587cc411624fd31fc085bc4135215eca1a5c215412ca203eaea5cf84ca7416d4bbca5858bc3a5e1d0f061782eb4a095794b842a9052c3d9e095f053f8243c3cca4a4aa0a5c5eb4bc957e4bbe4e94e82bc97564b047b82fdca0961ff6ab25c21543cca4c4b05748763c119e4a4b9a5f8a59ae4971f890b14824a41289424b856f828fc7682215129d05312ec896084f28258293ac89729673425878fc2b3e34beb425d412c2d3e15df1a5f5412ea7421e1b047987fac43a15f8b8ac185a0c2f06093f0fcb8313c2b6e609cbdc5c7f742ea6087d063e8298c3ac60b630fb18335c16ee1f770b678797c17be1fbf27059c22c2f5a0c850bb49c62e3f12548b0a9f85e0ca7420b2f0f0d8546c16360953047985bcc2be61e670f058322c3b1609f304ed87b6c52ce150f0b8e9a6ccb1163e02aa45df42c2a1e4f0b24459dc2ab11708b127e99ac129117363919845c22e2ed217ad31858543c190a5b0b2b8593c2e2b4a770bb38582cbaae17470b3385d542c40fd470b859787474ddc55b0b8a9f85c74b8654b0b842a8305411321f44b185c3214ba167d0baa85890a2ba17153f328582cbc52ce550b93f387b6aca170855370585a94183e095304b38776c3d0e73630437830543ee208c4b705d7df4c2454e0b8b92821542aca08650a878227c16d217ad2505c74742be27d92a905c32b4c4171e5d0aee5082e3fc61d99041187bf2d8173ebf35d95302e2ea608b30bab87d5ca015440b8fd68f2ec181d580b8ba987ccc116617572805c25dca73a1f3ea005c2154a3e61fdcaff9c3004109208550ac882e443c2e1f170a8b87a1411320c1514e35cfce2ed26a72a9f9c21543fba0a35041a8fafc2f76087b04ed85f6c2bf61e67065382ae41972155327718754aa3e77af3051a8fafc2f76087b053d8276c2fb60c3b0f338329c8b657af3a8398f184fb6667b30fee87aec3cce6bb30ea9821ec14f61fe305f185f6c18760ca72ad85e3ce17b636113ed95a3ce16be1fdf051785c44180208490fee85cd43e6a179704db87a7c16be09df0eef831042b7a0a2f0af79eccc2d1a094705a385d1c13b61fdb061d85eec15f617670edd8759c3ff63ebf1e3082e242f121d530ab882d1418520c0917a85d9ce2c7e17110497599ce106e17110edb5e9ce165e17110a9f5a9ce3fba175305a185d0c3e8608c30459822f43d7a1e330f9f9e1cc2a5d647384ed85d9c78c178738f1f8cad43f5a1ebf14718ab0aa0e71767047382b9c13b617db061d87aec17b60a7b35d959ece13b617bb0f939e6ccd7670c01042482e242f120b710ab88cee2fb671fdd0f6d820ec13b60c3b0f3385a9c8b6762d30ea95e6ce17760c3b39695a6ce3c36151b047985bcc3fd61d8b1ea95face2fba15fd1de15bace2f3e4b6305cf5dace2ee21d711ad259acee5660cc8a359c772c39e6081b05ee5aace2b8609b2a559c209c14d972b385f28594414f162b38fc49f64c2de20cc905f282f7410360c1b0e7985bcc3b96168b053c858a43d1170b390298786aa1670be50b28822c475a20a78af99c276c3fb61edb0bfd88e62ae671ffd0401877b28e6715c314be5ecce2d3a17f6ad99c5a7439ed6b338b4e82f9a9667169d0f6b5ccce86661f88a999c548c15ea0c2ca199c32a415525d110f985b4ce100227b91a20830e4ca671ec10458514ce100228f713dc9a14cf6f14933842a85d4c2bf60bfb04ed85f6c2ece0c471e309b7c2ec6717dd05a98318c10c60ac30b5982f743e7a0c1b0ffe85bccf865423384e19bc92f8671e5b05c9570ce17ba21530ff58306c10c6) (ReplayFast.packedGroup 6 0x61278f0e9789c3a3a234eaf13df09cb84e4e27a1139a022ec4f098b047985d2c2c727cd9051c5689e2b4a16a504879002c103d5227848796124844f4a5d1f5f5f09eaa925c278e8e8243ad84f08550e979831c121e1e653be38a59c3db60bdb041d8276c2fb60c3b0f338239c2d4e2c5f054e99472ef8f5bc70f0e9ef1c2a865950bde3d4fcc88d95bc7bb639471ad78f1ebb14d087f743d761dbb05dd8abdc13b61fdb061d85d9c2ff60b671e3082ae419724ee30aa95271e180234e10fee5471e838e0a9d22365071e153a53f2bf63c30a41712178904048b782ed8f1543162f824fc3e4e0ca70b538276c2fb60c3b0f5d821ec10763ebf3a6382a74d7654cc78b288e112e98f081f28639c31c153a5849246387c943e3d48c7b2ac83002e18f4dc304005431e5c261f72b063c7474e28e1f892fa3db91cde8f0cc927a3cb84c131577478fc49f51c1992098b0ec5823cc2de61e0b064582bccc68f08b132f5951aafa8f1f893ca387774feb20a1b065487bcc3a16546abca3c7e242d5209a930f55251e3e4216f4b8a3c75742de27a88b0a3c7e242b520aa93fac5791e54c20800b723c28a4810d4e47b1c1832e2ec8f15a30f565591e10aa1fdd0ba98768c2f761fbb043d829ec13b61ddb0bed830ec3b4e1e6705c382a1c15ce3c610f298204c29fa1de30ec28750c19661e030eca85492ff0f15a5041c57e1e2a860836b7c3c550c3c2d4f878fda832faef0f085504b28743acf0f085504b2824baf70f0a99064c8e382d70f155d0be952e1e3f5a741ab9c3d761c2ea553878fee85d4c3ac60b6304a95761e128e0b4704ed87f6c2ece1d671e308554c3aa6171318295261e10261f44b8c3c23cc3dd551878bc682532c30f0b530ff58306c143608f30b7987bcc3c361e5b0fcd8bd043f266a878bd98218a950f76330be95ca1e19720cd9046c8f78a850f1e672f998759ab90f2ea1040d5b21e12c20b40a643c2d4c2fa6095b0ead823cc2de61d9b0a8d8cb44a02a0c632cec94362810f0b5334dd85c9412aa0ba50ad2832943d4a45fb0b6987d4ce20e171d0ff090c1c1306652aa183c20042fba46b305ee970cc14361ee90af4858f43de672b32ad28742cb8c17107a0839981aa20f163f0aa1824ba820f6e070aa18313c9c0d6e078e879381e3a3a155d31bd87772cc0f0801042a85f743a3a46b310a9855743bba1feb040d8306c1436637b0479873cc2de61ef30f74857a41602163d0a9e8743c151e0a0b04258226c3a1672b30fc185c3c10c60c63060a87a141132752b06619ceeca8d553fb8f2898fee116215290485873cc10956dfb8be1880ca9bf71fdd0bde87ef43eae6b7aa2fdd67ec15d2525aacfddbdec2e3a1fe1317d9496aa3f708490bdd875ec3cd20c28af7dc212410aa17bb0ec3830a42b2a0b24a37dc57ec2ff609db0fed85d9c3ace3c610b2958bee100217dd05a982b3c1202163d22bc82f74ca561feb040d8243411e61cf304ad831ac2fa642330bda5fdee3e8a3e6704a95bdee2fba557b0a9e9496aaef7388d1fcf8214411617b7b8ae19318c3f456b7b8abb9cfca96f717dd0fd1857f418c5637b8ff58286c11e61ef30fb98742c7b7244aaaabdc200410aa17dd05a987474db7646b310a982f743fd6081b060d8286c11e61cf30b7987bcc3c36095b04258236c11361d0b0be98ad4c3e7a1f830f74857a4182e0bd70fc78743c3d1e0a8f06278318c8e661543066185c3c3d0a0899060a9ceec11621f910e7c8581c3c0e09db0eed87b6c3bf6207f11cc5ceee3ac21709055c854a43bf61f9118e95b6ee2fba0b53059e8798c12c60bdd0ff59296ca19569bb840085f74acb60ae90f74827a42bd21de9060b82f5c3b1e1f8f05a78233c159e16cf0580858f42a7a4cbb0bf087f64119616f3060d8cc22997770bb0e875d2ee157215fb0efd8276c3bb60c870f4382e14961570bb8fc4821543a3a46b310a99cacc2e1e1e85299d95cee17ba0c1b050d85bcc3de66b3b8b458742cdd2a1e88a99dc7e2416a61d610ff08313c17ba1feb040d8306c1436161b0479873cc2de61ef30af98282c2d561eeb04cd8256c15b6084b049585a6c14b608db044d8796c3a161fab27ed87d4c2aba443b062a824a42e62752b0431859cc3c261f82a21dc2d4c2eaa0c730fd98218c3f461f8305e185e4c3ca2152906388278a9fb70c0104248215416a617d3055987f942eaa0b152e6d8318c10c64233066185acc3c46164f052282a3c18ca0899060a8550c74160ab90614857ec3bf60bfb04ed8776c2fb61edb040385d9c3c0e0c471e30873e42ef216350468856e42f520b413e6dc5d6454e55cdb844187e0ca1b61fa304d99b56c1326095d0f91831b4f51215f10f4a5436e10aa0b53066185acc148a179305478244c18ca0899060a87a5415720af90afd877ec13b61ddb04038781c2b721778b6adc2154174608a304d982be417f21715067185cc43d1e0a8f0fc887e9411320c15055c8a71c2bf66e610adc5596eb4b63308b32dc5f84d8b5465b8b2882f9412f15a5b8ff59e16c94b708f30fb98f6e2a4b76c5b1edc87dccf8b708f30ff58cc22d8b71d1d37555316e100208b12a358214411421e80bc2dc20043f121feb060d8286c11e616f30f7987dcc2d161d0b0458951ac10a216290f408228411115b9b840087e243bb215830b418cb443c36091b0a8d82c6c11e61cf30b79857cc3c160c8b0ba5856ac3fd61d9b062d87d6c3d56159b0ec58756c13e617ad2a35822c42d221ed10fc89106c9e7a3cbb107883124145208510b14824a43d0215dd0a9082284194215d10f2e9c26c11da4d1ab84dc5a942b4a0c01042a82d4c757e34bf0f7182bdc2dee1ef705a085574150a0813060a83084104217d30562826cc130e0cc33f555346e16a617530baa822243fb20b150539830642fa61e95045182acc2d8a1fa306618eafc15ee16f704078303c88161fb5360d8223413ea45b90f5185cb419660acd11dc85d9ad837154712d58fb6ae8371fb504465506e3dae15a52eac5106e10021f8926f587fac1836))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3171048e833b412ba0aed0b7698fdc10c60c630f118300c3a460cc304e185acc14721f4b0465873cc2de6084b0495912a4162a1e950b6282f14130a5e950aa2854a4183209190fc887a042a4215a10f689f83c8c1e15410ee482f243eee17b72a81828dafc1f0c010424821542c820b91058b956e42a2d460f86009083c3a82178f0fa78273c3c9e6acd0f875083e180208550fee90ee4ffee72770b9a822d43ebe0b5f066f825bc3d5e1fad05429a0e447720accbffbc212410aa17530ece858fc2d7e173f0fb782ebc3f6a1fad05429a0e447721eccb1fbc2e6c2f361f9b0e7985bcc3de6084b046585eac2c720a3905a9933dc2fa549f785a9975dc2de60af304658546c2c720a392a7b8318c3b360b9b0fcd823cc39e61ef304c585aac12b6084b0bd585774e9ee1f53267bc7f94aec974f7b5c382d4aa9ef08010bee87df43e7a501506018796411e608630f40855ac12b6317105cd87b04178215c10e798212c11d6169b05a9857742a521fe50be982f0c16ba5186aebbc312c13560bab0bcd8756c10c60c630f1197cdc1986767704798747413ae17f70a7b877dc2c1e17e7393b5d9de16a6174b280a858e4d4ee087321745a9de16a642e50be95c9de100217dd05a987dcc17e60c2b0e958786c6bea15dd0f2e821cc2fa642e50476824743a3a0ced057685bb43d6609c30b59912a413fa0c030e9182c543d2a0a390b6282f143e9609850e7997a54125615290aa287e443d820c190f40854842b421ed122dc5a6de100217dd057487ba413d20c1705eb8763c3f1e1d4f05a78233c2d9e0c390ba58232c11e616f304ad8306c2f360863365b972de3a3a08f6b65bc21542aca64b7048e8313ac96f48b70b5282294151e70d70f47522de16a660b734b485f4ac16f0b530fa99076489515f3785a98570c17ca3b390be955cde3f1248d12a3551cde100217dd2a9b87ba413d25297061c54cde19a2694cb19bc5eec10f609db0bed87aec17b624290ec4554de8a6e17253862514def06e6e37054e9f95ad26f0b5305698274c2bee15a526ab504de10aa1f55041282312dc6f763704ef9c8daec6f0c01231b87504e46d4637b51b920dc3d3e7236b51bc7f7410fa7237a11b87a743f3e5256a11bdb0dc3cbe1fbf292b5b0dea86e0b8f0ba79495aa86f60370eb28217ca4ad7837845b859dcf3a670c4a41bd80dc153e1edf292b580defcae45d70eab876fc76821feb060d8286c6c7208f30b7987bcc2d4a08a50f0d8232c12d61f9b05f78747c10c670d7051f82434d3ae1e0ca2ebd7b5ca4ad79d78f2985b54164969d7840085f745782080304d087cf411fa0c38af6bc20043f120b5305b287d943d2e0c5f05698274c9aae16a5045285bbc143e70d704cf9235c3b36179b047985bcc3ee61e1b04b58fcc46a421e80a46bd6d5c10c570d7a3ab890a4801623810f938329c13b617db0f5d821ecceaf3ebf246351d5e1076233f3c7956d5e3ee26a9704cf9755c11e6166b36e98fcc44c415d578f0d915e4dba54d578bee8805c2b560bab0bd5823cc2de61ef30f0d94ca411961f9b3ff287cf2fcaf6a57292b857dc2b4a20170ad582eac11e616f30fb99629ad4af0a0f1da0856946c715257a12b85694e18942578bee8854c10c60c6305ee87fac18363639047985bcc114a1eeb0ef58786c12b608cb2b4b9f65c18da1f3d0eae9574aef2f1f270bb388e0452c1479784dd8776c144d5b97842a828d47d7e2c530f2954e5e3f6a165cb1cbc324c3c121d24becbc20042fba1feb040d8a1c411e61cf3044587bac3bd61e1b04ad8252c18da56970f9e8d1043ffa0803050087fc43bd956978bee82d4c107a0ac3244b85f4ad52f3abf3e4b52a5e3c36095b1afa54a5e677e08cab14bceafc3ee27c97a00588e043e4e0ca704ed85f6c3d76087b1f5f85e22b12f1e092b2495382912f0b5310a99aa1cfa2d60978600821243fba0be9040c8285c2f1e098f0b478204c3ee20cc50b4387a1ce62f09db0eed85eec13765066be8bc20042fba21530aae8218c18c61ddd0b9187df43fd60c1b047985bcc3a961eeb0465831b418727a890b5087562ec2f17dd060d8286c2de61ef304b587e6cd5a54a178bee97b0c3e7a086310f08786af82f17dd05a9874f4167a0a630b318798c12c615630ae98774c15ae1d770bbb87b3c12be17df043f829fc187a1e3d046985b4cd84e5a673ab39179c3c3a7de72ef382a74ea4e090ebef3db79cbbcf15a532f35b79eabce0a9d39738243aabcf7ea732f3c2a74121d45e7a9b39279c2e4a6ae711a75279e3f1276e70ad28243cf5ce0cc904c5823cc3fd65ae6bb73dab9c121e77671fc09eb9eb6ce5ae7aeb382f72d5cf1d1d3a939cb9e10021f8906648262c3b167627047985bcca0920c8b0ba5822ac2b561d9b05798d6042c720a390baa8e8fc102a1e81042285a841111776784c58762c11e616f305799b59ab6cf0a1b39789331cab497367ac4885772a6cf4fa72e13821542aca5d67aaa49a59adacf1e0b0ba593852eacf1d61233387874b84e08550ab29a59eb2a2084938b3c8e043e4e0ca704ed85f6c3d76087b1f5f82e242f12794d281c5199ea18e27b8bd33c7be42e615a67b0939fe9c2e4a15a504879719c3ac20a9d2d135719e9f4e1f8905ee87fac143672f1047987bccab4a098b0e858e4e4199150679f5f830a418121588bfd3d069c121e71a72dd353e9e3aba1ddd050d8f0e43de650712ad256e9e469e0a9d2ed3823cc3fd61ddd291396244dd915da78fb988efc2de608cb04b5858e4147249a7049f96b34a44d49a7bd6282002e34f1d61054e9869e844e446ca0d3dc51cee4d7ea7840087e24c28e5f27047987dcc133658a70b7982aac17560c1b0bcd85d543bba08630bae85aa4114616890f4587bcc199616392c58828e2b14f08010b458232c3d1216890b1c828e42b824a60af93c7e2419161feb1bcc5dc9e2fc275271fc08262cec4e08f3064585d2c115615ab0ecd941243d1216390baa8d604d4c17527840088efc2de60af30b458232c3d121689051c821c494c1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b10ba8828043d820c310efc830e2c2ff1d5d3f3f505fe123a159ebf3fcc67c100217dd2a35822c413a20bd10aee87fac18360a1b047985bcc3de61f730ea58232c3f361e81043187b0488fd547fb14b976bc15dd447f9978914caf0ff17d12a358782c7d42388cb83fc248c10c5507f85918218ac0ff738725c3501fe3cae17d12a3557efe11e208c4b7dfc300456020848bbdfc747413ad57bf8e8e877dacf7f0b533a9f8c5c42c7208f30f0c8766ca02a086306318d6042b8650d906399e4a2eb7f550329be556fe1432753f0b1c516fe3a3a14f6bcdfc21542baa3ebf0ba29db8c2f7551bf8fc4831241452698f0b928295412aa15a50b5282294b97d46bf842a82b542baa56e326c952afe3fba17530f9385d9c14fa0c130659572fee6c6493eb65fc21543fba1da32b9787dc4d52e0c93044995ebc8e7e09db0f5d85a1c3b4e1e673ee7856243baa16250ea99f6bc1989473f842487f742f761f270614829f41812158904dd99fc43bb61cfd0513974e2ea7f174b0465823cc2de61e1b04ad85e6c47a1493fb4979d8fcd5be603f04fb8587c113e171f064b9273aec7f0c01042482154128215410ad882ec43b9215770fbb856043f021537051b83054102608c50b4387a1c13b61ddb0e9d826ec12ce3ea73bcb82242c07f08490ba985b74d5be51df04728339415ca1e9f0aaf828cc3bee1eef0fb88204c118a168704c38561c13b617db061d8761c178e0b270f1398e5c14da176d05b69bf3c2cb951df8600821243fba4adf0b9a85e5c2bde17f7040987dc49d9e0c27398b8289ad5bf60970a7b52b7e10aa611f0a878783c2fce0af70f7b8204c182a7d9f064987c4c1126091d0ffb91d5cf6de09db0b4387e1c184e15270f538799c2dce7f9f38af87ec4d6be17db04739e57ad6bf1fdd0ba985b743f8e0ca70536829f447021d99053a8d71c84161efd0ad985972f2bf1753065990e7ca7f6080eb8afc3004109208550fee82314158a41370b12828943b321599053e82d04114e0ca705538776c2fb61fdb0f1d821ec11ce082706148f18414da1d530b1a85db4150a1f0d0e8685bdc2ac275f105188303aff3f08550ba9828d43aa62381065385f6c11ce0cb321cf8203cda860863063199e3cec9d439f86119453afb3f0c010424821543fba704f37c79727c146a08350f298799c12ce09db0eed87b6c2f761f270f43830a41752651f2f7d82b143f6214f129fd82d04101e16d90f6c856e414fa08230bbc5727eb31e0c010424821548eae7e4f0f338259c2ace1d6704ed8776c2fb61fdb0bdd87c9c2ece1e87062382d1c185223811e30856542c6a0a850b7b9d7c4181e651f056287ec429e253fb05a08203c2bea4b86b28fc30043fba1d990acc829f4168209090f6c97beac23f08550fee85d4c983e1d6305b187d8c2dae0cbd04de8307c10de5b97060a87dc4118a7f2f0f438276c3bb609bb31975307e883e641f0409976bac83f08130f8b5107e18020849042a87f74eade159105c887d5c3e2e15170fb883054c5de366737c79cbbc3cce096704ed8776c178e1f270ad387a1c144e0ac504628766414fa52ef04219bbbca9c217890ac4829b4184a176d0fda82c3414ae1f0336a18b442dddf0855041a823e419860c6336a18295c3f6a176d0476829b2e5df7e4f2977c247410ad62ef842a87f7419261f1304498247410ae7b6f04ed87aec2d0e0c270f339f73c158a08c5051a876642c4a1d53053e87624154e1f0d0fed92acc2ed97b6f8fee85d4c3e4e17673bcb829f447020cb304b3876643f860a751de95d5bedb5e08550ba98324c11265daf0fb89d1bc106617af060a824743c7e7a6f1f5f85eecc66e09db0b1285a1c11897a6f8b6e9df3cfb9e09bb04ed8776c178e0a270e93829b416da53970bb65d1be109208550fee9c35caf5e7ecf060a9f73c13b617bb0f93830a414fa0c090ecc8562452ee0ac4abd7c21543fba1da30aea8fafc2f764a5d04ed85a1c3b4e0ac53ed7c2bf43a855daf8ff79d73adb5f085530d787cbc3fde36672dcb98cbcb39e09db2d678799c186a1e52b0d7c3004109208550fee95cbc117a1ebd0bd796e5c3ee20c153f978276c3db617bb3197830a41376159506048776cbdf61e87042c82b1418321599061c82d0411960c610b79947ec1836620abf97c768c3d761da70f339df3cccf1572f842a9c35cb72e366731978276c3cce1e53061a9833ac65f0c010424821543db617bb0ec39231c18521595060482c94d4f243ceb497c3004109208550fee85d4c3b3a179d05ab879dc3e9e09df05df831fc2c1e17ef058f82ebc10260c150fb882db4184e0a270f138276c3bb60c3b0f6d8761c3e4e09670ac382b143b321599053e82d04112616090f6c9e75adf9f091d0fda8567aef9f08490ac485e2418123301121456f3e3fba17530f9385d9c14fa0a93065950f3e2f420b40bee7c7aec2d0e15890b1282312eb9f7acf2ce78fafc10f64779252e5673ea13a4be12f675273e123e0aef0fb89aa5c123a151ebf67c2474135d5ecfad668a31ca0714ecf860087f74196a15ef0fb885db2f59f091d0ef756b3e109208551b3396e5cc19e1e670ab38276c2fb617bb06438761c2ece0c4706148f1842b2a0c090b1a87494182a1d84b067c212410aa09530f299591c2daa1dd51e30830a4872608e7060485f6c2b121d25054387dc43b09434f8fee87a9c3cce16e73f2787c4c1126514f047385f6c194e0a7d11c0876643df9514f8ba98f18440660cb2bf27c794c12a63c6122e988e02ec9f08010bee82d4c138616c30be98919ca1b2095b0ead82d6c180608f30b7987bcc3c96174b0fb58546c2ed60c391a2085e348aa25a50b827c201c140e09db0fed8799c19ce3c66b7c7c581c3c0e09db0eed90d62cf1f17dd05a9821cc124617230aee87fac18360a1b047985bcc3de61f730ea58786c11961d0b0f9e87df48a65598f848e87fdad31f3639217c927dc161215dd0aae82004180208490bee82d4c990e1fe52cf2827f4a02a08f30fb982fcc13160c2b0e9585aac12b6) (ReplayFast.packedGroup 6 0xc950b7c9196c6801cea1ed508262c11e61feb2af575a863f120b534d50877742aba17d319be826a50541daa185eea6a863fd60c1b050d823cc2de61ef30fb985a2c3a16e2a19edca13034543cb4128638f6e305436e4706647f286100217dd0b4087ba42bd21de9060b85b3c12020b010b1e854f59c42d0a1064287e2591420ba50fc1bc2843fc20c492be572287af8288a18f4987e0be14393410fc46c286152a1ff8e850f97057642e7216be0855543fc208b177908243412a217b4f790c32143fc208b10631956942c9a090ceb90c5c142e460862f390f5f042aaa42330ff085ed41219bb2185a98313d8f821e237f1085f4c1566c9c10b879de1dfa421ea5065282a3dbe021e8efe90f74851042164eee90c300410aa0b535060832143ac20c63066185acc3d660a4505478305411320ab90afd877ec13b61ddb0f6d8201c3c0e1cf90bbc87e4411a215b90b9882d043da27cdaff10c7e2416a617b3059185bd549829340e710c2d4c1106e5c16c1085f4d0f82cec10ffabe8843fc2bec0fd10c300410aa1e230b918223cef0e2c5f0f938229c13b61ddb0a9d857ec2c0e17076be0855543d4a0ca506318d604151e1e8f066185c3c182a089904ca82d6439f20b390a8287f043b421f10ec10c2d4c3ea6c9c10b87bc08510430c8521197c0878f82cec1042aa5f0418c60cc36be087a94151e2c5f060a822643e4e09db0b03873e43f221fe1045875f063fc2a0c0cbe0c5c1411461f75246271f06190a0862c3e0c2d4c2fa689c167608b17c114e0ca70eed85f6c2e0e0c0751e08218c2caa1672d1e0c21543c4617230447832143fc255a53159951ac3b720ca50f68826e43d1e099504827970610aa0b53058285a143d0a086306318223c2e1e15c31449727063e0a4732c4e0c2d4c3ea617b3043185e8c3e0a0bc2d0e0c20042fba09350a9a830337d83e0c10aaa85694174afac105ee73b062a860c4ec760dfdec12a61e6704ed87b6c3b0e1f2724e3854930d8369cb0eaf7eb062fba1feb060d8286c11e616f30f7987dcc13161deb0f0d825ac11361d0b0fcd8218c3f461e7d5660824f546821f82d660c5f756982153d329587e0b698317dd0f9e877f417faa8c0d260c5bc43aba0becc260c20043f1244ab2a35822c491560cc8d460c7e248956546b0664832a413520becc860c5574fd65e0c1c060a83063f120c8577206030610021f890bee85cf42a02170106429f51c17ba1feb060d8286c11e616f30f799acec68018741840085f743dd209e90e87822143fb1ab418ee187e8b96830c85572062d063bb208851968b2003a683088552a064d0619920c85372368d06100217dd049a854d41419bd4184ca858d3ba8308010fa082b042a99ad41843d8e82c2fb60ca71c906d506bdd60cc8eaa0dcb15ca819541844e8d2fbca830bad52a0c5e0d5001c541865c9271c1571f94184ed87c9c58bdd9418fa085d43328308010fc485f7411020a910b4887cf4b93a1730c8a0c5f7415be3b4110a887cf3028315850f227f9067c261f3cdf20c7e243c161feb33657b906fa8e5f46d720dbaacee8dce418b8e9752b1c8317ad5b207d90651f258a6db20c5da4402ec8013d3c856ab4c8339211ad0881fb0c8370c76b007e90618021fdd6980ab204133e0bad4fc08216411b20cd905ac829bc2e0a88416420857dc16d29f010afd877ec2ff609db0eed87f6c3db61f270f438759c16820a7d0b3e82665d20208f30ad58805c3d4ac0410b77721067d7e9040c420c30043fba17671bf18239b20833c61054e8e8456201c0419e3087f8c2ca60a250a78833133f0308550fee85d4c197215fb0efd82fec2ff609db0eed85f6c3fb61edb06438761c3e4e17670f4387b9c188e1dbb0eb3aa6042ed20c8576c08f185a1021f130449832cc14fa4abf64407b6062ddef5810afb82a74918df5818b8e87f843d4a20170ad582eac2f5608f30b7987bcc3ee6168b0e8598d1b5303085504b4828d415aa15d51f5f857dc190a171d0ff0a3a042dde1d850f5282494402e1cf1191c82eab1d031fdd0ba987a4d95020899794087c4c11260cb3053e92afc3f8627110562859b43b65ca818657aca05e5030813237d6ca063fba17530f898224c19660a7d255f859f4dbf61d9f04a8994ac6dc1ac81d980857dc16d217ad4f80857ec2ff609db0fed85d9c3ace3c61044e89c443aa624c70ef196f3b910316150f4c87d14104a1634e840c21542ea646fb05f1832cc3b2a16350ea285493be03089d730067c0615722567065cb440418320a6f042c8236419b216ef0b828ee843d4a20170657856ac3b5608f30e79ba4043b961ec30b3c6cc067d7eed00e980c30043fba17bb043d8276c2fb615fb05ed8329ce50e0ab8f680c7f75e2021edb05ed820ec13b617db061d857ec3cce08e70b53832e419b20a7d0b4e89c43d20317dd0f0d885845e421f3cf880c5a75620367f12463744063fba0ab9065c88e643d320cd916d07f806100208550b4287a1414de0caf0458951ac18a215d10f40758069ba60800cb00c5a748015e601a3ab881fc473242870afd8931c13b61f13044992afcef2dca01fa00970ccd0660bdd0ff58206c18360a1b1fec823cc39e616f30f7987dcc13160c0b0b458742ce065f4019da087fac18360a1b047985bcc3de61e1b04b587e6c10c66dd3044e828fb50031dd96400c7e2416a647370f0e98ffc11921d650f4b822dc2b1e0b8f054f87e7c18be1e5f05698274cd26e4d570b9285a942dde6297048e8267ac7ff085534db9fbfc3d3a1d570b3b85d3c10be1edf0edf87efc76826a571b1c855942d4a0bef314b95192fdff51bf367f983faddff3ae104c353bfe13b60b07048255bfe3fba1da304dd876ec6cce67f10eed87f6c11260a2705d3974e439fa1d42b67fc7e24da860c6304e18e34c2bba1feb050d823cc3de6098b0e859f04ac1ff73630fc4985fc1992098b0ac58762c2f1608f30e7985bcc2be6080b0f0585d2c3b36160b0a8d85d6c10c635f532bf535fe2fba327905a9555fe15861f3cb2bfc2004a8d6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb651061462b4610aa17690bd6b200528a21d6113dc853dc5c4a15650f879d6fc2d4a08a50b479ab7c3ee279bf6e286d3462d0e158704ed830ec178e1e273865613462a1251fafc68c77742abaed60ec68c55542b4a0c2f0fe78743c3c5e162f05d6a5143a1a30bad0608b4d03c1a3085505b987c4c2aa580d1eea88754bfea308010bee854d4166a1d1d0bd6bb5439ea3353f05a963d471aa20b69044ebb544190a085579a885c942b4a1ea50652830bc13de1e1f730087a142d0ab060f9a8e8d4417ba0c1b0b798226d1141a3518fc485f84ae76fd51b7a387e237aa377976ea8c778d4cc19d518bf09f51bdaa35eeb1b1f8757542a18d5185fb85a74c34db551842a87fd42f060c2f04b285da572a2c95144a86e5463c3a171d05fb9471c86962966e4a8c7584d3958951edd09471c17edb1518ee182f7410361cf32a90685462de209ece0a8c2864188981518ae185f9412f1be518b8a8c8fbbca30c630f618318c10c615c305918548ca1b1b651860482493aca3c7e11fec82f73cca316a504529a4bb8ca30c0105c48fce43cc215db4d28c5fd43bb61e46d528c30043f6aa1610646857d47e720b4104dd85dc43bb60a270bb67f146173e3c1f0bcf7714610aa0a65050a953f42f11cc51863190ef461261d9ada28cd60413ca21b0ca28c747540c1e4518f7ab414348a31f730579827cc11e616f30af9aff8330a31f270ffdaa14618021fdd065c9ee1c1571b051d24887e23a0a30855303f92e1c3faa08d50f6a8251c2a8e0b4704ed8776c3fb61f270bb38279c3dce1d6753c8823755721a791cdc885d4b8f23080b0f05b7d83f7231f893c3f9764ce6cd9b9186598778c873dab918fee85c4c3ae60a5306518c7cba7231f730579827cc11e616f30af98766c3ab60b1b4ec8c318daac20862d6c8fe58417b9cd91b7c38215b1b23b591060bbda436b230801042a85f757d220bd50f42bda443dd209e90ec782d3c119e16cf0e87820e4ff0e47370408822942d4a08f7062787a3db0220a8edf48f5c456d22f690cf48d70cca18e5e46d748c88e42f35ce918ff59ce853541f691d030b1f836d2308010bee87ba413d21d8f05a78233c11ee7f8772488743b35231f890ff58206c18360a1b0479873cc2de61ef304c5829ac3bd6099b04ad82b6c3b96092b063585a6c12d6089b0e8587e6de1424be37e507924789220bdcd248c3124dc8dc4918fc487fac10360c1b050d823cc39e616f30f798262c14d61deb04cd8256c15b60c0b0ee5824ac18d6169b04b58226c3a161f9b7e50bc2841892b71184d4b7d83ae2308010bee82c258fc21ee904f4877a43b1e0b4f046785b3c2c7a153d4c08ad0450c221d610b888a59c189e1edb05ed8276c2fb616070603a844415f215b905ee87e243fd6081b050d9569411e61cf30f798262c18161d0b0fcdb684411620c630b1487e441986fc111a1482264151da11185a982f743fd60c1b050d9569411e616f30f7987d4c1336096b0e8587e6c3c1a546b043187f3411458611ab888fafc153aaa10ed08c7e2419920bd16fb06a847cac217890fd88854c18c6ac110547bf044ab4a514d0aae87773f8230b530f5985acc17ba5c8704a26b0461132400b35d98310c6d01b4118e8791cdc107216a5045282a3c3d1e08110627b60462d3a70d6cc08c21542e4a1e65041c8743b102350c738637c0462f1247970eb674046a18ed540c808c7f742ea617430fa18230c3d7a97e0dff0c766c3ab60b1b1afa7bf862bf617fb04ed87f6c3db617bb0edd99d5b2fc31f3f235c87afb4fc32e13050571f862fba0b5305ee8854c3fd6081b060d8286c2c36816106318218c11e61cf30b7987bcc2be61f7305058262c3a960c2b0e9585aac3c36099b04ad8302c3e16084b04a5824ac195608cb0f958796c3a161fab26bfb2d85c3c2763322d285f4c16fa17b305c97878610021f890bee82d4d69c245a50be9820f43efa0b7d043985ecc18e64533717083125e5c20929042885d543d02eb610bd2b6d84130a1fc5065085c843e61f2e1840085cc411621d21061878b863f120cc96fb09cccc13a20959667085d542f8a8141040a7338612aabb6155b08251369c308010fc485f7416a61f53056185acc3d6608a3060187ff4da669f610664b7d8413a21ea9065487a042eaabb610f9285614128a0cc1329977d8786c20800cfb0c20043f120c490a94821443d020b196db0a1d842eaa15451ed287a530ec30a5575b0aed86130a3416edb0c200416424c5af5b0dc92d56c31f250ac272d8610021f8971b087a042ce21629182a78d8610020a017eb070d862e62d9410f987f58610021e816eb0c23042d8208b0f6b0c5f7418c608631afa935fcae6608a2eab0c5f7484fa0b52f2b0c7aedf2826bc6e2b0f858418c585618fe88ebcbf2c317dd05a987fac143608f30f798786c12b61f9b0631909f410c591618eae876a3c2c34d7f043168586168e21457b30605863fd60a1b047987bcc3c36095b0fcd8d7d39cc3091d2e1963986110642eafb30ddacc2f11b661a06c8cb43acc30af30a8da7183ccc317e53559699862fc63edae330c30043fba098d0f46859d414ea09f50afa8f68394c321530431629861802094705a38276c3fb61edb0edd82e242f12166116f06f1863ee61e1b4e30ccb4530c1ec618bee82d4c3fd60a1b047987bcc3c36095b25c987e6c2fa617fd0b91947ac3e79d8618f0eb280330c328f964007a18611e635d2d430c32541991c8618beeac1843a7aa060d830fae8520c1d06190a98dcc320c3c0610b57a81869e8edaa0e030f3e84e6c630311edcb5a843ee615c304798c1839f431e6f5bd08570cde49b7a185eeb5e8616a61feb050d823cc3de6095b0fcdb5c842fa5dba18eaf87f850d81eba1840085f759d4215010b80828f4127a1e6f0b57a0e843fc269cac1d0c7e2416a60bdd0ff58206c18360a1b0b0d823cc39e616f30f79857cc1316095b0ee58226c3a161f9b0fd587e0c174a81a10be985c8c152a1fa30baa831e417ca173105e883323034317e50ae185d543f46) (ReplayFast.packedGroup 6 0xd2898b8d8766c3eb6a2898fd192dec79b982898b28854a43f16084b0479873cc1416090b7970632263f121feb050d8586c11e61ef30af98282c13161d0b0fd58c8fc3e2a1715066485945e5c1888985e88ac8be1134b635844c251cfbeaa160c844cb995c113a70956846822610020b530aee8e34c3bca2b531a1392dec2d66a5092988994cc1631b7098400b75842ce19709e184825754e1317dd188b8577439e61feb050dbd3c43ad608db047987bcc3fca0b8d0fcd8ad4c684e15fd197170c2616a631170e798556c2fa60b5d0aeeab4262fba1feb169f823cc17461e7d0ab582e3465c5a50984a2aad842a898509840d8306c2c361cf30b79857cc1816092b065587cac3f56e2e0e884c5a54fd659109cab8a04243c3aa0613419604278c121d9b0fcd823cc3de6098b050d8b995ec118e098e8e8854bec131f895c78b982560a2b540f304c203c96c60c0ee304e202412aadaf16e046e826128e174704ed830ec3db69850e504c7fac10360a1b7a78823cc39e61ef304c58266c18161d0b6d088228bb8131f890407b102571e24b630607bd3c4622e15dd0e7985d742b160cc8e204c215417ca15e5057b87bdc3d0a08990409b9804e9758809cd788bd043d061e1b0a8d823cc2de61e0b0ae5856ac3fd61d8b0ead8c44c101e36bf060792d8c128e15470ba38276c3bb60c3b0f6d85eec3e4e17670f3d87b9c3ff637ff0b7bb07c59be2a851055c832e415ee0c1924e38570d93821ef70fd185be4134a1754e6f8c7e2410920855041a827543d0a0af70ae187e8dc3e20cc9045482f44192a0c290b9885d5418ba1f9104d287ca411e21ef6f0f8c5944f4ce465ae0f8c215416a617530be9898c417660a950fd1832cc2eaa0cc3042e82694154a1ef704fbb44042c2a0a13061a876cbb5e31d1d515066bc728a2080f4578bc3c4181d8af184aeba18565e317dd05a9855ac15d6095b05c694ccc684e1e7d04be87e8c164617d304d988ecc622df4f18fc487fac143608f30f798262c3a160cc90be88f76b71e3094705a38276c3fb617670eb38f18501a1f0f1a5b18251c168e09db0fed8759d7aa1c0f18e8eb218301e3fb9139b3823cc3c36577b254b7bdc613161d8b0bc5823cc2de615f30ecd8546c2eb69d90d3b8c2004783e35810ee18254598a21d9b0560823cc3c362424c5b8c7e2416a61d6505b285d943d2e17370ac782e3c193e0c5f0b2f8797d5ae1ed71858ea95c35ae317690bd6be5c58ae2e5716ab8e99052ae39541103f795c7cce2099ed2b8c760d8ce1c571f338ae5c4133df97184b28215372e3154354b887474a38e15f6d4b8d471c2beeee7149e88287c194a15f10baa856ac175608f30b7987dcc2d163db90b447b9c617ba1feb050d823cc3de61f730e858f6e5fc01e671848ea99c6ba96c671d5d885c942aaa1d5575388b8c517a1ea71840087e250f620cb1055885ac413620b490ba48779c3bae1f370b5b829dc12ee0b770f00b51c43dae1fe17fd8aba441911d471d2389170c1022ffb0d238c7f5d70e21d6122e1bfec370e351c7054e8b17c407e1f2706538276c2fb61ebb043d8fafcb1c248c7049b87c943a6dffb18bee82d4c18c608633ce1b5ec5cf62083d3b0b8b54d6561d7b185a987d4db961e7b18bee9285d99626b92c3d8f6ec51022c1b105ee76ec71022761705ee7aec6153e2152d5d8c7e2416a6e5b104ce8255c18ee1edd0ff58306c143608f30b7987bcc3ee61e1b04b587e6c190a17dd04319c31c3c1a76171a60796c63f120b5350d882d942eca0a970b9b85da4190a17550ad582eac11e616f30fb98786c12d68640d0d8c3215ad61c1b18bee87fac183608f30b798786c12d624810f9e73ac61386391305ee7dac616a6155d20e175ac7cd62b8b0cb58fc8c43c35e6b18bb4a1ac34d6317dd4e1882d4b0d6317dd05a99170c18c608630bd987ff5e5620ac37f207cac683860b52d958c5f7416a6dcb10be99436412b6177d0479859ac1219dcb1ef9882b0dee61ecb19fec956935963945163f0732c62fba0b530b35825ac11e616f30f0d8256c2f361f3d383f85f4b716308010fc482d4d72621f53459885ac413621e016f98bfcc418c61f9b0f798286cb609ff3185618270d1e61df318b35825ac11e616f30bcda6cc31e6317697b98c2f743fd6081b050d823cc39e61ef30f0d831ac3f36ac31043166cc63bd61e1b04cd8256ddac18b318bb4ab645266294516b2864cc6100216010bee82f743fd6081b060d8286c11e61cf30b7987bcc3c360c6b04b587e6d4a62557f0631694c62fba083d0bda853d41819b93185a9b84c43b361f9b047987bcc12b60a1b0be9855743db991318aae859cbc2630863751885da4f386ce310f0d8546c11e616f30ead9e2d39c6308010fc482d4cfd8617d311e8821ccc5d216f30bf5a68c42d6209b10af6668c73d22c7e0f518c2d4da46217d304adbc8c611e61feb2d82748c616a608730bb48777584630a1b0f798742d17a1bc318659824554f219c318bd987ff4a1b1ac318bee87cf42f6a080306066d0c662de39b70b46650c610021f89055885ac415121ed6fc18fbf844acdb8318fee85d4c117a1e3348086a0c63ae20c5d7808620c62a86168cf818c28bd606327b96400740c6c42608b0c818c8d041091e031849b8279582a1c031864585a2c11e616f30f0d8256c2f369d90d7e8c7e256e220cc8c7e8c2f7416a61feb050d9861c11e61ef30f0d8256c3f364a86dde8c796c10a5dbd1840087fe4100a0ca10aac72f46928e0800c5e8c20043f120a910b4885cc327a31f8905a987d942e6e95d0c1e8c30042f1239450f5d876ec18ea09db0feda37463db60b4705a0857d43d1995d1fd2087f3bcba309cd1f6f6974618023fa10fee61746153a08132c4ba6743b3a327b9540066746adfe1788f4e8c7e242eaa15e50ef28332460f21da8e8e8c2eb4123ad010f0e8c30043fba1d4105f4820643bae0b8f042785d3c3d9e09cf456882a7429ee0b69686882274149da6d18424821542ea617bb0bb39653418519ad1842485eec3b0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e834ca07dba62b7e1fad065f75ba63fba175305a1ae0c34dd3f0e920e171ba642a63ed50ff58206c18360a1b0479873cc2de61ef304c5829ac3bd6099b04ad82b6c3b96092b063585a6c12d6089b0e8582575f941cce98f42ae82319d3ba090546827d42bea3ba11cc982ae410461dfb5c348776c11a20a3b056387b342cda0920c474ffda5e1d30b5305ee8854c18360c630b7985acd77a180e9b9f9b41a3fed30bdd050db5e843de6ab690fcd8218b9ed3088347a863da62f5aa2a0fbb4c7e2416a6098b04ad82b6c60f20cc9688485f4bf6d31eb32119b8da42b863aa0f5b4c2a7d16e1ab69c5b482d4b96d3457950e062da726d208730bd9899443bb9936992a982d4bc6d38d910b8768da702c280f0e1b4c2eb5dae18369cab4b19a53ad1bd69842aaf0c42ea59d698adb85da42f5a856905848a59df4d2203eeab4c3294941595698bb485eb50cd215b77cb4615a728a21ff6fcb4e514592d21ff6ecb4cfafca7e6087b1bd08b17b92d30c0104249a0cc407e51c7162f87c9c194e09db0bed87aec10f63ebf33689fb1bdcd3532369c8bbdc4e18ed0316fd48782cbc529d90f334ff8a4ad95a6698b8eb69a38cd30bad4334c2475b4d1fa698f0e9a0cdb4d3c6714b5894e83d4d31ff50bd6b41a394d30bf10664629a6180208550fee829f416060cb9045c87a143c421f98fe34c7f7413ea15f5053eb31a477221f26e634c30043fba0c75043a8f683a8d309470ba38276c18761edb0f9387fed8a81b8698600857ec3ff609db061d87b6c2e8e0b410afa82a33a0d315430bb4b9924189a9cc90f0eaca24bbd6a7a8efd4c786c2a3608f30b798782c3b16d030fbd4c22c43c16090b0479873cddc51a7a9e654830042ea608ed0a8e874743daee5d10607a550571e2d6a960d4ba2a415720cb9060ca96a415eea851054c8ee85d9521f2704538329c2bea0c6104ed8776c2fb6b4a8f2d4c79cc3d59a5a984a8b2b25935217e57114855e4684e1dcb115092deb9353ce290b7ba8aa44acea5d104fb87bdd1912d328e0d4c300410aa09f55d54a20c43bc617730b3a8754c16821d67056c8cd1bad5308550b4287a142dee0af704a8b38a59591baa9860085d4c13ea88310b3a82d0415b20cb90afd8931c13b60b1311f368aa63fba17590b18832e4414ee8a904818931bd95308d9066c8e64b99531dc30b618270d4151b4a98f338571c2cce08c7047387e3478c215530b49879cc12e61eacf454c7f742bf617fb04ed87f6c3e4e1d67053e85f8cef2da0a9842a85d4c2a3a1d1d0f6b82bdd71e21e857f14baca59d9216f718b7857ec2ff624c704ed87f6c2ece1d671e309de5c4de6fd28f594c5f74684e0ba304fe877f52652d329ce9485773265308557630aa4a42dee0a357e94caeac62de0a755024674a616a6155d1c69875742fa61e5162048256c2ab608f30e7985fcc3c161f8b0b05bcb842e6215d11db16a4a63fd6ec6110f1823cc2dee0bb30aae82b6c62de4933058a859cbfc532e651e0f82e8c7a8d9e2996c38f51bdc53156b04758c5839c533351040085f75445217e50aee87575c45234270afe92decf6f61d9b05cd886c411e61cf30460855ac18d608eb0bc68d38bc4538ac90bee688a62fba0b5372148d09c2afafdc90479855ac12b6178d0be9855342e4608eb115087e8bc8530b5325bd8766c11e6f82984ad82b6c2fa60a9548607a0a63f120b530fa9857743aba21b1414487e8c96f60cc90451996c42b15ffc9c7e487fac10369fc98479873cc2ad608eb516463f263f12bbc90aee875750f920cc904c5acb24171587c98ff28bf0c71edbbc985a9bf72411e61d4b056587f2c12b60adb0b5c85f4c2e46155d054ab6f442a261672fee4c7dac71eeddc99c69857733b930c010feeb572415720cb9054c8b5847741d5c98afd8ff1c13b6ed88d2e4c20043f12cec906318766c1736085b36a1823cc39e615f3056587f2c2ad608eb058585ae42f1add410f40857442e4217310bfc8794550c1cec98bee82d4c2d8609c313188218c3b3608f30f0d8256c15b64b930f9e85f4c14060a95489872b274ee27362c564c75f412fac2c8d964c23cc3de61f6b0bb5a8b262f1a8cc8e164c25442fca1579733089f0c2f959cc9d6c8a952540c2b4c94464633262fba1e7d117e6d3262fba09c310a982f7496f6e5d10ff58206c11e61cf30ab58786c11d6178d197e6232610020c01042a82d4c2ea60bdd0ff58286c11e61ef30fb987bac3bd6095b0fcd831b42fa6683305d9bdac52a92b2890b7ba550571e21685103fbf5243d02174105a085d64197215fb0bfd8276c3fb6e3498bb38759c19661de33bcb7f5261802152105a0859d51062177504f687bb42fe216131ab3827db2a93ec610b91aad034a9308010fc482ac42d621e014b248227417ba08550bee8206c18361cf30b798252c3b96168b054482554194a1ea50e9b824ddcc021e85061b8770c12a215790ebe85c632c93957145247992610021f89762485ac413620bb74ab8822755491ea4985d2a3f435493f2490e8ea2926a38e1ed6f924d471c3dae1fb55c7885a3496c617750fdb8fb5412ba1feb131f827b3d893f2894a28a7a2502c2a4515f448787548921d614078691276b12f58928e38203c15eeba090fda85a35e09215fb3239a8123e0931fdd055c832e4153217031025681262bf617fb04ed87f6c3e4e1d672ba667e2618020bf50efa8ee8473260ab90411857ec3bf609db0eed87b6c3e8e0a3b05638269c1682084d0f7e823442d9a1e6d04906ce2618021fdd0f308740c2fe9a3898feebb62413b61ebb0afdb19442e060cb8f6c4c7b6c3e4ea8511f408fce3eb1385611cf16d62610021f891818b7944e6c61d9b05cd8216c11e61cf30af982b2c3c361dcb0585a062418a20cc10b9887f442fa21eb9335960626484a28dd1c196fa27596221536f2867a27cd12acb10f0eaca2410aa0af70f42a55c57412e608f344dcd8c3ac2aa88e344c251c2e8e09db061d87b6c3e4e1ffb1bff6aa26d06651c75c78b9823e51391095944c5c44a38d) (ReplayFast.packedGroup 6 0x89d5c788ae6357731f8905a98267412ae0c770ea782b7c2f7e1e2f0442ba6e4110623810f938329c2d4e09db0bed830ec3d76087b041db66e4141e169d1f5fae7a4918e71797df4766e62b4a1d1d53f47a6e7e372fbe8d4dce9fa413ba215119687c6e62b4a16a50507a580417dde1b98fc48215416a61dd904b28550d1332e8390626a92e4133a159d05e98255c18ee1d4f056f879242a9217ad064282154a38e089d5c78a3d643f6a0a0f25b185a3416d20abf0bba8ed049c9a1feb050d877443fa208f30f798d0042ede1f730e8585b842d0a316f20f8876bb497308010fc48215416a617ad4e9c82c14106a1e850b42b5ce4152216910f4887d2411ae09170e8b85da517a21e0b0485823cc39e61fcb04ad8772c69a681510be975ce716e21769044e911b5067295990400ae3c43f6a4b630b46b60e42eea3ed50e8e87fad0bb208f30b408575d60a2a698c19cc5f74167a1d7760788243b3a7308010fc4aa4e43e021f49046b85da4190a8bd10e8587bcc1436089d3de382f9d71e24b631f6aa3963527317dd0642a2dc42ed2c6390e9e82cf43aee0c3d0f1e9f05c3f06171b044d8326c11e616f30f7987dcc1316150b0f459471c121e1d1d7150718e6100217dd044ea50e5a0d215350e9a82cd4156e0a3d049e9471d71e28f590fdaa566496c6168d0e8e8237d1c12f04967b48fb55d3320c630ff58570c11e683e8ca1cc575ca38eb8f14acc92d8c3a3ac6e904a7760e6129e08df75347a0e610aa81d90582820d43d0a168554ec85eb42ed217dd05a9adf6516e29dd974cca3f6507b2169d4cecbbd631fb31e1d0e8eb67636fb308010fc482d4c152216910f4887d2411ae0c57048b8745c2e621dc30f058242c11e61cf30fe58256c3b9634d31ed8825e307b317dd05a9a2dc58bb29dd98e9e82cf42cc61e6304b18558c3aee0c3d0f1e8234c2da66c26e2ecee765d33185d9e83482add60c1b9d9ccecb6766a13aef58ccecc2c252f32a598d4ecc7e2416a6159d059f876bc3b5a17690ee18254472263b40c0ece1d64135a0c85044ebc36511b20b0905b4b6b6412ae0c770ea782b7d3f323b410ff5823cc3ee61d1d5fcc76b6610021f894e6c82a4413221f49062b8747416a6ceb16118877742aba17d304ad823cc3c168bd0ce6cc20042fba8b710e8ea5e651eb2d0690a9a82cd4156e0a3d049e85d7d9ed2a59905ee908cdd332d7a118b7879bb11b3f79977ac7c3662fba0b530e9e8798c12c615d30ee98235c3aee9f595bcc8243b3eb30b6930637bd6617ce0a0f0afba56631eb317530afd85fec498ee8a904ed87f6c1626e348c3acc7e25d6b208c9054b83215d6d1eb59c7ccb89642ed296595b2c832150ab28e594f2c95b2c13869d596834ad565ef320bf6ceacc20043f12169104c8a2f44d93a4040daacc20042fbad0690a9a874d4bb8283e8c2acc5f7416a6163d0a9e8253c2c9e2e652b6587fac18360a1b04e1823cc2de61ef304ad8226c3f3617d30fc1941fb3cb3175f062b82eddd891ce598ee195b2b1cb308df0b2bb41a36cb315ad0ed6874fb2cb317dd05a9874f4167a16630f318258c2ac608d70ebb830f43c7a08d30b69826fc2b5a0c853613789663f120b5304ce856743a9e17bf055f82cfc2b5a089d0bb4857743fd6081b050d823cc39e61ef30575823ac3f36e0590ed7ae824131a1e8d055a85dd43c9a0c2d0b618548d2281e0598f828770c6b024b7b4664a45037f330c851edc9b78b3f330ca50f528747dcc020beec7ccc2275af31f7998b4eade67b2d2509cebccee3c58cc197998bee8575c2c7a153d0b27876b417ba8e09235987fac10360c1b050d823cc39e616f30f798262c14d61deb04cd8256c15b6092b063585a6c12d6089b0e85bf2843f0642337b586566617ee08f7753469666100217dd7534824d43a6a175f0ed6ac543d33316af048b85c3dd4d18999842485d4c3d3a1d9d05ce85e743f3a1557053b82d3c3f3e16df043f830cc1266089d7b4c63a67f0520b52fb4cfaa642c1e0b690bd6a6a63cd330c85594c69a663f12098b0ab582bac19920b8d27a666a66190a9450f54cc2c242ed20c850bd6b4a65f231b299cf148b993a533c29904aea422545330c4d733470a6610aa16bf4d0c85cfd59320baf0f42a426359331dc304a8b38a50932949919a88577329330b530eae8557533d217d2c24cc2005699217e571148cd45d832e8291a1387704176a4b7b1150831ab213317dd05d7ae8258cc28b19055a8543414ea1675468c87dbd2e3209fd1a13adc662d86097d7fe465c6618021fdd0ed18ff1c73260a7d065c8229c18c21ddb0ae38319cec8d8b19842a85a3413ea15f54ee48ee84146aa049055c60c67c852bbc8fe8cc292c3a96f7691949a22243b521df10aac634661802316f15d5857ec2d4609db0f6d8271d8c320b40fc8cc300410aabc190b5fa68642e7ecac977b8b4e44175ea5c90f4287dbd7412316f6330857ec2ff609db0fed87b6c138e1f270eb3a18642a1a16751fe382d042d46c6198b1887ab30c3308555a1895d34146aed88cd0cc21543b461fb525b187eb42a8e1ddb05638289c3f4e08cd1ae38588c3d0afee8de0ce05845cc9dc198b988748476c5ec1984e1b4a2411e6156b0bc68793411d60ceb0e7987bcc3e360b9b066da8a2370331f890ad5876ac3f56bfe90479873cc2be60c490ab5823ac2c36178d0aee8793413863078dff4c7e242b561dab77f4c23cc39e6098b0ab5823ac1992178d1f2865fa61892e7e98f28bcb834fd30b6958f48814413b9fbe98bb485eb4f6f215dccdf4f4e456061ebe9e40089ee43ee62e250479b1e4367d30b830ed285475bbd1e3e99f288a44c2bb9c3e985e88d34b07d30b5304ad8f34d9ea1dde98bb4ab7a42f5a88e8d6f4c2d4c2b5aa6e90ad682c8d94c1d5e98f0582c2c11e615f30f0d8256c10b69d90dcf4c215414ca6bb2ccf4c256c2ab608f30e798782c2c16f2e0d8f4c2bcdec81d1e984ed859eb23d30855044c830542e8a2d67055c7fba719d2ba0925b177ba617ce0b690f8eba9241906)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef3359dbf543084b08550ab285a74757dd825d338832143d26a825842aa3f15bf8a162f503087fdc2aca802504419a0cc9c4d8025a39bb18147c4ac7e0efe2c2155a30a17250ab282195df098fc5842a87585678a162f43e2a5145b0c264cd0e7b61f161106cbc55828b3a4596821725044e937ab978b08550e7b96cccc999b3c5d0fcb2003a78b0c85042a87a4c12cabdc50aa1a55c55b89bdc5c1b48757d3b8bcb690441ad5435b8b1ff570dc73716100217dd0b4082ba43dd209e90af4877a4182e15d705eb8763c3f1e0b4f046785b3c1602163d0a9e83215a38bfac50f0eadb143a1e9ec50eb0b20051cc25acd2e5b67b163d265cb7042a85594123afc8506276db163bb2091d0e8e8313c11ee77876760aca23f58bc4450e87afd143ac208550f4982594190aa8c523598854d798a82c5047ba691417b982c594b382a74407dbcc58fc483124a1660bdd0b878306c143616f30f798232c11361d0b0458879457d221f830ffaa3984153a6e47047b6a31610aa1e850b4285c3c111e50b30fc482d4c8d66c9c11c69a6d143bb9bf458fc48215416a61e9304b2a9114190ada45047bb4d143d0a16850b878223c8d6672b364e082f75368b1feb04798262c3f96095b0664b0fa42fa5d345a3598854d868a0a9d6cb470d163f120849042a82d4c2ea651c704418b17ca52e08630631b91143e4e0ca704ed85f6c3f0e087b04738f1855c8a0bdd0ff5b5e8411e6088f04c5874ac12b60cc90be9822a42d2a0bb30614a191419661e8f0a8aaf5035c8b1f8906249cacc5c62a7e10b87b5c443ca2f2b13a9585cc30c8b151305f887f13748b088328e3769161612d444cd22c7e243fd6081b060d8286c11e61cf30b7987bcc13160a6b0ef58266c12b60adb0495831ac2d36096b044d8742c19921d5d7e50751163fc29a9105ee79117f6d20b52d222f86e4189dc4458eec822142f5a9f85047bb81142e4a08a50b5287a3c151ed811062782045ca81e045c7bc82e0c46aa1783062785a74b59ad184cfc2c56959ef1ef85ddc28283c39ee234f0afb87b5c17ee0be7044285eb58c0aa1f948bcb1f83770b1f8905a9b8e151b0a099d04ab831dc15be17bf0f17822155371e385854b85cdc193e165f0fe782215ef722016cec2e2de5f10a0c8b6ddcb00c31b0be58506178787c2f5a17e16ab479616190a17ad74c2820043f12a2a1055885ac4cd41e9858b0ba2f44112e17e10a85857c46471d185d5dca5a14185e1d0f0b0b87f5c3f9e089d774282da51d09ee858bd6bda15b5e28e85cabc873dbed0b15554abcb5a1728a21cf6cb42c5f7416a608857e42874f4167a1dd3046b875dc2f5aaa85844eb0a14f82e08832d13a55e4121e17e10e8eb2d03850b0b694abc8243bf90b17ad517cb9be42ed208010fc4acfe597f2af050540875243c020a49044eac2152af2f8858f6b85f84a8360a8b0b45873cc2de60c0b0a859fea3610ba0856018a55e596f21ed6d042c220c65a21e1b04798322c9c4e1ed70e8ea50c35e0b08015e8282204113ac705062ba2f443c16dbb96af471c163f6a8bd10f0582c2c11e615f30f0d8256c10b632d11afa90be42cae17e10fd682f9d61125f790afa832337a0b08010beebd814126a1d350a8085c042d5e089d508285d7dc20a0bf70fc485f846612081b060d8286c39e616f30f798302c2d161d0b0458aeee42ea1e10585849540b420b084972bc82fdc66121feb040d823cc39e608eb1f28bfd446801f605ca2882124f6f2683372bcae81415edc605ac5ea6fa30c0b3cbb5228b6743740b0c010fc48215416a608ed7f7c8220c108623815400a6fa43e4e0ca70b5389ee4101e09db0bed830ec3ee614f30579827cd48a21fb504a38331c2dce08e7041d823cc39e616f30af98303ced6abd690ecd87d6c3d561d5b058d87eb42bea0bb304318318d8ac20b410be98788c198616f7046887acc56a644a90bca87b34159a15dd2b9a831743e5a0b2d0ad4830648a7216c50f4a72fe6152e1737064fad1e367f315a5045285a955f72b079503cb77e42bee8af90b77777e610aad1f9044188e0550021f2704eda47e537d227b90f0e87dcc11e6547f0ecd87bdc15ee09f704078318c182a0cc3040987ed4869dd1f9e0fca47e743f29be97b48687e67c2632d0e0fcc78749c4efef9dc78afbe79df2a8014df489ee548a2e608e77cccb4479761e1b0a8d82c6ca17ae608f37cc20042d021fe70aeb8563c2ed2f2f90ad285a9411ee0a8f457cc5a7534f1f2f9e97c874759ef1d2f98424823dc2d3ae578d17cc20042fbaf7790b4087ba413d215e90ef487f9c2bae158f0b1e85da521f208f70b4ea69e4151e16a504f29389c110608391d5087d2c2b861cf304958296c2dc67e48c87cc56942fc287410ba58232c11e616f304c58542c18365737785073de62fc2a0c0c7bcd4a5c1071f779e23ca35e416120b696dbc82a5c2e6e0c9f100b8bb4578c1db798400b0de415028b7965bcc5f84bab18b79864585a2c11e616f30f0d8256c2f363bb0e1bcc20043f12ed79044082a442d223974f6bce51443a3a17e14060635e758f2a57905fb85a752af3084972bcdc59c9c4da579ce3cb89e52cf2e9790f6b92ccd34f28678f4bce85e4d066b17905f3a69e42e2db1799218b79e522f32e2513dc99efb42f309e5050ca39e44862a6796f3cccb44163615f304f989ee441e18e79840087e2415221e91053c659e62b96c2790ee5699e65c4a27b92adf619e610021f89055887ac5c0619a79a00591d5c47021f2706538276c2fb61ebb043d9b02bc4f31e2b0495b09e611e61cf30f0d8256c17363bb0ce3cc762d6cc23030d63cc2a5c2e6e0c9f0bb4ad1e6402e15ab04798786c65a28e40e23cc75542b4a08a50b52abee540f2b0795fdcb21e6143e15f76c0885bbb60f36b3305f38225ce1ae1716d03cc7b5c126e1d3725999c35b7f73efb9196885f6441e1efb99712b67435f730bf704f7b60443c3df7b98ad582eac11e616f30f0d8cb4563d1c7b984c687a3410eafc68dddcc58a45761dbb99f508cb433773) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17550e8eb615306ab0c010feeae5543c6a17350f9a822d4196a179704db87e3c13be17df0fefa955617020c41055e856f5fa29b955ef2a82d3c2dbe087f54aaee15499a2bc956c2a85d5362ab915568aad412d9cc191558b1f9d9cdb249a15591a78243c697e4e271214a3983bcab17dd05a993345792a17554e2a874f4167a1e6304b1830f43c7a08d30b69875742bba1feb050d823cc3de61f7304c5829ac3bd6099b0e8587cc4e3a273330be882744c59616f50bf66715610aacdc57c2a82e5c3d6e0bdf5912824743a3a1d5f05fb85594757e9578fc2af615570ab1d1d3ea37615616a68f950fa987acc3bca17e5682a91d443a15d0558fc487cc4e3a2a69504d49412c2bbafbe9050d87bcc3f364b7b650487e8b1f2b08010fc482d4dc52a1f3104589c74413520bd104e88974c6ba662e90aeebefa411e616f3040d8f0e43ee6098b0ea5830ac3a561e1b04ad854ac3e561cf37eb087a042fa60c0b065587b05cb2af7695f4a796562fba0b5376588218c18c6083d0bd982df5c5c1e995842a85b5c3eee150f065f856fc165e15657c72824742a7e7a730aa1bc2237d2b08010bee82d4cc4261e8145a087cf43d821e7d04be87e8c2f668508d34ac7e2416a61f310458826a42bba081b050d873cc3de60cab0fcd8318c3d660c79040a78a563c161d0b047987bcc60f229d2de4ac7e243d5215a918cf951ab592b0b010b1e854f5a389f495842a858bc12ca9714ca4ac270c96f671d11a138782d3f92090adc4ac5f7441e21dc304a892dec6766f7a8c44ac77658c09f095c84a85eb42ed2b224c84ac21543c3aaf1505fb87c742e3a1d5f04b2880fc40feadc4d78ac7a4c123a1d5f0b88ab7136e2b15b76b8ac24754c4997158f1fa0da42c5da715860087f743c6a17350f9a822d4196a17970b5b826dc3d3e09df0eef87f7c17020c41055e856f42ed2fd15f2f287875342a1dd9048e82d7c3a3a17f7630287d7d0c0a0cdf0fd6a4454110632d11995822343c36094704798276c3c161feb04e387cc43da2520ac88ac21255002f0310eb087dcc5c4a0c8d047987abc128e15470ecd8276c3bb608630bdd8271c3cf61e231f5f822b4155a53370b34830a3342b08550517a579416121e654bf287d7c123a0849042a85d4c16be171144188550c128e15470ea382d1c2e8e68f304ed8776c2fb61fdb061d85e142f760afb058385d9c29f60c470edd8759c3ff63ebf1e3082e25506215530ea9830a43bc60c090634821a419662f510f3987e643d0a0cb90b1a857643af20904cbf2c3135f7ca0b5f5df2b99a419bdfbe5a825bb9a377cb08490ba985c451062154304a382d1c13b61fdb0bdd8271c2ece1dbb0eb38fafc78c20b890bc48554c3aa61d710ef1830a4196608690534b96a32bcb1d1d0bfb797963d26e9e54a2885fdd2c4ada695cb285c4416bde9e5842aa15943bb209656d3482d7c2a86a0617b529eccdd762168d04a38551c168e09db0eed87f6c2f7609c70bb385cec158e1dbb0eb38fafc78c20b890bc48754c2aa61cf10b09a339585ca0c4d5a64bdac43bba7a890ff59c61c18d9c2e58faf821254b4a1d71066f830a43f5a08690534832b319cbad91063187d7d8fc20cc30edc875c43cda0ad10b667e3963fba17530eb182d8d5249e8e58600821243c821fc90fab85b5c10aecd914a2885f9c2d3aaf6556c88295d7d121e5777b2c7eb53771af65dab28313569928f59042a82d4d4532f6b1564c877742a2e5ff3763087fac3d0a0b170479832e44ace1d2b053587bac3bd6095b056d82164192e0c6d0be987c942a2608950be287bb5218217f10b7a6d59614aeb8f125b1a96943cada565842a87a145ba58565ecb2a87e572cbda6954b2765978ce294514012aa5963c2e0b2f0517854bc106e092f5412645961092175304728339415ca16e504cb832dc3d3e0a5f0aafbd995c64a082efb32c21543bb209656d348567c2a86fc65103f85c4412221edb0efb8276d454216870f5283294113a1eef0b0f8204c930ea5d10449a3b03f8cba06176326f19610aa081318d8b51a3d8cb1df70b4eb11955b22c7e15f449bacd8d12d0610b37691963f5ac7b8e232d3b15474ac0650626ad3254532f6b16f52877755932ec6105578e78c2cde9dc970d28c5bb80cb0c01042a82e7d4b4a6eb30bcf8251c168e17476344a7a9514c21fad41e88276c3fb60c3b0b37878843ee21edb0edd87fec16821eef05c4832e42c121e850b0faf944155da3a5842a87f74146a083542d2a9694dd66094705a385d1c13b61fdb061d87c9c3ace1ffb27236969612bae0890eee61696189ab4c9514cbdac55932dea50eee82abdd8c2ba090b378c5bdfa52e1a58afda86962d461f5904ed82c1c2c09bea58511823e3bd4be6990bcf67a962e8e8a61061d87fec11718ea5ca28bda962feeb524db52c300410aa1fdd0ea082fa42fd21fe9040c8285c2fae178f0fa78333c139e1d810b5ea8c95264ada690527a514429ee1e650aa185a74117224c70afd877ec17f617fb0ffd8276c3bb617db0fed830ec2f7616470bb385cec3c0e17870fd38311c3b761d670ba38fafc78c20b890bc48754c11da4ec57d92afc9610aa1da31887875c412da1de304c685a354da2b3890b1a87eb43a2a16d105118d0a3f64b0855066a87a142d0a1f0f06478c43c3ae2168f4d68af944131d93258587b8c9740c2e624d192c75857a4a0b0f50fc91cdb7a4bda69052785c4528a214f6d692c76dd1a49cd25e720b19c31a4b1e3f0a9fae4936a4b150f04eb8783c2c1ed3c4d292c2cbc2a5e08370497b6093724b163f591276496177e510744cc824bb524b08550ab2be8952c4a0b2f6d34854fc2d3a154304a996e5dfc4b1e6705b38276c18761edb0bdd82eec2f120b89060099624109196258eecb98978c4a8624d312c5e0d8ce1c6259995a00930c4b3e1345a07e8963ac2f2250eecb4d059002153f044185a74e315f225ed349e9cb644b17dd69e2b6094127a0c2f0442a77143abeb3e96fe287585084a0bf70ad2a754417ba1f89060d8286c2de6) (ReplayFast.packedGroup 6 0x159f0aa1aaa342e2257bed546d5efc3f1208550584a6234da86a5756f52aca65712a0aaf0f42ae82516320ab57c46822c43f221e5114e3833241132098b0ec587bbc11e616f379ba7e2363f121e0b77f48242b311b0c01042a87f74173e1fb54886b0c34139aeb0d6b8682abd5a82327b5d048e01d10620a614fc4a8e2473260a350b81a81241971d70d8fc4967c498c60cc90b2882f9411621e0b04798257565e1eb0d842a87a142d0a0aaf0b379318c3fa21f232a359b2745185c30d842a85e7cdd661fad04a38551c168e174704ed8776c3fb60c3b0f93853ec3ace1ffb5e32a243419720835061aa0f442aa61d530bf1a29a3121b08550feea2984146a6382c886c2154e6c6a369055785e7c3d0a1fad7f74778363f1208490ba9be0343b3a1f9d0f3b87d3c13be0bbf4206b9505168288954302858fc3c36151b107885cfc2d7e08f30b7982ebc3f6a1fad781a8782c3b1608b1066487e44acb60ccd0b078331c158e16c77a06c276c3bb617db0f6d87c9c2a8e163b3f2e610363d26c834fc06c30043fbaf6f50ea082fa42fd21fe9040c85f5c199e1d810b5eada9410aa1da378fa82c3d87ea0c4d36a1bef954aeab2995c4a8220c3e1e1e850b9c857ec3bf617fb04ed8776c3fb617670b9d8781c3f4e1d671e308754c3bc60a231a1485de43c2a16d0e1fac793c3a3a14f75daab77d610aa15430b8887ed5b6aa08b90fb4857ec2ff61ffb12638276c3fb60c3b0bdd8591c3b761747481882e2496c6b3890b467c7d63f12e54145a0a2254149e151b10788793c2de61f0f0fda8762dc5aa0cc9332db841429edf6f5d38a87a4d45ea1dd972a0a2d05112aa80150fc883c41106580b0e8ebcbd5b3aa5b9b68c27cbd6ec7e17b7051b9defc2d4ae104d17ac30041092b8f50ad8876c4176217b10abb856043f0216c9041bb60d5f1ea0b090ac487624f9a6504b33397e3d728a209d6dc7ae514551e9d8f5b72383324f8b6098ad47ae43d551aa1cf768aab6754b59aee84c87ac7f742ea60b43045e878cc2a5e1e0f77bab4555e929ef75842a87fd42a86857536a1a95d56532b8950bd787a151baa1fef0fc4aedd706ea0cc904c58762c11e616f30f05bcdd62e161e4b0f1587fac3eb60a2b5b84a822306eb1e510af2822c4c7f61e0b0485829c411e61cf30ab5831ac11d6178d46648d38b4aebd5e977b8b40c30aeb80e951b4a404372eb1e3505cb87adc109e169f0b6f8577c17bef0955912830bc3c3aae75048e8757c3d261d1d05fba79d63fea3abf7e426b9d610aa15650e8e82fdbeceb1f8904548312504ea1e3505cb87adc109e169f0b6f8577c17bef0955912830bc3c3afa350f49b2d542b4a08a50b52abee486298275860082125fb6a16410f2085f243f921f570b6b87a4d28eaf735623a651d63c3ada69044e8215b88ebcb55052abc1d5a2aa0857543aa5cd43c2da8758b8885f9c3a3ae434f83af455410aedfb50f0ba1815112aa801403ac795c14ae088377b277ed63bb215435c78a3d65176a6d43367f82155653294955c4a8545cbfe61e850f928757419720c9705ac82c5c17a283d4c5dac295c3f6a4b630b468795c80fe17750f05823cd4d31fdb58fee85d4d216a087d063e8758c16c61f630e9982ccc2e661f7762dabe8d57369c5b58f0eb69a4113a153edcdac3005cd6a0b2f4302b9505168288955400856fc2a7e1e1b1078832fc1106718b0fd6823cc10161e0b29c3822c43cce1d670ba88276c3fb6174146e879ad63bb21e9304248215596aa94b5665a854fc2a8653870f338259c16ce09db0eed830ec2f761e8705dd830a5596a150f0f528307c142a5fbed65ad6e5c434dccb5ed349412df7ca171d3c3fba653296b7b8b04418550ce6c694510a9f821bc2a1efbe50b088544452ce5b97065f9befd346a1edac85ac21242ea6fed5538aa78d419ca0ae5065b8297c3d2691650f0eadcd5ee6b1725646a6dcd7966a082f4b9ae2d05112a1e1b0a8d883c411e616f304058782c3b16afd11ae972cd63bb2d1550acf8550c10aacb550e8e877dc2e22f13536a19b3fd6532dea55c4a82abc3d0aba096330a2c6414ea150d5c9a8587c3e4a1eef7c9ac7dc523d1b935f654832e42bf63fc704ed8224c3b0e1524f89ac21543abaa1353c3f9cd8d7c69a1358aee821547872f4f15f1ac2abd99d26eb2cf1ae18d43c3abe410f49823cc3c368b415cb2b69a55a4a169d721aad4930c6bba357d1ac5c9555a9ba35d56a82955d4699a35e8f494cdbd46b0c01042487a4dd06a15b10ed882ec42f620bc90abb856043f0216c9461a820dd168215a50b52883c4ec7d8c358eecb60d5486a09d73bdfb90d79d225eead21ac2c243b12158933399412c8d7dd8358f5dbe504e761e835c81abc0d5906b945158aa8583be06b8b410ad2883c5cca190358fee85d4d8baa17430461abf542a5ee541444a9302d5001afd58eecbdf551fab94510f077df5610aa1d5d5eea85ebc3d0a8dd50ff787c942e3ed1557a4a85c443fea15436a6a8cf0c189a6d43367f823bdccd20bd14a4aa0f56a8d66c9d7e8c6f75698c6736304419412c9bf6a2995c4a6375610aa0c15040987dc411320ac5377f8c4038bab89d541b4b6345a2aad9d58b1787fdd5002088347309389b13ab1ff570ea87765500281d54b4278757d4d2d1852d66b5a1303ab0883220d7fb56180208550fee8750417d217e9040c85f5c2f1e1f4f0667ada943c3a9ad5444abef94161e0a4f04b2a4b5335ab1e4f656aaab563d26c8d4e56ac5c9576aa1fb5716a82c3d25abdb5522df78b5610aa15a5045285a9429ee6adf04c785a3c3ee208e9062e953841026b4d10662753563fba175305a1822f43c661e3f48089e1fd0c0a088339f97a35612caa8d5f534a0da391abef550f0e82a74fa8e1df70bfb8583c11ee090f0a8785f9c13ae14f70f07ac893deabe75504678577c14fea954fbaac7c54192a171f7c18823bbceabcb5505748213c3d9e93555b526ed57a2aa0a4eedaac21242a8617111edf822e396ab83550ec785a7c12be916549aad3345792a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdced420e832c414eef41d4db687f8549d9f41d842a877642fc208110f6b856dc2acad184c20ec212410aafced0eec85f84102227b90fb9853cc15e609f30479873cc2de615f30f05856ac3b36160b0ead82c6d6fda0bc904eb9a0cc2aca5062dbf6c2d4d0fda1dd3043f824fc469eaa84c3f6c21242ea632d104318318c198685ed0ece87e743f3e163f0b079a0cd112a860511e885cfc2d7e0baf0fd687ed4119a0cc7056385b1c13b61ddb0bed87b6c3e4e15470b1d966d30bdb99ed04cf8805c2e4ad184ccf6c2154d06688954302b158447a2daed68c285c9417aa1ed504328559415ee09f73c5a912a415861f152b9abcb8418321f910e7c8581c3c0e09db0eed87c9c2a8e23815f7c76bb610aa1ff7041f826bc2aca6acd0b52822943bde151f040987dc4d97e08e942e87f3b736da1fe17476773b618021fdd0b9a87cd4116a0cb50b5b826dc153e09df0befa955349db1f897476832c416920a770ebbb8cb43dade8ed842482154e18e1f730579827cc11e616f30af98766c3ab60b1b53b682f24116e1777041b94e858ce2096562b088f443c3a39e373b6f95847d4da76de836821fcf82e1d2f048788d3d74899b6dd9b6a8db42eee17df049fab7143a5db36d865885adc2b6eadc50feb68db618021fdd46b685cd43e6a08b5065a826dc153e09df52aa635b61092085550b682f24116e1db7041b97e1c12cae96d04eb85a74e7623ea6f4b6c7e2560a23db90fb982bcc11e616f30ff58762d6a81a16dc0b687e7d9159816d842abb9b412cae1b90b1faa353dcdb08550497a94942c5ed1850ab28d01bacdb1f89063b859dc3dbe1dbf0fdf879242a923b410ff5823cc3ee6098b386389ee47702e1b90f17649b63f1208557fd687a7412ae1d57063b859dc3a9e174f042f82b7c3dbe1dbf0bdf87efc3c9215491da087fac11e6098b0f0da2d043c5e1e9304b2b81b4141ed06d45568ee03a0db53a14836c24758ce1e06dc03694e8580db171d6338601b75b5a3b80ffd6c20043f12f9ad0f808220419221f490af38205c2d2e1d970aab85d5c11ae0cd70b00a2f443c16090b0a8582c2c11e61cf30b79857cc3c36094b0465825ac10b6cdad0fcb821543d268dad0b0b825955b5bd57170dc736b6a7422540c6d6cab6465a22641217c87e5c2e4a15a50b528229560f1f9ad8bee82d4de55a1d3d059e8298c3ba60ad70ebb85ddc3d9e095f0bef821fc14fe7c170441a5ab42f06093f475682c242d3aa154c756c243d60a215a50e8e9dd1b2d5b1d2f042a87a4c12caaaad0487baab4127e957170dc7aab62e3aa060d556c2c24153aa154c556c5c45c371f2ad840085f75a95a1681057487ba413d215e90ef48305c2bae0bd70ac78763c3f1e0b4f0467ad2b62d9eac94ea56f7cb43aca1e970b9b822dc171e0c9f054f87e7c18be1e5f4456b22b7d6d21fcec456f95051682099f0f0d823cc2b5620170b9285694114a16a5643c77cb610021f89769682a0419621de70eeb87cdc2d6e0a7704bb82ddc3c020a49419687b5dc65a1dd9042a87a4c2aca932d0f0e85a754c4a15b6c996e79d56e29e32d842a87f5c3ccaa8d4c196c215416129d2d746a87f5b3a5b9d852a0d7b4b63f1208557b3aae5d57b9a172505ea85f5411aa1ed55de6bc4b5f2e20b0f45a08546c2de615650ec5a0a8429edf12dd38aa84b43c3ada6965a09a0cb425b085504b2821542aca16650432ad8b43f12150f0597ac1449e6ad660db16e3f55f45a08370e7b99e1c105e1d1d59127e8b610021f8972a0a2d05112aa801430285a0c6c721e1b048d8546c3a360b1b10788220c11e61cf30b7987bcc2be61e0b0ba5878ac2b561d9b0acd8762c2c5609f30f98822c419921ed10fc8821442c52092905149b91c3d0215dd0baa877dc2c1e09d7057b87bdc181e080f0ffb854842ba21e5d0aae991adc8a208a3060c87e8c19861cf90b038276c117684d0dde6c3004109216410f20856442f2217c90fe487d5c2daec3cd7cb8b27343c2dc3cd8f0ea6d351ed217e6dee6c30041092cb4d0b20879042b2217910be487f243eae16d70bc087a4d28ead4cd64e68785d119a1f890b88b63d42fcdc9cd840087e25ca828b41444aaa0050c0a168350fc8215c3c36091b0a8d82c6c14ae08830f2b823cc39e616f30af987ed43f5a1e0b0ff58766c2b361d8b04f987cc411620cc90e8e821442fce1e810aee857442aba08a30fd18330c159a0cc7056387b1c13b61ddb061d87c9c2ece0967328e75337719a1e1772a0a225550028605403a8215b719b1dd94a28aa335a2aacd90d466ee3c5e19a88cde8aa8215be19b1f890ffaa3d65be9a0a5736a1a95d56532b8955dba97fcbbe9b08550fee8313496c61fb50f2ba20c546d2d70d0a8b87a154aca0cb90b81829f4114e35ff4d2866d363c3ada690b4e8215b969bc34d0f0eada954e2a1e9348b2b69a4113aad24e1a6c7f742ea6e78d043e831f43ac60b630bb1874cc166617330fbb826f42c66e04d0597be535729a7b8afca6ea535729b08834a28a95d546d2e994d4a6c3004109208550ed185b7412a61e6704b38759c16ce09db0eed87f6c18761edb0fa38271c124e172704338289c2ff60b4705ddb45542a7eb44d06269b50d4aeab2990fc6856fd712a086f0f42832e4618e3a13057c857d411b20c610b308568c113e161d0f5682b75aad21fa905c48543b689b0cbf0fc4821543f6a098d441897c15edd2f04d041a87a147e72086f0a87967c50541f04d860082ae419721e213643781363f12e54145a0a2255500286050a9f8546c197e088338c5856fc2de6f0890ec5a0a842a1de78d840087e24109208550ba9b7834105208e5067282b942dca0cb70bc787a7c14be968d72a0a2d05112aa801430285a0d43f2159f0f0d8246c2a360b1b107882e7c2f3e1fb50479873cc2de615f305578782c3fd61d9b0acd8762c13e61f310458833243f2208510aee87a042aba15d10e8e859bc11461df7054287e8c198608f90b038781de81a0906cb46c20bc3d26f66568aaaea330d1b15fb50d28aeab751b) (ReplayFast.packedGroup 6 0x1d650b4b87cdc3b1e169f042f87a4c2f5aef3d4cbe69df7b5ba1e9356e2a0df4110617ad45be8753c15be906d051f62df7b5ba0c854936b87750a7a8d7d0fcb8247573b9837ded6e832142f5a926d72beb87750a7af57d46bef74f57839f57ded6e8555c3f2e4e27401e795f612ae1d4f056fb59b30afb08496d6e82f25ceda0836ccbec212410aa175304728339415ca16e504cb832dc3d3e155f0a99877dc2acac53d0f0ea91f411060c85723e820bd9002091d042ab6b742b3e238113dc87c9c114e1f730579827cc5c4a09db0eed823cc2de615f305578581c2e0e1e0b0ecd8756c16360c630431b158419861e230b3782a1411f209050fc887b442e61e47d8aa1905fb48fb08556d6eb66f4189a0c8548b2824742b3ef4bd52de82abd112a082f0f42ae8259f7afc5169c8bbdc4783edadd52e4859bd16320a7555de73ef7b5bab2996f52b198516320a75055a85435726a161f7c9a87bbc3e4acbbd0b37aaef70d1a316ee5dec2be42e2ab81951de85d543bcaec61418c68ef62fbadadd04e1879f5d8c234270aee827f51d321e5d1c69823cd2e321e510fb5856341299a5bde72cbe6f5112a082efcdec77655932cac8ecdec2e7d137a159f06428247522c989bd8ffaafaf4105e17110642b6b75037abc196186606f7b5ba970961866faf63f1208556d6e87764110af4bd5a5e831250c0ad4ad0bcf89ee46656a4650fb9853cc15e609f317128551c11e61cf30b79857cc155e1ddb0f058766c2c161d5b058d8781c18c6c5610661859bde5c20a850fc8823e3e97b1d616a566d2f610aadadd4302b52b42f3e27b91995a91943ee60af31712bafa4128e08f30b7982abc3da209db04058782c3b361d8b05838218db4221e23140c859bbde7b0b09439e82215ae7a178f0b4fa8cf3ae7be73d4a2865cf69dfe0cc6f39ec78d4109e1d1d711e61cf7b5bac33d699e878d4172e1eb7042785a7c2dbe0bdf6a9e830bba67b953d0bc7874758a79a33d8e8ea4593867b803d0b8ebdf742d3ec53cee9ef6b743c6a0b970f5b8213c2d3e16df05efb54f7212ae23cca9ec7475f27a0c855b52714f6190a9164c29ec7f9d9b89f93d8400a78f411020c910af38765c2aae0cd70fcb83215b5ba813d0b0ba40f5bdd2adc4c09ec7765b5ba1e93481eb7f133c7b08010fc4b70f43bb20885538ab88f5247a16b104d887b5c2b4a9431064585a2c11e616f30ef58786c1336095b060d85e6c65a2f8d0c91ec7a4d0ac9e23ded6e82e5c156e1eb70b6f82f7d6449dc3ded6eb50f43c6a0b970f5b85b7c17bed3c50617750f6190aa715501ea60f43bce1e177cb887a4d207ae8e4cc1ec2155b5bae03d4752832c414ee0b7704b2b41a3207b1d614936780f63faea524d01ec215c2b6ead24c01ec7fd5ffbbb5dd048eb5f75efbaf5dd0e7b830bc3a1ecd24fbeec2ba4109eda68ebeec2215b7ba0ae9040b8775c171e084f5030853dbb7bbdadd59ee878d4172e1eb70b6f82f7d3b89b3dd840085f75b5baa6250f74827a42bd21de90ff38305c2bae0bd70ac787e3d1bbb0b4f5a567d7763bb2a5dcdaeec753c15be424b60368283b4bbbe1dd5cee85c742fceaedcdceec5f75b5babedd0f1a85cf42b2e0b97055b87adc2dbe0bdf784a78776152e08b7054f87e7c190a8b70df6ec2005ddba1f016d347bb779b8ada68d76ec2155b5ba171d05f38543c2fee08f705fb857dc13ae160f04b28321506d1dadd8fee85d4c177a17bd0fde82d0c2e861f43046187ccc116617570fab825dc2aee08cf062f8577c3b7e0a7f045e87af43c6617ad064285da50cd21e3f0f49a514410aa1e0f0ab285a75da5a1d61586e89ee46656821cd86ec54bc2a86bc9d26fd831356532b55d0f0d8246c2a360b1b0479873cc2de615f30f0587fac2c16082b0b6d8762c3d961d5b04f9a8e743f1208550bee82d4c17461dc304e185b0c2f5e16b90be98d09c3d0a17fd0efeac28411de33c30b8f822542ce61f5d73f4833236abb17dd70ae87fac10360a1b0479873cc3de6156b04758742c3f36178d49ce8770c138616c30f9e85ff5cf39e15dc62e87dcc29e60af30479873cc2de615ab0fb58766c105616db0ec587b2c16d61d5b0bc6a4e743f1208550bee82d4c17461dc304e185b0c2f5e16b90be987cf43d0a17fd46eaac2843fde08ef19e185c7c112a1f253f5985d543eba71acc62ec200410aa17dd7dce8770c138616c30bd787cf43d0a17fd46ea87fbdbf3a1e0b0485823cc39e6156b7bb48212c18d608eb0bc6879442bca25c31f2877e761002e79d047985fcc3f1615dd1c69bdac43ca215e56e0c79e763f120a0b7bb492e4d2fd1fb9dd1ce8782c12160b0b0479873cc2be6156b04758216c2f1a939da5bda3324684da39d8beeb1a743f464b7b1a13875f412fa157d78ce823cc2e161e2b0fb58e3dd6e12ac9947e485ebc11de39e319e1a37542e3e1fef0f92855143bcaddc8f8cec7e2416a6098b0535855ac3dd61deb04cdb2f442f1a0c6d564ca3f2411de39e304518cf0c10e617b30b8fb8fa594d217ece34ec20043f121d9b05cd823cc39e6098b0525855ac11d6178d6ea087a043a420b210b98879441992f75548b06f277043ae49d624e8786c2a3608f30b798766c3ab60863550e8318bc93bf96140b0a4043893b08010fc482155ba3a08f304c58292c2ad6095b056db8c745ccad5e94ec8b2b242f1a0b9b0fcd85ebc39e61ef30f42823ac2f568dd50ff7a972411de33c30b8f87c95963add410f40874842fe2173174e887945eeaa0cc8e58ec2d4daac209c30be98544c2aba3fa6f18ee40443e7e09cd5ac48cad5eb12a11cee8ec782c2e161e4b0f158766c18b608630631aa8742ab61d5b0bad873cc2de615f30595828ac2a36178b608ea40443e7e09cd0f91ad624656a39e3508ecb57454f9c11d8fc4821542fba1dc304e185b0c2f5ea6b10b71898c4a6221f3d0f42823bd96c20c0346ea8cf0c3fde171f52848579594d224e2d50ec2d4d443a091b0e798c45dadd209c3203485f4b443bd5611afaa4043043ba45169c8b5ba3783b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1ee904f4857a43bd21fe70aeb82f5c2b1e1d4f46ee6d10f24da1d616c2187a4c2b2e0ab7064f82b7dde7a0bf6ec21c7a4dbf0688436021b95f524d98843ed6e8335c17ce1f974936ab7142fc21616e021ffe0c3cbeb8fcffc1e080c16eebc82efc1c32c42bce08b70b3bbbcf413ad8f838584bee0c2bce0bd70f5b859dc3eee0c850bb4aa20bf70708550fee85d4c3d2615656f418758c16c60b33066b82ddc2d9e1e5f05ef87efc190a08550bb485eb524daf8e50eb087874b72ec1830eec89ee46656d4fd418187dcc15e609f3045285a9411e616f30af98227c67221d9b0ead82c6d8ac21cef04ca8b19b83070b2f6d7e8550dfc4a5386ef41c32151d061d4f0bb485eb509f98e83ee41b1a0d550617690bd6a49b43ac2e57ce341f520c2ed217ad4936820443ac286fd0eaf6aa0e2f5a1f895e4187d242ed2926d0eb0a1bf525fa1f970b0ba120db4d1bc838bb4bd20bb9071e9d0aab85b7c190a17690bd6bd20fa95a1d615c7e7520fb5ba1597055b8327c15bef882c241c7875b1f9f883f84a830bb71070bad401e7620fe1068303063faa20e2f5ad4ad0eb0b13f3e1070c010424821542b221d9105c885e442f5a8605444ab52b43cae0a57199589ee43f5a1f730579827cc5c4a08f30b79857cc2a2e1d9b0ead82c6c10c60c6362b08788c19860b1705429e2d489521fb5058aa5cf415998303842a87f7416a617536d6e87a4d440617ad4302a22550406a7156a5685a743ac2841d199589ee43ac60b630bb187ddc137a15bf065fbdba522f21f730a7982bcc13e65b970437823cc39e616f30af98766c3d561d5b058d8218d8ac21e230e7782a149f0e78b50476aa94550621f53225487b6c162afbe904ed879743aba1ebb0f4a85b14dea9a203842a855950407dadd0bd6a9c55a95aef3d0eb08543d0839cc03860087f743a820ae905f485fa43fd20817050b8775c2fae0b8f042787d3c139e1d810b5ebfff4161ee1d1196882c6c2be609f30bd689ee524d9fffd8eecb1bf43feaf971042ab1ff43e1e1e856d6e85eb524dab6a50eb087875cbf9c7fd842a85eb524dab6a50eb0878752bfa083559fe853dc3e3a873cd9fec2c25b5ba1e930aa1822e42ff61fdb0edd85e243f62db551887b77d41152168f0f27b39655932b450cafef6b75cbfb0b390afd877ec17f617fb0ffd8276c3bb617db0fed830ec2f7616470bb385cec3c0e17870fd38311c3b761d670ba385475de7a15431e30853dc7d8e1d531f5f85e241712dadd4818afc938dfbc669052761bf7b5ba1ff556e2b4613b5fbbcfd797eb19a410ae153f0b1fa5c53e5fb159f467e82eb54cd192fd8442b0bf5f9fa1f96e17ee73f42b6efcfd85d6b5c5379fb0b5f05d6a9c5339fbccfd68688567da9f9ccfdea7ea33f62b3e0bad61b4a65f3a9fb17ad68e88215c2a7ec4fd8f49ae3f309fb1fe70ac7b371371fbdadd6fbe763f61092dadd0eeca7df419621dc90af382f5c116e1eb70b3b87a4c2f5aef3d42be82c15befbbc1d6a5667df74efa) (ReplayFast.packedGroup 4 0x32142ed217ad6de1acf0c3aca16970f9b8763c2f1e169f042f8257c3d26997cede1ecf0c3aca16970f9b8763c2d3e085f4a286cf0f8786174f0f67832142ed2cc02e1e1c30041092c143052087904192215910ec882e443f921de7060b87a5c172e1d57056b85b5c2f0209c9064285da42f5a926d0eb0b470c10aeffdd11aaa850ba3871ff570a185f9c10aadadd0f49855942d3a9cc30eec8ccac4f729be94302b620c3ee60af304f98b89414ae1e570b52823cc2de615f30a8ba450c3e2e1d9b0ead82c6c47020c150631b15843e4e0cc3058b8276c150a1607047c6730e3c2e6f8754a18295dd28608ed042a85f743fbadadd39d8a3d653686ac990a8b87a154aca0cb97061829f413fa1f591a1382c5c2afab718f061c7f742ea6dadd0f938229c194e09db0eed85f6c3cce16fb0b838239c78c21d530aa98778c16060cb37068879cc2ae609050aec66d0e10aa1fdd0ed1b6b75dee2cac969c88545d4b921e8552b282c5c197225670fac829f43e4e08a706538276c3bb617db0b0385e9c3cce0cbb04738742478c20b890ea9857543bc6bea4f4a1eca64783da9438626a450c3cae095d4844a05842bb99143ed6ebbd93c2870b0949216850f25fadafce0a1f390c3b2e1f8f054f87b7c2fbe0c850bd6a9c539c8717dd05a9b6b7554861d3d059e8298c2ba608d7064285da42f5a926d0eb087a4d7839aa43c7c1832142f5a17695c41b890d688592438e8ebe4f3c48708010beeb6b742d02))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 36 (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 4 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.scStep1C 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 84, 87, 92, 97, 106, 113, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h84, h87, h92, h97, h106, h113, h128, h144, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b64 b72 b106 b124
