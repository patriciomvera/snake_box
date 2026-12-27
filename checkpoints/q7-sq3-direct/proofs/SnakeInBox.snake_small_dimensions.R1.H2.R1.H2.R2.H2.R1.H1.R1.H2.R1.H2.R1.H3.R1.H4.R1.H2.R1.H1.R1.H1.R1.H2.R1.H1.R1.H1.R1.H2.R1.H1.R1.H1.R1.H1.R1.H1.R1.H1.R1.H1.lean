import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112711552835717) (.fork (leaf 1171471) (leaf 17043571204103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 88520417976457) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118209782161559) (.fork (leaf 122712686017380005652349062) (leaf 122713866717090412655427718)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361547) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833158153) (leaf 57728185999397)))) (.fork (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 61027123585067)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 96218744414351)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424767508503) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 135801968418983)))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 12953526433) (leaf 12953460897))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 56630151012359) (leaf 127007083520135)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119311039013063)))) (.fork (.fork (leaf 128107132035271) (leaf 119310502125705)) (.fork (leaf 119311039013061) (.fork (leaf 128107668971721) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 121510062301381) (leaf 130306155323589)) (.fork (leaf 130306155323533) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 1695823))) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61028197556239)))))) (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 61028197523471)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945543) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858284177))) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 1744981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134704470319301)) (.fork (leaf 134704738771093) (.fork (leaf 1761367) (leaf 52232641470535)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65426781003799))) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602720521998090390)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 142661511833270045606740120) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772475619))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230478)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4227345) (leaf 4292881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227385) (.fork (leaf 4276537) (leaf 4325689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424101)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4522457)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4456935) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201030680))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 1925235)) (.fork (leaf 37716295688) (.fork (leaf 39193231434) (leaf 39595999320))))) (.fork (.fork (.fork (leaf 39730249820) (leaf 39864483934)) (.fork (leaf 39998783592) (.fork (leaf 40133034092) (leaf 40267268206)))) (.fork (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599)))))) (.fork (.fork (.fork (.fork (leaf 5456529) (leaf 5538459)) (.fork (leaf 5620389) (.fork (leaf 5702319) (leaf 5784249)))) (.fork (.fork (leaf 5866179) (.fork (leaf 48189956681) (leaf 5948109))) (.fork (leaf 5964495) (.fork (leaf 6030039) (leaf 6046425))))) (.fork (.fork (.fork (leaf 50203468367) (leaf 50337702479)) (.fork (leaf 51008873041) (.fork (leaf 51143107153) (leaf 51814277715)))) (.fork (.fork (leaf 51948511827) (.fork (leaf 52619682389) (leaf 6349397))) (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2c8d22a1c0ea0076c03c703c7c1f0c07c803e6165250a22051205130289c0a28056602b002b180ac805baa4e5592f2c8d22a1c0ea0075203b601e381e3e0f8603e401f300b74593a079fa333a967d6469150e075003b601e381e3e0f8603e401f307c028c57abf154782c8d22a1c0ea00752076d81e381e3e0f8703e401f301f3404c22a1e21e0116ec0b7707c721f150bb4044a7d0f040145f5b6371131e099703a401d281d8c0764078f01e441e5c0f2f079b95f3cae5a897f026001304098405610563875ad1df486a84354a1aa91aae8d27034a834b80d3206e206ef81b700dd80a862c78a1128089257280f1358ea42dc82ddc1e4cd29c03c4a748a047d38200f1285192c71a189456e458e21e4d3df288852fbc2046a16f8888487946378bdf28200a24ddb1588410020881130113e0450025601d140e92075103aa03ad81d7c0ebf040f02538af9e58b9442f962fd08940896074723a5d09840a772ba1d664875722ddca8783a8e2ab6a112474bc33380b74543c2b0283a39150c58ad42ed162bd09d54b6ea8f052ea1d2f566faced58a943b803e9abaa42fa919bcd86645fb817f00c9c0c9e064f819400ce80675075d81de41dec0fc72c38961ed098405650eb5a3c390d5086a943552349c0d2a0d2e036b01a58b10a885f2c3f8cb0908940fb745bbba5b866702a18acfa0fb742f482c185cf43c396584844a03160fb782dd0db5152ac0fb76b5601e9918ae573c42251396c787551e00a2205120513815980ac80f5f43d335ab0ad460542a10958282c2ea289c0acc57cf6bb001dd81f8c57610fb305ba2aba95d80b074584d43ac81dd00eec07d007e301f6521da87846b5601b61a8863d1e126cd84a44a3d5f68667160b4b08a876e03e0d82eaafb23b5c1f2e0eff43e235ab01e7cbdc7453b8349c1b0e9a7208008bea6a3c02068099004c9026503a3c0ec40ec7078d81e56a9c558143c0c11c00e880eda03bb158143b0c1005126e84902bfb211c008e8047504ab81d101d8e0eda076f81dd81dee57cf2a3c02638b00685b905bb02ddc1dce8772422502a180bb4092e4380a381d0e0886f2037b037bc1ccc07400392039fdfc9550f0199c0a862bfd95ff4a1661dca0bb45642ae85085f0225011240ee4bb1b0ecd0cdf466702a18afd0867c03af01de81e6c0f9703eb03f18af9e05ba2a1e530e823402638af9c8bb703ad01dd40f2c0f8f03e895f3cafa884ea2beb22dd816ee07da42250176aba0550f0ae8559be0f48d4406b5602ddca87959da0acd5c96aeaa57932bb1a2ddcaf8a85662b92a1e540fa15e7208008bea6a3c15e99099204ca074781d881e36079502020203caca88788595e015843ad68519035421aa51a4e0695069b81b200d7008771a6d0eb550c4a551a0896078aabcc15e881e7c0f47910909366bce15e79128f42cea8f046bfa8830936466f2177017755d5ea8f00ea603b701f040fa150fa17d4d47802750289caedc84c0026081584158e0565195c15e0517f40ea603e081f40a82a8b77a879040045f535dc4aeec84c8026483a3c0ec40f1b04edab6d4eb5d5dd1aede1d5a0b745414627387c483ca81f6516ef139eaeba575f020035da5102d599eacbe07c407cd81dc40b745478a1b730452b0987a2ab560f4785bbd57683c922ddeb2a41e540fa00fc62baa81f6516ef5286a412b2c30be3044aacfb0adf075383b780f2007c203e903eb8ae8c84c202b301e09a732d66645bb5744ab92816ea9b141769becc315eb9dc1128150d597aa8f00fa607ddafa1c3c2d51e286c410019354c9ba24e3126a01a5c0495424a2277913be8dd7041b010a09362206e131e0748076303c780f235c9a1e4c862c813305baa579040145f5a14440a240a27028a01580158c05642b81a263c132e04cc04cd01d200e940ec603b203c780f220f2f03c4a3c59826a5708079322ddcaada85418885058c044b013c90a8205baabf50401449bb5b9d104c0470023a011d408ec04aa03a203b1c1db40edf077b81d991d9ed6e8444b015080c64499b2b21326581dac85da03b4b3cfc3b0d59fc3b9424d919bcd4782b6721518151c0e9f03a883b5c1e3607c103e103e3c1f2e049e0250019c81e7cd6ac03e222ddc0a843ccb2ab6a12420a2d5b310b7557dead928ea602dd55fd8200a24dda8f056b4420881130113e045003a283afc1d2e8e9a42a115ad5112c528a42dc811b91bee92ac4bf7567f1d5d56a4475381d680ebc0e9643a635ab00a855aaea8f156c2a8f0075645bb954dd69b43ccb0224d082ab512217ea87d51e0199c569642a102a186964076507a701e84ac088b77286c07a2ab49a1de80b754a2a08028beb6b42a2b9c0ae80ede07d301e85ad0c8632293003e7d16ed4a2aacfe1f3aa8f0567e43ba81e91a0fe561345bbd28aab3d351e00b18507f9e7b5678244207a2aa3c1221284355998acc64884075701f700fb40ccea74d0a272b36359803e2c16e8aab20eae03ab01dc695fd59803ab41f3916ef4e660b7558160f8a8b77246fd5f885bbd10f85bbd55982c61595cacb405baacb1547803bb4cfdab2a5652aa3c03b7c0fa33cf61d1e0f1ba0e5564f43b32289eb24551e09e7a875a03ba83e3c0f488a27a5b7047003a203b1c1db40edf03bb52db849ba13a8ac6a847004ab01d101d8e0eda03bb033380b745605028cd609ab1622a1c0ea0076c03c703e180f900cce02dd55f8aa3c03338a0fe04682b09a2ddcaaec84902a9b024d919bcd4782b0b215100a8a0546054703a7c1dae0f1b03e083e3e49ad57dca9408ea6ab8f547803ed13f580eac07d903e203e6c0a3248de42895086849bb51e012ae54440ecd04902b00157f4abf48f1fabf155766ab203e1aafc42b7c0f220f86ab8f55f6694552bca94552d28747d0728200351e0abb08816022601d101d4e075a03af01d190eacd5e84513956c074b551e0abc60e96444b124c683fc13a814ee547806671436110be1dfc05f3a17d1178e05ea690155c242750289ca73255c72ae421d8114ee413b435221a991a4e0d2e06db01ba81b8f3822199d4b6ea8f0075403b703b7c0fa3510aa8f055b9456f81d500edc0edf03e881f58a16a1e82a8f055ae6945211c00e8a0ede03bd01d950ee288960667507f8200b4e64aaf0d5a4420801d141d2e854206670225a984d51e0aaf2d59d423801dd40ef4054290af52bd5fb5233380a8406320200a24dd112c051929ab211d008ea04762ac6a29d8932c1da6ab14af032414c8bfa4cb01da5aaf60ecf466f223d85c8249bb64c907999090a3dc0433802f1c68e91d7e933649921dad0765a3f90eae03b8d24282c6556d8261015980e8c078203be03bfc0f080efaa87955362ab095590aa6e07a003c401d941d2c0f3ea1d9098f078f01e46859c289caab2898f03a403b181e3c079124e80efa820022fa9a8f05545456f815c00ae20572057302fe81d4c075403b703b7c0f8207d103eb01014081005faa1dd040045f5351e0a21e84c80264813281d1e074903b103b1c1e36079003cb50648275553483ca81f42a50d51e00a32551e474f81d441dae0eda078d81f040f840f8f07cb83bfd99a8c6bf6904a14100a8405641ed0153f079965f5e0800d51842050205a859d51e05fc54206a8f050722859a2b7c0ea8076e076f81f440fad42d6a924858c05bb9540ca9f8898f03a403b181e3c0791079703cde94542a1c0ea0076c03c703e180f9007cca515549f422001114089254e62a7a23eb81f8f537ea9da8adf075383b780f2007c203e95214aa6fa2edc0eb4077503cb03e3c0fa3484a0898074503a481d440ea80eb6075f528aaa559535908e00744076383b681dbe0776077b52128200a10510de286f446f721bc80dea0def070d8389c1c740e0e03a081cd43b6254a405f5233797606547802a10a4742fdc54b3478d81f041dfe87a96904aea6056e487b246db2349c0d4924ca878a04006a3c141c8a16a840c209dacdfa904c19380ebc077a079b03e5c0fac0fc6a423079503e801f88658d482665914826a8f007a103d001e201e9c0765074b03d1c1d2e07a603b301e901e7d43b674ba548303d081e800f100789079f81d941d2c0f4703d123a5c1e7c044a02dd5212844b07dbc4c0e075603ec81f141d5c07c403b881e480b75490a17d68cdf43010301819f6067e03ae03ae81dde077803cc01f241f4e07e003f2816e8a8cc8566a515543c285983ed9199c54595fb521894a8b88896203d07a5a96da150809d54ca20f0c8a8602ed0f6b5131c044a1f00a2cf80c4a52db4275014647ef0185d14b5a13d54c9c8c8e026d036b9a6227d2e7be899061a5cf73a0fad441690f3237a0fb4b169a36505ba2882a100117d4897f026001304098405610563950510ae0057102b902b980ea8076e076f83e180fa20fa703eb01014081005fa03c0a40151a4e06c82a0d03338a83607a0683f950587cdc13aaa0cc217c874c3338150c541568480b1fa9fc0f9ba9fb213a8a81e540e43b6540883bad408aa04a3afc0ef40ef71ef18f0faa00075ad0d5086aa4693834b80dc406dc0e9141e9823801d141dde0760466702a18a7ee858c02254e88a8878771a9f4211c00e8a076c03ba83bbc0ef4076543b021504089248792455b237c3b8c75ad0d5086a943552355d1a4e0695069701a640dc40ddf036e01bb0a7a48f3f43c02150408921e7743128adc88de2c51aa78e8eb7077701f840fc8078543d221124199c507f285987daa85994e85608a0401449ba3338150c53b529d8a11d008ea077803b321dc9125c8632028c81769aaec3d390fb8863224ebb1158200a24dda74e889f022803ae8103c094e075734bac74bd275e9d243ed891bc1e8a7b643de3683fd39a874701d841e1e0786077da3c190a8531fe91bcf78e08028beb456f82b9c0ae80755076f01dc01f0e0fa603ea03ebca6c4897f026102b1c0aca1d6b43c121aa10d548d574693834b80d320d76037101b700dd84e0803d0a11240a8250b303e72c0380c64410158c7a1c890e488725437901bd81bde07400703839f80e2017ee024d219b93a1c88ee0653b469866714d6da428c9d0288781e0908941f3aa5b684ea02a1142cc7ed4840145f5a1894a6508ae702ba03e980fa80faf030081f390a3253476414949807cfd4af5601c0b9604c7016690e448e47439221c950de406f5037b037bc0e0a0e7703a0037e81c0e0e7e038805fb80932849a427aa336d20c885320333216f80d1249161f3f0937692134334a41085da298fa1f840fc8094f9451530a459f120b0a61c50b5428c8263828702653427aaa5a976788dae426d0349c1bbc34ab78310beb466fa1948194d44aa622b24320802893742088227c08a004ac075d03afc103c094e07572fdc0a5d8bf6a428c920a40eb085be02372408991fe099b0f332c8718f7288f6053b01530195e14821d1c85da028c8263816fe08db5efa037dd0df88dfa4811212690de40de7037a837f80e7cdf1e7c02cdc1285983a5c1e9c07a103d281d980f49436e0ea452cf268a0f3f827501508a16607c5431902258a19a07805f00ac519167c482c133632ea87b800a2fa35f077203e7520b83c152088200a2fad132e04cc03a501d901e3e0f2f294914a4d09d450b3079321464a540bf6a43128279d1c368e1e437901bd40e0a0dfa0ed88333890521a5d0f290efa42a082638a534063202ed408d82df01e5151eca66c641612ea87b81110a9a281e2610be528b03c4b2740751c0efa42250f26a859a6078200a2fad0a22051205130289c0a280560056301590a4e489970266026680e940764078f83cbc1e2c8789609a949cda1d8981e0a8413ca08028beb68ff14878a4bc8ae702ba01d540ee00f8707d301e850f04d0ec03e7218c8a4c049901f3f05be1a5d0599849ba337da46052454547815241db607ca07cd03cfd0f54d0ec03e2a150808028632125b2f39c51b88464070da1bc80de20414426a186fa8fe343b0a48348220ee5482e080089364f15879999e1e0dae46d7ad3991a4e0695035401ab0094c85e4023c82599586ead5208028937444f811401d740ebf074ba3a391d34d0ec0757304b515b4063212fd811b90b7c49900eb1085f290214850a4248e9747472225878ee8eae4324d20983d0b43b0fb7d47f1a410bc774324948243ea2089607db01f728dbc16322ff43c3c0ec2078603c2d0b5879fa1e01112c3c7743e2a19262ff41240a1d947e21e9c07a503b301e92876c1005608a51f0420883afc1d5c8e9744c7412d866702a18a3be51e428f3946e51e9c87dc4319513287d301e85a3c01f3a126e895703b321dc90c6546561db60f8707cd01005126e8beb466fa1918199c0a8628dca2a3c0a9207ca033c81f151e7e87aa42ed018c8131c3e87146e292d979ce4788024d2386d0e1c846403790379c4c0c86f10737817f80828863e3b2151b607db01f6a882d46c8a32ad105431907a583f08d19c95f61e9208028937466fa2a3c0a920edb07c381f281f3407c5479fa1ea90a82098e23c40a3711c3686f20378892d90bb40464024d210511076083f4c05040145f5a2a18a264516c4573815d00ee007d4030081e850f9cb00e1526a1669131c37d945cb014a40e4487244392a1bc80dec0def073b81d001c0e0e7e038805fb8093284f5466da241809b40cbe0333217a414b6868993450401449bb458508e8047503bc01d990ee4898e02ed0f7d04974100517d68cdf6882a319818ce063505ff83ed90f4a8f5e4f75817684a80268f44c703df9287007de44cd8269c09a804f5533421ee109b404e206d7236bd08289dab469381a540de28906035d01af01aee06f2052da1c041cf40cbe024d2336911dc0ca78ec50beb466fa301c194c0ef707a721f710bb497de199c0a862886934501e9cd0b303ee217680c640cda5b77039e91cfe86f206f781bc40e0a07041a8481f017c029e6646d72349c1bbc31155a55c91682c6018b22ff4217ca20cbb1b1bcca1f710c4a05da656350b362cf040045f5342d4a1da857002b8815c815cc04050204017e80f408a27287703e6da1e0853c062b924503cccccd21b5d50d842254de3a84f0cdea875a163249b54371144e056403d123338a1b0885f19d8af1dd5c821e2b17062d3981aae9e455bff0cce2869943609a281e8a9e7a8a6e02a002a1814fd3e7a10be50b603d12f8050c4a50b957788b9043c561e6657ec91ea01b5c8daf469381a540d500d5a036601b440daa06ea03560363c0dc00ddb9e1b0efb580682a19a2053705bccc13a8a11f42ca0b19220e199c054228552163090aed07f444b933443c0c100117d48cde646f215c00ae20572057301014081005fa07cdb424078f686c843652349c1a5c06ea036c0371c17ce85f4464da32690d187c460c4affca0a22051202b2033380a84507d283f94214a0e850840f590f565a6d0f32c74d243b3283f4ff482c64cd9a2000937842f941d96592bc77444b0192480e43e6ea0e6858c197a44e797241f4d820022fa91034098f0264013240994074903b103b1c0f1c079003cb01e601e6c04040407817e09faa078868142217c5e065055282b01df178eecfec9faf04906579095b195e21100088a32a964668f1dd6f988de6437a23c6918fc0de7037a82ad81d0e07410bf704afd19bc8cdf46d7236bd0db08d27034a834b80d3c06a806b781af00d9806d1036a81ba81aee069c035301b287b3c85e80346019d90d004d0619ff0cce02a113f590b18492803be224d908d0051904c71402c3ccc8dae436c2349c1a5c06a8036601b440d3806ca0253221dca0182b11059d1180908c53ff60c4b0dd2126c849c0f33236b90db08d27069701a780d9806d1034e01b2810ee05e49ff93ab60f1505e90583016410aec0b3a16dfa2d99190e231a0c8c0bde046f2236d47e6045a05bf298021ab424d91b5c8daf436c2349c0d2a0d2e034f01aa01ade06bc036601b440daa06ea06bb81a700d4c06ca025322f59ecf4f6856ffd33643c9413a8144e05ba27d581df19f688a6e02b1014e00a740f1a478bafae40f24862c1bc89239019bcb06617818326d9f768dae469381ba8939219da126c8be742fa2dbe186063f66425889f6a6912315c150c062c03c933cf510be3b4b5ffa06b1a029829dc0f24cd22462b93e8d10be3b4576974e8842a0029f81e2ec9921e354f9303c203bed505c0eff03b001e040e8c0a2702dd0f792049424d919bccf8727c0217701774075903ba01f400fc40f474513ccf1874f83b5c0f820f96079f2289c9a189a7208008bea67b8a15c00ae20ae6075301db8080a040807b3a1ef190cc86a4668106a5a7a22289c17d48cde67b3a3278193e0650075d81de6739d3d6c9e8c8e9b474f321990d4886a64693834b80dd406d802dd303e8200224d919bc847102390239811ce0768609da1da90d4886a5469381a540daa06ea06bb89a540cec85ea033085d0a6820748a04943a580eca07a6079da1e7990cc85ba5c830400667e93a200f400788074b01d941e7c07a6277dac035098405ba1720878ac84384ac917ec91ea03ccc8dae46d7a349c0d2a06a806ad01b300da206d5037501ab01b1e06e006ed93c350ac00ac602b20b8319e1e460142f2011e412ccc9bb420b337985eb01216748c10017ed4c82b059d11ec58e6685e9179702f1c090a260f651828a1d08f40562055f0206d92f4b3ba9dec84c202b303bed0b74f78e9d284ea7275e214440a240560056303ce97d0a0f4664c803bed131c421c05e3079995fb2410802f4836b91b5e8d27034a834980da20dde06cf8376c950e4ec2064b33b410e028e06437901bd40de20dfa9d99049a424ca23b8120d28c20800840165f80206d108c0b0f020a216d908b408be11b70bea466f219000c840bfb610886769f4283d199d50421c1f0133a743cccafd92416036b9860640c74693831bc191c069e036881b540dd44aaf4c1f48297ed50564055f879995fb20dae469381ba81bbc4e97274e0efba5128f469f42902701e8ca96b42f4ca879fb5320a47d0a3d1a0b720b761ee78f4686d721b6169cc8d270697035680d3806a6247849bb85f523379144e4e3c45fb817f0193c0c9f0328019d41d760779272fa16e416ec0fbe5ee7a17681e1c84c2053b8e9f09cd28bd614bfa1b550dac8d27034a81a900d28e9ae2158847902f2017191b4e86d4469381a541a4c06a5939f4e5942ed03c3909840a7719be4e57a72a8fa147df4e9f069ba42b29c8036d443128d5bc9c9c0f0e5d4015fb8200334840f728bc602fa2d4dc1b5c8daf469381a540daa06d402e3223e93ba475ad0d508d2706d7113a85f5216e809f24dc02703a25fc09844e2843e083bfd0bb43e870e7ea1f190c280bc602f48cdf50be28c6f74c30400670a13885102c07465f4393864757d38690edc07816485875ad7d0e26761f3d4e1866fa913aa70aaf78d7d0e3b9a7d0a3c1e0bb42fcd17e601e04657cc21c03552355d1a5c0699036e01bb03a4479de0800893666e5137689be6840c0238811c811ce04a126fbabf3556a88bc605e391ec63d7cbf643a44fa021b5ccd057be3040066f7220585fb21d227ed3040045f5334510ae0057102b902b98080a040826f12176880821e069bc03e851f3d0b3e19bea18e493988d2706d72668874f83b5c0f82269c46c3a1b191a4e0d2f06db0f71c0dc81d22077fa17687d0e13080f8d0a77029c014e89a1e4d182689934511dfecdad0f65408c3a45040045f522068099004c904cb03a3c0ec40f1b02020203c0bf00bf62695936b114ee053a03be23c5d0bb534869aaacd224234123fc8e282ef11720824d919bc9e6663d4036b91b5e8d27034a81aa01ab406cc036881b540dcc06ea06ef034ec0d5806c1037001b941bb64d720253324e017ac048524dda23d89aea0676433102f1c77feb4dd42e11245816744d7a455f025d80d0c8c8e0b6b0cde4567212f10d0805b10c990cde4338015614a1433790bc8047915aa335a90ce04d66063ba95a866f219d90a9c491693a70cde4338017a89aba0ace454b8196466f88b9b4cef0cde455f0346814764102432621964168c17220ef885da269083c5d9a460cde4f332fe981b5c8daf469381a540d5006ea06ef035dc9a648abe02a602a5c3c740676533ba32f80cc2191b078d2b22c6f4617ee066da39e90de4070514b438b1849b23379159c851e451da32bc08f903120984098602b2875ad0d508d27069b8357d344418946f22276e6538b71c083aa39990e6886f2037a81c041c1cca765f980746474f2dc9c74dcf791f00c1d810ed0876a57e6b72783c0a3d9d7d721ef21b0e86c54693834b81b6c1d2293550cc70d2114e83a450dba603b4865869381a540da83b5a036ac037849b233790bb80bba03ac81dd00f2a07d003f103d1d144e05ba99dd49d642f92746ce915338d0984078442ed017c599ce3e871f750dae4693836d83a44746a21da8dae4693836d87b8e1d2203c2217687d0e1d1a1f7504ea02a1018c895f64757999548e1428907a98693c9cc820022fa990ae857103b701014960e799a145e0936466f32f0d0b724c7026468d574994a4ca74261132cd177405de03ca83ee921da8dae469381b4466faaf2e0637ba648200224d998e2889a044d82278128e0eaf61b704afd1b5c8d27548d4c7f64664c2a85f523379193c0c9f0328019d00cea0ebb03bc83ef9991c0f0e64660126911dc0bc602e32369d0da88d27034a81aa01b5e899e0984d3a617d48cde42ed13205193c0c9f032803aec0ef20fbe47872130a61fd31fd098531f20e8c0784077fcb068200331e508152e42126c8cde6638a1770177405de03ca92d007dd51afe59a41448144c051402b301580158c05641d4e024d919bc9db12624930e90bb80bba05dd817780f2a0fba4876a3d6d96800dae46d7aa3711a4e0695070da387d0da206d4037901bd81cfc36f14653817115e5c0af674c90bea466f23278193e0650075d81de41f7ccb690787257ed66f834dd06d72aecc85652f5c98688400420501d3192e92e42985e876203c5325d092501df297d44c0d1aae930a89850c25e0932985d8f310cde43b001e040efca8dc470da387d4bfa86f2037b032f81cfc0bc61b78a329c0bd21e6657ec836b91b5ec108069381a541bbc0ddb254381a1933c41001126e85da17e68c25d0f02077e495fb04205fb205e905e30e9a451b88dae46d7a386d1a4e06950379034981bbc0d9f037892a1c97e0081b442311001108c1005082a0af7020a22d3d08c883b609204b9d07cf03b981eb4afe20200224dd257eb4e6515ca36b9117c08470693897b80d3c095a44b788c6874f83c6c0f8207c6608781ea51eeca8dc64ba0386d1dfe86f2038c028dc178c090f15aa223b811ec49960f65093665dda12941d3e48e142890ea7096d81ea696ba4b6425ba816e808d01df025d832ead970a85121d4e4ba383a312d790a243a9c25b6077ea5d4cb85863b337d851301580158c05641d4e076c65d152db03c552e40973a0ee61d348eed115cc57ed0db08d2e0353104ec9320840045f5215c00ae4040502041242e4a741001126c8816044d0226c113c0eaf50ab22f180bd20b0e5b7f0400449b22fa99668840a040b022681136089e0757a2dd8178c3e0242f488559185cb6fe17d48cde464f0327c0ca00651075d81de40b74d5a25fc428dc4a05cafc82ed123306aba049942f4acac84bf813080acc4b2f25af277c0787477c2583424d919bc85dc05dd017780f2a07e207dd216e896804b504261077c03c242f991b5c8daf469381a540da20d9f238702cdd166c857502c10169116cc8c6f03203a6482ed017c50f088dae46d7a13081a4e069503688367c5e5c226674c9040045f532ca4965a857190f32fcc0ef70746820032ca490f2840596170bea43b1017e017ec0f2745bb08a115e060dae46d7a1b611a4e0695069701a780d500d6f035e01b300da206d50375035dc0d3806a60365036f87b3c8c5a177b4303a43ca3e7916ec15fb54a94b0483c081df243cc100117d4c87942b802b980edc0408201b3b608ed8bf93849ba337d176e0bbe05df817840eb4077503cb03e3c0fa20fc704a7812a40cf00cf62566a17680f0a84c2256ba14440a2405600563015900f5cafe2256e03eed16ed2642167c08ba02df011b90b752a820b743f6a641583eed0a3205be1d4e0e9a4452c4aa008dd4a8203c2a13080b752b220a291c3e16b64a966556b2ab8958085600563015924c84f5314cd88c6f0647036b90db29f4b5307a349c1a5e0bd7034f01b440daa0db6037501b9076eabdd60a29289e1f76ca9f028c879415de20daf63dca1a54178e0ddb1ee60ea704aa088be45850511028901eb975382fe2114b016f808dc88be459b3f6a4288814480ac00ac602b201eb98f2228dc470da1bc80de20e6624c80d21c7ddc2fa97bec0c6f1d9e2b7285fdc2fa90c8c04902500928a10a220512028a01eb98f103e87146e226380932849a47dda386d0e1cbbb60483023b816ec06f206f381ce01cde0bc603f4328c00fd48ffb02f48bf643ccc87e947e7abc0c82100dae436c21ff01a4e0d2e07fb01b300d3807f9208883fbc0fcc87f603f623f691fb687ee47ef23f7d0fe087f143f923f991fce87f447f503fad1f9c8fee43fc21fe91fee8ffa43ff23ff81ffe4a325efb031bc1fae8bfb430a0645864b2eaf47eb417a48f501e6646d72349c0daa472117baa60f85bfca22a429896e530542f180be8c8537c050936423401464131c49e742dc82dec0b7c3e0147dda993952d68dae431c831d818de0c8e06938f7004c1e869e0368836d80dd407ae430a123b13dc4a4ce424e022f8118c8846406b097f0260013040ac20ac702b3075ad0d5086a943552355d0a320d27034a834b80d3206e206ef81b700dd849d924f3a16e40b7c0fbb63789e778200a2fad210e109c020a21bc50de40e1b03910fe31209084f5459b2311e05ccd28d16ec46f1818b04c224d5274542f94100112ccc09a092b407a7ed51e4424d49217024ac33790dd422e0808905ba03210932864d42fa91b8e8d2e03588373c13be89de4335219a50c180c3759bf04c2124f06a443532353d1a4e0d2e034c836d80dd40dc793570d26434c2349c0d320dce06dd48778374c877834b3a5982191db286afa1ac91a4e0d2f06db01baa470433790d788d7a469381a541b5c0dd67f2b055a1340a13841c36a34a14cd09a7054f814954d0413da11ec2e41560d266846d7236bd0db08d27034a834b81a4c06a806ad01ab00d4c3b364200224d90bd2497a040da11e8082c41021d8809278200224d9084808470493a12f170541504131c493c5d4e125a12506ba4b459701cd509e20def0811412e97f10a3711c36870e43790379c0de20df6071701be47eee859605939256509a844360802841442710119010bc955b446da97b827428917050d25eca08b904401f3ca6685265036bd0db086950697034ec1b3e069c0353021e87994849546478ea7d675450e0260628dc498ba674835401af1557ccbd22ff41278094006728af708f6092b07464261029e88f74c8fa088821b711a5c0dd77f3324ca247f8794182100dae436c2349c1a5c069e0354035bc0d7806cc036881b540d3806a603653f41859f0ecf19bec33795c1e05f4513681b6119368d2e0340c0d99843c857820022fa915be057002b8815c815cc0fa703eb010140810062580870d7646bba349c0d2a0daf3cb70dae436c21b651a4e0d2e0697836d80dd40dcf037248778200211e809223f8310f50936466f21aa00dd40dde0f1d012998ec019da5dec3f6f431d140983e146bf8374487785bbc638a4642217c91080771246c016ea46bc1308fa6cc11817bc3f6a43128ce2116fe32a94378a1bc81cbce8ba0a72ca8252d0b1cf47072587548ed22ad098405ba244181dc40a323f6a6414922b43ec479995fb247a818cd036b91b5e8d27034a81aa00daa06ea03560363c0dc00ddb2399b1d6d1536fe7e74d234da76730519244c816e8914c48835f750b3e244183c190ee2098e206321894756c07ac644da321d21ac79999058f70291248b3e05bb031d891060771187ac0c782dd0bee90800893642f482c188bfcab7246dbac46d0d2a0472047381b585cfc2ddc91020b778bfd2b7246dba1b710d2a0d2e036901b580d5518460b1805ba90af0bea466f2ecb12220066a6436019d9197e068a05fda182464bc2fa919bc8654034082fed0c30325e11ecac1a1b6c86dc46dd2349c1a5c0699035201aa80d30b83208008936469301aa0811c206e0c64470923de22cfa429496e52ee433797c04c7f32415920b05de20bc602fa236b90db28d270697834980d3c0d46035401b440daa0db60375037780d401110033b224d917d4c3032063a31bc191c0bfb5dfbb1d805eea8aae02532e298688aedd60c73031e178c1f6e0200224d917d4aef105e3057ed3c560dae46d7afda01a4e0695035401b541b6c06ea06ef034ec0d580d9f036a0376c900c847a23908983d0c2a061606170f1dd3e96bbff020b0efdd3dd8129a08008cde440db1fec0cec85ea05f5224385eea0bfb4303295a85f5218e468ae0bfb6108a303c0a9c0a9b55590400449b22fa908e20472047391e888fb4c7b405e3057ed8f502b5446d7a1b650b8c8a76034a834bc181c06e503720983d0cb2863968af0cde43b0217688f8a329c18e782f180ed085f463d4036b97ff085c6469382bd8195e06d503750983d0cec85ea5eeb11104314018981b6c8d2706d7017d117ce85e57b83479963ab8ee6853d40f9866f236b98ed48d2705eba272853d018a00c4cc14a257e85e98ed53e165f082349c0db286ea069781b91f314369d0da88d27034a81ba81b5ec0fa10be2808449321a910d4c8d27069701ba80db0c0fa8f14f806080284f6427aa135009aa085a13110414839121c950de40def0378839980e20a6de8eba84908f0307014703a1bc80dec06f107330387d4dbc17a48ed68bc705f3236b91b5e86d9469381a541a5e06cc06db0376c0dc80b3a08880ca6d0a980caf114381a19191c7cae3ccc8bea46d72a5691a4e0c8e030301b3016747cae147ebe830a41055861970936562484a6a3ab11d5c783c33790cec864202ac34658517bccd820022fa95de21e2b238c879995fb20dae46d7a349c0d2a06a806ad01b540dd406ac06c781b500dc00ddb2399a2f58090a2f751307a181852b48bc71143b1c850ac40abe023d0d3993a3812f20800893645f523379094c85e4023c91c780cec85ea23908983d6018861517baa2a6878ee842481530bea4607830382e4433790a9c42111e002d261307c44413edcaf7445e38795dee24361d1b1c8d27034c81b68f2dcfda0f3341c890e4a86f206f781bc5fbb424d912fe04c00260813080ac20ac7044b11b258dd204a6435421aa51aac8d57469381a541a5e069906d701b880da406ce037646ea866f2ae1d191c06391080219d917aec32e2274bef60800893642388239c0ec08519237003b995f9efe768da891104314018981b6c8d2706d3836b8178c05c642f8a1955ee0c10055f9a3df40c2e81265581084f54637821684c1e8614318d46c143b0214644a800ee657e68b02118ecfa02126cbdff094d0936466f22a1c0a88054502a302a380ea20ed7078d83c780f8207c907cb03e5c093c04a0033902e588cd205192351a2dd816ee3a5003e321f110a84f3360a84469e4312818c88bfc1f128d28897f026103bfd6594414542ed050e009ea858c718b0bde2337216308bfcab7246db2349c1b0e0ace630c2217c659484491954ace210a720a760378a1bd11eec87b2437901bd40e320e3a072f039e81c1c074105db276c42fdc0cba1a7fa335d090005501bbf8ade83e222258821e0f765c1aaa8b84c3016f00a844637442f918e5112e3a5314bda3bfd0de28de6437a237b90de40de7037a837bc1c360e6e03a081cd47142b91d5c1205fb8706a07b247bb2c5390b2a0a2f095fa36b91a4e4644133e87a985f522fad1abc0d6f0c2ca17d80c0a40d84302231f80cc902de8c361f1218ad17fa8c3807c44319118b81dfeb91d5c1a83dd9145f043e0bb4329c18e781ec9145e410f1efa03dd909328a6f048302b391b0e8d27035e0295d14b484da4cf5058c22ff2adc9426036da821e408347bb225fc131c0ace429c8eff8200224d95fb284c0026091818094c84720473817a4160c2e7e08008936444d822780bd2f536126c8e9603b284a6849b3139d14dc056402b282afc0ac445eb44a3812908bde45d205f5232695fb307aa17d4c5d2064da182a21441001126cc5d04238811c811ce04a204a3102148bb045d2064d22fa95fb20bfb430c107191a4e0dae821945d2064da18e018dc3e2056653e62837130350372424d919bcc57722e0a2ee8177610ed5d32236b90db28d27069781b540dc837e01935093645f5233798af4885f1f00a2a1c0a8c0a8e03a883b681e3c07c207c781f241f2e049e0250019c88b220eff62cfaea4108740d26434c316251a4e06990371036e819368bfb42c22c2e85f523cf98af6b508469321a611a4e06990371036e819368bfb42c20b0ba2c6429dc0a72406347bb228be2be43bfd8b12b5006a11457b079f2ea4110de09d606932349c1a7406b606df81b88115c125f19373a45821f098e828b0936466f315bd773d15886dc410ed02fa22f9d126c8cde575622a1c0a8c0a8e03a883b681e3c07c207c781f241f2e049e0250019c9c50c217c8abc8a8703e43e01849b233798a908638064da1b890dc88d270697834980db23a900876915245de28546054701d441db40f1e07c7c53383e12f03a2a2a1f080fa4f8068a5a86e243722349c1a5e0d26036c8ea4021da3e0143a883b681e3c0f8f049b233790a8c0a8e03e483e5c093c04a003391043479f42fa919368c9a5137018d818dc060a22891146c7c028bb703bb03cb88a20853c2029814e00a7502da1db40f1e07c79144175208d26469381b201b5cfe5a0ea20eb67c030400449b2337989e83e0142a302a380f920f97024f012801e7c87c645178e2911a4c8d27035081b201b5c0b1f45f3b0438172e410f1f1023dd9105cfa0a126c8cde42ee02ee8177610ed46d7236bd1a4e0695036a836d80da8df86126c8cde62662177017740bbb02ef01d640be28dae46d7a1b651a4e0695069781a780daa0db6036a01b906fc68512028a01598160c2dbf5dbb8b9f849b2337988dc8a8702a2015140a8c0a8e074f81d441dae0eda078f01f081f1e07c907cb8127809400672027c912d01dfe84c288450490223ea25fc130c056620a283cf9892844a5224602fa9892e8bfb56ee1128864d436e9822c869974b10bea42c20186844c486c846cba349c0d320d2606b30b5d04ef431dc8920c49219370dbf60a406e183712e9516d3c2fa917f6b79d1ed60db685f5215e0160c0b1f436421b291b2e8d27069701a641a4c0dc706b30326d182c996288ee051804c7105101e7c8a2774af051405672361d0d8a8d270697034981b6c06ca74a342ac428881448144c0a27028a015980ac043f4623121d400ed9117e88bc0e9603b291042228510dd09200a86222101124131c44542229211c00e8911421d4e0ede88a1443821e2910a4080092bf4583017a486e8c42846d7215e81a4e14a0436601b44108e48c208028beb44cb813301334074a03b203cbc1e2c8449826d07458647442d2217910c48820078203b0c42a83a203a9e215411c01dbd10aa0e900ec622080efaa21222bb8257e8b06036c253ac58fc150888188400449b24afd160c05e906d721b611a4e0d2e069301b441b6c06a60365104ec7b60889b044f0b67a025901bc17ce85ea86e5093743c301e141e1e077e474703c1d799634da21e58e9a447e6c3fe42332d958200a24dd08c8046604ad30fd909a8168486ad3e8d21f7b7b2866f30dad0ce043e521e2c3e782860285c09e48e1e5786a1bd40d22071e5b1f43d943b643b285f52179444c285f446d721b611a4e0d2e06db01b2817f6861944c50bea61e290f310bca05f446d721b611a4e0d2e06db01b2817f6858444c543ca442fc374a1d9211c00e8a076561c843bc8200224d91136089e095fa2c180bd20dae4f338b67a1d422a1887648ec6076f01dd41dde077a1f4243238467c36285f524afd0bd20dae588d8349c17f686cc036882ce9beac2fa90ec0078603c281e081e1e0efa0783a150811743a691e658236d257e8b0602f4822f81b5cb11b069382fed0d9806d103201d238200224d90920437c6037a219808e20472049f904ed60a4ab544352217941a4e069e036601b44118c0b3a8201049021b9304ed60a48d4e42c2034bc1b2c164a257e8b06757d404b171c22f9d3c76b94a0bca06390fb885f48200224d985a8c2fd219d10d348616889a044f433e849bae9a474d408db44ad211680ab84356470dabc350de406447d250401546e2a4750c5c0630039aaf27d1bde04e262cb0400449b2337908e408e7209da1d8160a486a442c20349c0daa06ea20e3305045cfc2f180aec15fb4fb805a5854310cd90e900ec68617430d219690cbd0892432b475383b7a185c3a580ecb0c2e089807458617040144c710c8c8616875a03ae01d78863c1d3208028775077781de81d9cbab6561e8e9a4523a862e0318039990e6a86f206f781be00e120e1b072b837b875401f27793f075003b602fa986060be7588d81b6117f68d2e02c22263866f28a410bd405e6033b2ec702fa41005126e84120413011c008e8047503a201de01dee0ecf43b32150885c6844904c7024b90e028e07437901bd81ccc0e1f148e8743909aa98d219bc8761616d2d36d0d2cbc9e46970b7951bae758617d4bc7760a02b7950c322dfc0d5142bf2166a1b890dc88d27069781b660fb50b2459e6adc403200c96a1622349c1b5c0dbf209f0be785f5236d81bbc0bfb463fc14b866f308ec856a0c96463bab7110dc08d16034a836bc5f3c33790dc486e44693834bc0dd406d9033b234585f3c1001126c8bea466f3088184b48409044d81138113c08060203024ec8526423d45f523379852a0c9b464d2341c0c302b9b17f70bea60f406e285f5217d8850e8c6e064da37190dc8869506978376c0db2415184230bea466f309f819368c9a430501a280cecc20d0dd50bea466f21b891b8c8dc743722349c0d2a0d2e0697835781ade06ea035101b500d3806b1036501b640cec8d16114c02f9d0984098602bc02c7d164c85cc0330821dd09c009db43060134011f62e3a08008936466f2f80508e204720473908cc847ec2495ef8889b90dc48d270375019d91a2c44e6848c8dc74a75c240866f2326d1934863803450b6a1f0b415e210942fa919bcc23b211c8c9a85f53052866f41b891a4e0db6037502fed0cc019da845286e2469381b541b6c415705f522fed186c05e9173f0bea464da32690c720c6e030c02fed1b6c8d2783c941d82105215e08434f8060dc4c1ec5de30400449b2226c113c421046e3a34b80d940b06163f0bc75e5f0c9b46370a919160c0d2703640b1f8200224d917d4c1eb20bf907e1178c3df11131215d8818c85f1444d022787f1085a5430c8fe246cfd07b483e20bea466f236d80dd40dde832b0d2703710326d09f303fa3bdab62a576675ae178f07760c802fee83c275ae1a4e06d106db104005fdc1b887c40863a193706aa46aba34b80d32f7e283b62b9a5db106e4469781b655b741001126c8cde4238811c811ce04a10403824e882e841a0433802f1c838441c84693c1c686d38adb5f1042fa90daa0db6093885d185f5218e83bda37aa054d8326d0be886e246e329da5130c0d27034a832bc1ace06d506db036ec1a7606ae06b701b5017f685c555b690538115c04fc44fd227bd09a484dc061d22c6c4ef42fa919bcc18f437121b911a4e0d2f06db01ba81bbc06d905fda19d918fe05ea05f3a1584347433791934c1871679a19d91bac8695036b414e85f5233790d180c7f05fda36dd0d2a06d60ba10bea466f21b210d948d270697036d80dd40dc705fdadf4433b415e082ae0cde60b38326d1934a26e031c0f8811a4e06d503750f86433b433790dc48dc643722349c0d2a0d2f036a81ba81bbc06d4036c819d90b8abe1920a6b03e85e38195818dc05c6464da501836a43379158e06850be9302e17d5056102f8068e82f5068e834501861679c349c1a5c0d267505051902750cb280a82614e1a2c19da75883ad478ef0cde433801a3095b41001126c847102390249c3b0413c91c36870e43790379c8122871402a937b286f73f938200a24dd113e0450022883ae81d348896046da37dd0df886f206f3838b81ccc07140941897ed0ad00ad6050da13c04ffcea70ed8c36d91b748d27034c81a61d2dc7bb82004d35529fc14a60684e2a5c4b41465c5241b887c408c9a581eadff837521bb11a4e069906d70355dfd0417984b3418c82cd41900160e16d218eeb79d56e221b8118fefe2617d48cde6071017d117cead7320742349c0dc40dce064da32690cd2866a4340818600c12db6e19bc8db60375019d90d041d275e050cde46d721b65692e0d270697836d80dd406e469110dcf0cd504004507a1425109e26fe1a4e0d2f037501b6581f424d919bc8546054703b5c093c04a003390e89879f42d6d4b5cf809818475ae0cec8558094d06a843552355d1a4e0d2e034c81b880db806ec812904014b720beb8272062483ac81dd021da8dae436c21b691a4e0d2e034c834981afc0d8e1d4830c98200224d90be48dae46d7a349c0d2a0d26035401ab0103684a6422a8966822501769be741058457c3b181e3c0791079703cde047c2dd8810888520b74fdaa126e87052fe105ba7c0308ef094d05197f050db6436e2349c1a5c0dae03550375e03ad014466f4f7d864dc24d919bc854402a281518151c049e0250019c8c29c748914ee3b3e46dd26e38f22424d919bcb2e562373c7b43642aecdd62424d969b68d26434b2f2791a4e0d2e06d701aa81bae1e3b1a2504a682b2029dc0f400f3e03d301e201e8e07a245bb8fda916ee062c079f01e980f100f4765e90b77043b3b1b9ef88b7c117ce85f44371217a913a436b90db08d270697034981b6c06ca7b61295919bd40314261079991b5c8daf469381a540daa06d4201a8171508f2100545eb3fa785e381790200a9e3a7f4f0781454301460802a897f026001304130c05660eb5a40150d528d27034a834e81b3c06d2200f2ef098714d4a87f3a0f9e5613231d8191c045605b3217c02d2c33790bb43fff42b70a5a10e0a86f2073d019b919b68ca7065f079991b5c8daf469381a540daa06ea036a0c0b55fa017123ccc8daf434a81b507ff08bc612a00f9e82e2a171111dc0ca750490d2e036c1e66866f218b00f4085421fd08fef07f7a0a2f1fe8879991b5c8daf436c2349c0d2a0d2e06a3035781ade06d5037501b500d943b0a5fdc019d9178e05c542e2223b8194e0caf13430f6791ff0900c257e8dae46d7a349c0d2a06d1036a8367c7f840f9e51f9a17a4117c2d9e7f7e05a446473b639e3681799fd441925db1c217c761486c85d3006ca849b233790bd40b9e45cfa32f80d140661068b82418714c87bc44df812e00a143b0f1ead100542428b9f86c3a36391a4e0699036d305784c322819fce0936831d02f1d3a6c16f8ef7417d117ce85e43a4905f445f3a2f1d4b04d4ac5f3c2f990bca19da0a30fdde17d6b6a30bf702cd920ba2dc519b706fe03808120824d4501864d42fa919bc8bfb5679adb586db4211c25e474391c368e1e470fa1bc80dea06f60382837e81c0e419a0a32f7267b5c24de1ccc07100200a2fad09eab4ad09ed34c31d5d3f6d43a4be01828c0fd007ec4f79a5d7279425d724afe1b5cabb37b570cde464da32691a0efc4208008bea4264013240f1c079603cc017e00ef8b4d403c42fc811b5c8daf436c21b651a4e06950697034bc0d3c06a806b781af00d9806d1036a81ba81aee069c035301b280dc805e97b3d040045f5212407c0284c8026481328132c078e03cb01e601e6c04040407817e017ec3e951f63a13a87e3e32bc04c70fc810db08d2e034e01b2810ee2c3d1f6e2176875aa1e4a5b1617d27e16885f044b81e493ccc86d8436ca34b81a5e06ca035001b900b24b38942d88c9a96e2233790ce0068c16c50be7849b23379199c2c3d14b40fb710bb4079257788799919368dae46d7a1b610db4ad8a469381a541a5c069903380341c0d0806a8036601b440daa06e6035601b281b1c0b3a02f482c1816ce8b1f42c9211a408c204a644b32170452aa8b9f56c4019890a542b3a7be8049a44770bc0c1936becb078bafb445b142dc442f50be7866f2341c0d08068102fa2d20451fc269c6538b1544317103b83c42de6513b6885f055f814e80a70053c078ba3c69153e3eb8421d01e490bb4dc9e131c3eb403c52321c9a2c14100ab43ea818b085fb815bc8e3a438f21bc80dea06f10382b7d2866f217680f249e6646d72b6291a4e0670034f01b300da206d5037301988167405e9058302d9d76ee174a14dc054104ed87888200a1bc41c5c0414427105108713a1c510de40de7073301c389f5426380a30df6e0b7cf73e587aa5a214de146a0a720a6f11f70400449b211c408e408e7077781de8100e3e5003b0213087c043e205f2ca349c178e06ea1f312371d1a5c06a60493a29b814ee0539053b01d950ed487684517ba8f85f52326d1934adff46d7ab6290d2a060a0304b70d85f5217d11b5e869506c781b500b8a85c6460b8afb85f52146008943e394371237190dc88d27034a834bc0dd40d8f036a01b647c76a96045e3817150b8c8c1715b88afb82f8a2f19f154337919368c9a5f16236d90db88d270697036b87c408dd705e3018e56bd4f8a50c7237c51dcd0bea4f3ba1ba91bac8d27034a8f8590dac0c6f60610cde46d381b887c2c8c9b45e381a042e3433790d18068a0ba10bea46d3836fc0dc40c9b5f020c7785f5217d117ceb03e45e3817a80dd48d2706d381b881936adc44304818285c74f7c4afdcf7993ad686a843552355d1a4e0d2e034c81b880db806ec3cef0bea56ef0cde8380ae99daaecf79464dc2fa919bc8dae436ca349c1a5e0db6037501b901936adde19352eb93ccd37dd19352fd93a451d6b435421aa91aae8d27069701a640dc406dc03760f75d0c4a79de3ceea56c4e910adc865748a861822814612a041461be241a580db8f7161536063a1143a77082a082639a95434981b6c1d227b5f0626031402f9d0bd4b3ce17d48cde46d721b651a4e0d2f06db01ba85c7886e4033b230bc190c33b217f70cdf467db7c89a6db8978f2237999a6137ca9be40cdf869396ea86d721b610db28d270697034bc1a4c06a60350078b9dfecc1203754adc9371ed36e08008bea440d01320099204ca04cb01d241e6c040404078f31c7a32bd8f028cbd888537014f814fe0f1a478baaabd152eac0a19bc8cdf5e9f219c00d003d694289019240f14bc77442f88ff8480628dc4ed88386d1c3c86f2037a81d000e3c0cff4bf70b63c15741f7a52f70236d15bc84e2027f13a19eb0a2afc14ec0539078ba3c697a2213040f1504681ea5ad3687ab43c774fa581638f8a43238190e0b5b1ea603c9d16743d4f442f8163848062f4516cf04945dbb82c185b3c2cf95a7c1e4910f408961e3ba8ff848060c8e0ed8869741e4e8c8703c52696d5b6433790cec86891e90811a07a6e087a777d3d2f4289019240f14bc775a6d0217c3b62f48e69b41db11e93a32180f14bd07146e2217dd834f1dd10be3d2203c52f41d46e42abc507c1590157e0a76029c83c5d1e34bd110fd2878a866f228bc79bebcff033b21a247a1e34b37a1b055a0270bc3a82890321864d41e2969b41db11e838a37110beeb561c368e1e5786a1bc80dea056a03a001c79e494d2cc79e23cfa5e6182ce9e58c33791936aef6031b01a040d080f27428f0f3a878bc159014ec0c9b577b03c5d0c6c0f27454f8269c65428e27438a21bc81bce06f1073301c386552d2c619bc87925e65219080cecb4b31e6aa15905dec3ccd1e4f09365e6683c9d5dec8514043d01255776a1252112c253f5a6d1db19e3ba32690a2821ea0c4a0a2f1e612f1b1160c898a1e4ebcbf1a6a879282c60d2cc523a862e073321cd10e6a86f2037a837bc1bee0e1b0707037b9e53c14480a280564058302c7d16cebb7705e38ad510b822e7e3b6232a91e4108fcd0f1488be02890321c28445d68279433791a4c86964693834b81b5c06e206eb817d117ce8c964683b4ac849ba337919be86a8035e01ba80cec8689067fa2a9815bc855c02ad025691e34895b555f0401445d08fcd08c804144afd05f342794100117d4857002b88b1f9dfb229b80ac80abf02b1029dc14f40a76029c8f1acf3341795132418c83c942fa91b5c8daf436c21b651a4e06950697034bc0d500d6f036a836d80dd40dde03560363c0da806ca06df01b901934864c431281818789e85fa1d850c5a820022fa9783a898f0264813280e920ec703c701e400f2c0798079b01e211e348f17450781e290ab404e1028b0f0a9655286f1437a21bc80dea0e1b071d038380e8209e64ed885fb815bc8550052334ff866fae2bd719e0e1b470f276c40de406f5071b81d000e3c17ee1a7638fd85f52cbd017f6861606173c0985f5a337d18ce0635067d819f80f4a851807bf2d191112c0c76031c87bac5c783d7a126c8cde5dfb819d93e960d0703408effc094c84795dad048505eb05d28200224d9670c3389446bace04253417a9865cea3076523b451df403e6c0f2412bf46d721b611a4e0d2e069301aa00d4cccb277ca898f03c8ae489de1a18941934851205138145077ba863276973bd1172422b7c0ea80edf07c301f441f4e07d603d02d3544cd03e7a08008bea46d721b611a4e0d2e034f01b440d4c04945dbb8b9210ae205720b690cce77670bc602d2a169118ec115a1b5c86d84693834b80d5006a6024aaec4824a4bf88d2dc1215705422f846f4eec10f1c0f865c91040045f52ede909d40519044b0ee7917f40405020402fbc0bf41e66436c234b81b7c0c5a1dac0c9685f52b9210e920ec703c801e580f300f3602fc02fd869661e66449ba36b90db08d27069701aa00d4c0dbe024a2316819348c96428901e2947fc28dc4ed8894fc1e4ebb3c5d88a1a2412b615575e1b3b4b1db481e8172441001109cec3208008bea464d219310c0c260f463b018e43dc48c2f04270b8f1d8641001144e3b3e4326210140810ed620bd212bf56de8b6686d7236bd1a4e06950802a1b500bc804790b8b2e3842428ed3d1b5c86d84693834b8200a86a63c0f30575b7c2349c0d4879c608008bea4264013240f108a2713b50d5f4358a1ac91a4e0d2e069781aa1d604ecad766ac46e19bca668431cb6eb859f08fcd117c8ca669cc7942144e3b2b4efe036d90db88d27069701a900d54df7a222019a6144e1d226f333b1e43542349c0d4806c806d7012550be88be75d8d02e182c84ec617632e996599436ba144eea360b9cb8e25c82781e17ceacee436c234b80d4c0495423c824d9090a129a0ab404e11213a681849b212e04634100117d4857002b8859085f52337976028c9f03282956820022fa975a884c804cb01e601e6c3ad54312818b00c920c8e03c42d2cc69b432a94378a1bd10de406f5070d8389c1c7407410bf70ea601e2e86421d708908517cea15c6fbd093646d7a1b6952b48695034c815301aee0d8e0567228ed59e2b82a160c164a17d4b2f40593216490c3205b0020022fa917ceb11b1677236b917f684290693815e8e4241b291b2c8d2e069781b601a9cea0e3b0c1b6217d48646059d21900167c0bfb4302863e8200abf8847fc28dc470da1c391c3c86f206f381bd40de206f90385039687540041442320138811b6a5ee0aeba27ec9d0c13516b3424d90bcc04ae169d0e0e51ff21bd40e684a0e126e8a9f04d382b7913cc855c050b0dec84ad4b5d1d47418c9bfec2ddc0c58de660dc48dc743722349c1a5c0d2f035401a980db237de17cf062c16ba35df86d72d3991a4e0d263c890400435421aa974e48d270697011e80d4806960f221db3835421aa91a4e0d2e035201a583c8812563c88b832119e97ba1beea40343790399948ec745049b42fa90fa010ed4e8d8bfb8693834b80db0c15e1f6e88960f4d0d5f036435dd8f2235a3834c2d74934e2de651b0eac485ae912834afa297b9a84389782dc82dd816ee07c65a6987c4831884a0d18bc0e664bad01bc895f418c8523a87c4473321cd116ee06f2037a8386c0e320e3a070701d042fdc3a3203d92e8cc3b62614e0a28e4ba746009a709e504f10ed8ba2d85cb0bb6854f8337d15bc8ab70297033fd196e149a08028beb5c678e4880f888b771cbd21368138e04e4027081ea50a2439fa1cff03bfd098438d4470da1c391c3e86f206f381bd80de20e66038d0397c1cfc0414430221814135e38b4469381af81b0e269c453b0e6183d94a5a030a689861cd039f68200a2fad0e809f5b0e830beb466fa5fb8734c85d91cf1057e809ec8e1b470f21bc80dea0e66038f0181115bc8ab70298033fd0cb4d18208028acf1cee810512bf440ee126e8beb5ce3a14c80918095a45538e739135e0604473321bc80e740e7a032f0cd785f5a13d91c36b9a55a3021bc80c227d4219beb9bb027b2386d0de40718071b828d80a68ae9f466b0343dcdac100517d689af041f8181126ca24ba08028beb427b2386d0e1c8e1f43790379c0dec0e66039b0381c0c088c274210092e8db438b0849ba14c8092c048c1cc3b0618200a2fad0a3834831c57a386d0e1c8e1f43790379c0dec06f1073301d000e340e5f1a96810510c0886051c5a2349c0d7c0d871cc3269c825b095a85ef033382fdc1c3c432e029ed19ae8490052f81994176c8481149f0beb466fa13d51c36870e470f2387d0de40de7037a81bd80de20718071b839980e80070a038d03a180e3c0e070ed88614d130c05141caca5fb871fa8cc70332033fd0c08b7b0720307b2451b0e4b81dfeb5094200a24dd19be97ee1ca10a5f90a6ab460456782adc156c0496048d833fd12b484144687022ec4b7424dd17d68cdf46638199019ac0cff43022e4c9159e0531055b024b912b484b5031e0688849ba2b7914cc8aa760870439053b09a711b0e86c543632349c1a5c0d2f069301a980d40d3a20b1838d0077fa13083b62e46a4d38b82f5a260d8782dd0e3511c36870e470f21bc81bce06f50378839980e80073606fd01c787204851203d4a156809c217ee1786a2b79198e0a9f52fd38ed71ed055104d70149914bc2b7a19beb460465b833fd156e0ade42908a6785f5262d4257e8dae436ca349c1a5e0db603721a638200a2fad09b409c70272013840828860443d4a1814135e05801c5a2349c1b0e06e2134e229e814ec07b2432e0309d0c6c0c9b5a2ba60f827b213d5138e04e42bf529687189040145f5a1c151c1c86f2037a8386c0de807341a4304f6826d213e85f5ae2c50de286f446f721bc80dea0def070d839e80e820735027aa13900c0885da38790bea46db061649a3c17685916d42617d684f6427aa7785135c04e42beb063203e22d401c52410010848245a69b63508148f0eff9bcc83cf96fe68bc603e32e2683a1a326e0c6c38960e868c9a975f84009c1b01f11145e383b08daa1b250d948d96434a834b81a5e0d3b06bb81b801a7e06c506bf89a7114dc386b5c3983bfd17d484f9045d031dd0c120c161c3a229bc0f64a91d454f8269da2c43339c224e0900f64a91d473321bc81c4e08ba054fa4e3866702fa909f208ba063ba18140c120c161c2983dd90a720a6f077fa1ec9153e09a70503a389d0e2886f206f381bc40e1c268009ed0beb42948e1101dfeb82403d922a7c134e0a074713a1c510de40de7073301c399bdc1240587a0a7b54b4028fd11f40459046b8cb28b85436d924e08d2702c281b202c94e07c95fc14e414de0eff43d92225c0bb4ca720800a69c46c3a1b151a4e0d2e069301a98092a9db2023d081b853b023d84d3884954efc06c5836d21a641b1c269c45370df910c0a0a2f045d018c8700c380e077fa14e414ec0f765bfe87b2844b8ca70587a31cf13110d5740f64b50933c1063202ed03bfd0a720a7607bb21ec9153e09a768a9371c14bd8778569060e1b52fea1bc8198e06641bd836f182fa21b695c12069903e2236384d388a6e0319074680f8c8896051788ff83b6294fe09f2b62a19348c9b5bef8bea97570bea97592eaf9952093685f5278fc66f469750b7cdeea08028beb4573815d1be9c1900160e2d9a6fa03e7e1c0cd42618fe326a0a30044a6979098e05432c468200a409849bc2569116e237e0cfcd1926de28524090505be1bdd069753b628705470721bc80dea0722037a01cd1bd9c37dd1bf486f2037a81bc41ccc0e47083aa4eb828c022dc4ffc2fad19be8e6603a001811197633fe1abe86b14693834b81b6c06ea06e39d6883a0a1d090dea0def037a01c21b8ec2fa918ee8bfb4a740dbf820022fa96f2084c8026483c6c0f2a04ee5b7537459b7a0de2914dc0a861b7d8de1db814dd946ef6b7826e190cde43390339c1dfe8a776e3505da1bbe8dca576ec2b3c14bc293a21daae090fb3377947d337718200addd9104eddc66ee6376247c3b77185f5a301c6edc8bb707c7aedd9bb5a3e5c1f8cbb766ed08f1e07972edd9bafa2a1c0f90bb761db40776174db7029bafa1f080fa4bb766e18b746475b01f8021da8dae436c21b653bf88d270697034bc0a74053806db01ac40d9406e407b723ded1934b72703eca2c996e76164a6e68bb7619bc8d5f4358a349c1a5c06d806e3817d117ceb3871937040045f5248e50c32042a05fda3068277433790ea207c903390339c6e34853a029c01ec91eecb72703e22b82495fcdc703bb4329c483aa39990e6886f2037a81c041c1c29686a130dee4e7fb1a085f529a711b0e86c543632349c1a5c0d2f06db0b3540d6206e416d50bfb836a0b8e9b7d8bb751dfe8a77134e2361d0d8a8d27069703499ad1c77f00be88be7466f2b83c6900b6d63c7507844876a29dcefe433790be88be74683a290849b21278127cbb761ccc0740083a98b682b70a5a144aa19b25b5036ba1abe86b14693834b80dd406d806e38d12864d42fa90db086d94697034bc0d9406e45d1f0bea56f282fed19349a7f1b6d0d270346120c85f52337917ee05fc032703278193e06500328819d00cea0ebe03bc83bd81e6e07cc07d703f1c0fca0bee0338833986ad0b6095b258da996d68b6b6161b0d620787429dc586c3c3a126cb6ab453b83c396bd605da025323edd6a20b1266d502c361b4b8f0e9ad48d7ac7874d9fc126cb6a169bd1075422513668200217906ab605f446d7236bd1a4e0695036a81b5163141001126c84a6435421aa96ae80d2706970b2f10d480d5f03600361c0dc40696082f8277d13bc8ace54a802a7910368a3a0214049284b7810016c9a365d453b814e81e1c87b945eb0b2ad17ce89060244036b90db08d270697034980d94098e040dad98c0932870143790399820ea11931f6f329e443f81bc5591c06f20380892f9ad483c396b488d2e034b0d77c1f6e9075439a21cd50dea0def0707037b852d01dda597f0a6e1ad4a82e842f8d8e96c8cb5ae1a6e8f0e9a6e83c39505c351b16ba03edd131c1075473321bc80e020bd6595b36191b1b8d5d478741240505c35c2049b24afd1b5c8daf469381a541a4c06a806bb8b5d0094c8fb744c7041d51ccc8734439aa1bc80dea0def0380838381bdc049a58aa023b868d01ee614dc0a77029d014e01e1c8f7f5ae10d56c5ae80fb744c7041d51ccc9d0943790246cd68cd7a914dc0a77029d03c390f72b600442f8d6b9ab7c1001126cb5ed1af6217681f6eb55b1a88017d158920daf436c212990d2a0d2e036a01b280b8c9d8858c135eb19c5356f9a9484009ad503c396b8c35db54170b0d859d20fb75ad2234b80d2c06b103650277d6b8e277a505c2c361ae92349c0d900dae037102f9d58b2b52e126c8d260354012996afc8d2e035881b2813be89de56a5ab5e02004217c6b60282e1adfa17681f6eb55b5ae935b74693835d81b5c0dbf0371017d16ad6326e126c86a802532ca700f72ac95054ba8109ad70a0b9ad5c17681f6eb5375ae9098e593f34dd6b31359b4693834986b468d2e036c22ce820021a980d620495424a2277d13bc8836585309364352036b8ef1cd5d46b1010ac43542d5d01a4e06a406af81b001b0e06e2165e2125513be8ace482fac2a82002d5f91a5c0696035301ac4092a849444ef223bd614c24d90d8a06d806e3817d119348c9b42590b5605674d56cf2241aa11a4e0d5f04efab4004ef429dc0a740f0e594e07b9994e01ee5598454460f4cb4e90787215046584351a1a8e8b0d8653807b94517b5468380a56f1aaac24d91a4c86964693834b81b5c779617d687014703a1c11504486f2037b037bc0e800e1f073f85fb809ec84f557000cdb8a1c013d909ea899b164f8b25452ac0fb74c76095001efe8fbe453782f1858ba147a1a4c86964693834b81b5c06aa02fa22f9d0bc80bd6215904014cbe0beb82d80b1f85bd9dee82ed03edd17ac0be75655a36b90db084880693834b81a4c06ca255d0adb11ff296891380d26948ea39990e6886f2037a837dc0e020e0e14b4028bda83c24d90bc804a643542349c0d902e3259552ce208032df108010401449bab0d80932942e448b821592ff484c0693424dd19be86f1437a237b90de406f506f7838e81cf40e0e03a081cd412b49db10bf70a474156c0cd7456f2331c0aa233fe66f8d38211aeb3b767130dae436c2349c1a5c0d2603542e499a6e824d958b4129a17ac04855957181608010e0e437a81bd00e6832a9587105be69a70a7713b70401428c8225825068e66439a21cd50de406f506f7837dc1c1c0dee0ed88237d2118d2d20c643a5e08028518046fa237908b408c7082905be02cc21c891c8e86f2037a81c141bf48a46116c10520a841e220a841e9208028beb4e87213d509aa66ca0bd419da17d48cde433802ab817ae295a586581819307c3eed0b7c348a42bf01c891c8c86f206f381c140e50229616ad068168af0cde46d721b610db28d270697034bc1b6c0dcf0372044400cd2868a193505be02bf0b379781067682df24eb827aa1390138e7d561cf4b0421cfd14dc1b5f0cde433b21ba91bae8d27069701b880db81d2216d68326d5abcb3ce19bc9dca46d7236bd1a4e0695035d01ba81aee051a134a867684cd8520854b8a3e83ed218c83d24c4a432642fad0c040c06075d3459870da387d0de406f603a0039f82fdc335e0ef0c21e688c399a17d4864c430a8c9b8503a389d0e2886f206f381bc40e1c297b3bc30d2706931e2e866f217d117ce8bce3c1f2d5f140f0400446bace25114c084e103733b145cb0d05955ec86f146f321bd13236b1a003790379c0dea0722073d01cf00e8217ee033729a1c194e33b91a148d0559efc2fa90bc80479024aa1a910d4a86a6469381a541a5c06ea03560363c0da80ddb036281b6068028c0f0b913414444b0e9699efa78ac08f21dca436c2abd91a5c06f44c8dac6800d4c06f504932cf9d0e82090f053b05fb84d0e1ec60bc80400466f216e416ec064a19f7817210aea0afb4597a1054083424d404b3219990a9c06890ced0936466f2257c12bc06860567219d91a3617ca092ab3e2557b223d863403a6e0800b3df44779db3849b2cf351b5c86d84693834b80d500db60353012993a44044a19d72abd9090a31a0024a229d99d9c24d9675a33b159d8012990d508d2703520abd90de8991b58d001bd40e8217ee1343822581e76879e453b329f829c829d83d8c10010928849544272e0d844b0f3b8303064c822533ae85eb016e85f3c7d3477dc24d93a448db646dba1b711a4e069506970361c1bbe06aa06eb812996716afd9432402f7c672c853a053b8abd96340044a1dfd0cde59c6a3379157c0685033b21a39197c191b55ed0ace42ac1f1285eb05f298d0329e82de08d699bc32e286839e3a849b2235911aeaed24258ab53825c022fc5c1a249a6092adca16b6b09a0bc8a6860c0884e413cd090e10370bea466f2cd59193c0c9f032803cdc0f9807e503d323edd655286f442a10646d634006f503dca1d0414ec08f60bf7012554d0e06a44352a3dfd1a4e0695048781b540da805d1458d0b8e8200224d96698840a040b0251c0948075655b922ddd7eccccdd131e0762078d81e380f2a079803c421e4916ee32a9437a215083236b1a0037a83c5d0e820a760bf70ca81963ccc640f880f9b07db03c980fb207c503b881e89655285ba664b0495424a210013b640485040da23bc854478ac3ccc8dae436c2349c1a5c06a803530b83114dc0a7618d007b585bb818a4189c32c61985a3b180ed80eef03b2ac14914dc0a761954ac6803b44cbc565f88a87078f01f040f922b725954a15081b6cb1a0069381ec91b0e0a764d39040045f52cbd10ae0057102c821b215c7e1b2a126c8cde5976ab72849b233791e7c32ba46db21b7162368d270697036b80d540dd702fa22f580bd479aa65ae07a243d303cf81e8e0e9603b281e2065748b7718240db699610caf03e9ab2bf05bb8cb1865922b7246db2349c1b5c32ca19601e6682248eff8224878197ecab7293438f1a83e801f6521da9d1b56e50f0e422487a68224876082248746877f81e10eb5c1e2108921df20f4487a056e5062a0627818b01f6e075603c901dc56e4ccaa00fb8862c07a7233691cf486f203788ac30200cabd90de286f2073d0cda824a279c40974129a1174281e121eb8e2121e125256e0100652d0c55263762fae6516847003a283b180ed80ede03ba83bbc0ef4076543b021dc50ed0a80802a10176992b4c9941df40f0f03c301e080f0a0f06477da1d840f000e8e077f215086046327b58d0297b993ca2b6d7f1c337d145e09a7054f813d91c368e1e470fa97f50de406f5037b01d000e3c0e7e0bf7019b915bc8cb7068f8cff85430c9550898074403a401d401d4e075a03ae01d780eac8e96474dabf30112e31cf63610401449ba2fad645c8997026601d280ec80f1f079781e640f380789479321e315f780897027a2386d1c3c8e1f437901bd40dec070503a001c781c0e0e7e14b405fb80932849a4337223f8148e095a44bd828bc56f42fad19beb0e218cf0c11463a8321c190ea1948194c0f4e43dd23369145e09a7073f240fc27b4c591909c1005126e889f022883a5d0e9c8a2f04d382a7d3014c7d90fc20fbb43ed21e911ede8a2f11ff0269c09ec8e1b470fa1c410de406f606f781bc41c0e072504c7010050932849a447f8105110b60856059b22de92a841005126e8beb466fac70163aa8a8f02a481f281f1c87c547b3228bc134e24e2027b298091c36870e4388211780de40de706f781bc41ccc07140392810510c08850042c4816a859b4c21d8e9cc669887cc73c636007b5588807b685f5a15b815b629684382a38390de406f5070d839e80e6804f6427aa336d5c0019ba17d68f3f074b81e941e76b1b042b70a5a10e0a8e0e438421bc80dea0def073d01cd18a3cc5842fdc314e18ac02fad0e020e7a18aa219b91c1c8708432e032dc0dea0def039a2c4a837a26dbd8a741f391f5e07a1444bb18f987a8bc0c5fb21e6646d7236bd1a4e0695035401ba81bb6be0a0802893745f5a2b9c0ae8075503b803e1c0f9c8fa603ea0207c0c0207a143da2c0380b348722439221c950de406f606f781c140e1807400703839f80e2029680bf7012650934866e447f0149012b4848c3a4107da444b87a487a72225c3ee437b820a424dd12ac095761d5074043a0a1d090de406f506f781c040de8070862a906f203828399862560401449ba1265093488ff047f1e3585f5a1bc51bdc86f206f7839e80e6a2e8b0cdd040145f5a1d481db60f8703e503e681f1c87c5479fa17680a32098e02df0421c213804144378a37b90de40def070d81c880e6a04f5482e8b77c59b41c111bdeba3617d48cde431d018e00ceca60f46170c32d1bbe86f0434a834bc1b340da63e290db6436e2349c1a5c0dae03552271875f83bdc1f7e8f4e43ee214652a042fa961ea2f0318330bf6417ce8dae46d7ac3cc1a4e069506a301aa00daa06ea06ef01ab00d5c0d8f036a01b9461c2260f4303018206048a56a3ad69e4661910dae46d7a349c0d2a0d670375037781bb62fdb13df077803b4a99050e0287044379037bc1cccba366052beea0800893645f5233790bec061517baa19310c740676432c8c32d157c0558055701299122c85e402010bb5909a404ae13ed0bea430a9ef0853d8ace85f521300098204c204c301584158e1d6b435421aa50d548d56469381a541a5c0d2f069d01a840d6c0d9e06d3836b80dbc06e206ed0351c0dac0ddf036e01ad460d630860eb42c2910be02f7945210bea466f217c5178e067657ed827bc61340bfb430aadca85f5218180c1027de1df40f0f03c301e080f0a0f06477da1d840f000e8e0783a1df9112c0542028c816f97fecb6f03ef4100117d48cde42b8015c415cc0405020402fbc0bf4307605cfa17c5605a891643309f1282f808a410c740c9b5350022b813f4b06c426708a0462d423ec2e2c100117d484c8026501010a2341ad91adc8d27034a836bd82bc10051c36870e43790379c0de2297e437c8271c0844105217ce8bd605f3a17d10bd479ba0800893645f52205c08180471023902fed124ea15c1b6d0d2706d71e66824807d3408941e8a0918256a0de406f603788387cef0cbf4866f42fa90dd48dd646eba349c0d2a0d2e037101b580db80c9b464d218e017f68618030c85d1820022fa90ae20ae6173d06251813217683c0cc08d0bb41df20c747a465f9e2fd90e910bef05f98300d58070c0210a2205120fa6817681e1e078603b081e000f0a0e8e0783a1df90a84bf960bb41e0a0bb43bee17d48bfb463b81854326417a417ce8dae436ca349c1a5e06cc036881b90167405da5ff12fe2046f2237d08cc046439150bea478781e180f04076103c001e141d1c0efb4783a15083e9a0519179702fed0c0c064c464381df95fc41a5d51ff1db186fba37e90de406f50378839981c3ca6de17d4af9319bd0cde46db21b711a4e0d2e06d70375c17ce85f442f51f1297e60bf2d0bb41d820bb41d1a3ad686a84354a35591aae8d27034a834bc0d320dae037101b480d9c06ec059d2fbb82ed0efa97cc8cde866f21d580f9c0f9b07db03c980fb40eae078321f140fb0879203b881f700ee42f4443128be513ad686a84354a35591aae8d27034a834bc0d320dae037101b480d9c06ec059d017a45e5c05f1508022f1d32ccbc0d7b6cbe300c98863a0303019d917f68aaf3de10bea466f232380c2a0c8605fda19d9181c0bc7054d8686849b22fa919bc8bd602f5012990cec9e6e02a7018e8450e064c430a8bfb8eff0bea86db21b711a4e0d2e06d7094411baeb7fe17d48b5b095fa17a41b5c8daf469381a540d9806d106db0376c16742f2e0e9102fed0f44860602a08bd340c98a95a464382f1c450e87ac454d81458587a29680fa688f8d29f414440a24064903d627d340b6aa5fb11f9022f91f9c2fa95e4a8bc711368bcb00be88dae46d7a349c0d2a06cc0368836d80dd40ddb059d079dd158c05e9179702fed18dc8d660c800b0e16cd04c002608159844288c9b4637019016e4cbc890acc26733ad72f031782a36b91a4e06cc06db01ba816741e7742888289c0f449f4d02a08263811742a46445f094f911b695bd523b0cdf470da38790de406f503a001c782fdcb17e0be8ad6017cf2eef44db0bea466f2326d19348d07063701a040be88bfb436c218601a5cbbca19bc8670031c889dc64dc373c667c1b893cbc1b920dc486e44693834bc0db20be742f502f58f374bb300be8a26d06d721b6119348d270697036d80d94bb025d7a05f45136836b91a4e0db603751e7782002172112cc841a15f70400449b22298095c081b44270926975602f9d1b5c86d8436ca349c1a5c0d2f06db01b280dc80c9a4ec3923989760b2302c942f1c0bc8229005f3a36b90db28d270697836d80dd406e43cef0bea4305018242e242fed0c320618173d0bea466f217a817ac2d6511a681649164c8c9b464d218640c140d075bcb0cdf471b81d00386e14d20802893742090209808e8047602550255812ae0778077b8ba24f3342c990c14326e17d6a822465b8197162542fa91b5c86d8436ca349c1a5c0d2f06db01ba80d9406e4064da32695ce48639063703b9d17f6864116fd83b3d0ee485155ccb0bea466f219d9190c0c7f0767ab7950a2a0c6f030503b9d164c0772572e2b9340ec28a76053b81da50ecc8a9f03192e50972c01d851174098e59cf0a76053b81da50ecc8a9f03192e3196b2817382c9414605c94076142ed01dc95c12799a5c62b9220d4cb8320800ae384f15824381036847a024aa1a910d4c8d27069701b60f2dc33790dd41fab45578676824a2b3b90d4886a645eb017a96b1c2e1859342fad0a720a76053b83b590ed2876644d3814950e32871a471b21bc81bce06f50388839980e80070e071d839ec0e2a17ee0e872279909c804e10302213e00cb809ff466ba23680a602b7a19bc86705b0b0419103709364f029e08823c84a686d721b610db28d270697034bc1b6c06ca0372121183092619866f217d13c202f9e213a164a17d48cde464da326918fe0619033b216491a0e2c3f0d9504353dad0bea466f2326d1934a26e031c8b79518fe0619033b2b32961742fa919bc8bfb5679a36d90d187ed6188e181218de06393ac5040045f521b891b8e8d270697034981b6c06b103650b5d013bcadb405fda13780c38081b4577905b8330068e85f523e6c21509e4117f706220c090cde433b231dd0dd48d271b7f0b6745f326770368c2fad19be8c66031a018d417fc0cef3e212d590d5106e246e3a349c1a5c0d26035881b296cbc2fa91abe06e204ef2186864d4b32833b4100117d486e246e3a349c1a5c0d26035401ac40d9410a8532c227790c3804de16ba905b932c2b6504ef415484ad4100117d484d1060d074b840dc24dd08cc0aba0e89895a96b70be786d7ab0cc36cc2e79173e8a560cc50936466f2341c0d0a0c9b437228d351a5e06c6036c8b300567419d90d1817c6164c859242150107040dcb11c200433790d180d16064d27498334c33790bd40bd60f3728d341a4e0c9b46dfa46d82221589836421b291a4e0d2e0f372c3e82f2229083790e2785f52305818dc09df566aa349c6afc100117d48cde46838b5390990079a04efa19d95994357e5a9409de496086b196748fb78200224d917d48cde430d014185a5209df46afa1ac11a4e06950354035781ace06cc036881ba81adc06e0033b22fb85a5a10ac42ab025dc12ec04e042152d19849b2179809622cc918ef0bea466f2305859e6864e064f0327c0ca00f3707d701f945a2e0f0e54170b0d859d2b0d616ce85a016750400449b2b3c45a0004a642f30257c5a060c7744cf0b421085029014249285703614100110368d26469381a9024ac1b810d2a06a559d90400435421aa50d548d27034a834b80d480d86034b0a40410368836092b0bea4ebb0cde849b225dc0972049455a90be7849b279bc253411582d3426380894b2fe0b7c044a024d2237d5012381a09329adb048d8414820022fa90dc48dc74693834b81b6c06b105fda13204efc2fa919bc8db60375019d94d38a9cf4362a30581a5c06b113bf0d270dd509df44fb21ac513de8d2e02828371c64d41338152c147a12ee2f9e58ae0fbe565a2c7f86af8361c1b7e06e204efa2b39193684fa18ef05e914ab03edd20ea8e66437901c040932890614ce0be7820021b201b4e05924593217190b0a057902f20206d200e42b217ac0be746d72349c0daa05d04483012240932ac8b1eff0d7646bba349c0d2a06a806d7877288564100536c624de0b0a206e17d68701438221bc81bde0e6603a0039fc2fdc0cdb4e1e019903024b1b90bd82956095fa3edd1b5c8d27036a81741173c890602c1012651c0e86f602df01c9059b4100158b812bf46d7236bd1a4e0695069301aa00daa06d4085629dcc0b8c88f710370ade45530cff9626893682f2042b142601aa2193485b00b250bc6020027bbd1b5c8daf469381a541a4c06d5036a2c289624842b112bcb0d252bc18123ed81aa21a4e349a10ce99520a300b7b0ef8241d518b6142e42329c70869701b602fa438390dea06f4039a09a00523a8ffa084879020bb429561f6f299f0be90695069781b800dc80c77193706c806d702c7d0b4417d214742a7a0850206e4ee88af70b892b6c44bf81300098204c204c301584158e2c06064da1b891a4e06a8160ba3aed350c10015824840a040b01d715d94b0390ec40f1b03ca9d6b82002b0210edc07c1020281020802caed90f92aeca126c8cde55faa2a1c0a8c0a8e03a883b681e360f1e03e081f081f1e07c907cb03e5c573e3bfe08008bea55ee2132009940e8f03b101e540f3404040eb5a1aa11a4e0d3a035b036781b5c06e204fb8193108ac06420fa202d3916bc17c60800abcd475301db80fa007d5020281020200a8d2706cf01b884d40864c43211f4495e521d701d76aeca17d48cde55db23278193e065003bc842b10d5086a943552349c0d2a0d2e06cf0369c0dac0696020022f194094aec91dde07e0570f0d270d512bad43af01de81f2e0fc6570f0936466f2ae3d150e0546054701d441db40f1e03e103e3c1dfeab9f0e8d113a831282a18178c2b9846db2349c1b5cadba3a442b72079f21f11089205190c2e813d509b4654656f4893645f5233790bb80bba02ef0ab982f8c24d9094c86a843552355d4cec8d27069701a640dc40dda036e01bb0ffc42fa9178c2b7142f4817c51b5ea77055ac295a924f0bea8e8d2b6e8222021fc20a417a42f8c15d82e2c1001126ca96b54e58ad3d102e040c0238811c80944094615aaa158856a20bea42fa236bd4ee0a95a4e8d21a54181c0ddb0d0d2b510493a17d13a2a1a9a0bca295a257f0400449b22fa919bcaaf3424e024ec093c093e02f30ac05131e04c804cb01d241d8e078e03c801e580f300f3602fc02fd84cd88dae46d7a1b610db286da54ad2349c0d2a0d2e069781a640ce0054e036101ab01aee06a60365036f80dc80d8e0fa5a326d190e062503c521454199c2b05158501e2118b4858c023c8259908a42b0f442f82c180aec1642480623fe0ed8a8d682228110020a429dc159c8559423c8243c493c29b80a800f17423c0a3b957782fa94cd8a8f813b82a5693a348c0f0607018a80a9c9d860802844602208414951d8abb90f8207d014f312bf849b22fa919bcaae042ee017780f2a10ed4e8d236bd4ee0869506078367c2d241001126c8bea466f2aa75099004c9026503a3c1e36040402fc02fd84cd88dae46d7a1b610db286da54ad2349c0d2a0d2e069781a640ce005e50354035681a760d6e06cf8376c0d4c06b106df01a800dc80d8e0fa5a12993d220c9b42f60aaac199c0c5a55570a14d47fc14e5502c10e4163c0456169f0a7704ed210e008ac0b4f45a722d7c55448abe45330936434322b39170e04b9124f0936466f2a9a9150e054402a281d441db40f8f03e483e5c551a0f3e453b8a73d29d0a732550e85390567236390d3206da257f0f765541a18943a344afe550007a94643a03d82ad0145809c212bf436d21a641b1c269c453b01ec9134e0a9f04f32386d1c3c86f2037a81c140e80071e0bf7076c456f424d917d48cde55258a3e04cd88dae46d7a9dc13a34a95a469381a540bec0c0f0607018a80ce005e50354035681b3e27614fa5a12990b488abe0f5e02d7d14cc1f393ede9f6208008936444d0227854804afe19bc86d10375019d90c840bd70b6b0bea53b82a5690bec05e53f2f0400449b229b85450840a040b0226c113c094702520a8bc0a843a5a545485e51349a367d4d189ae252ce1d2252bf29fb14f48a7311a4e06a806ad035780d780db603730a860542e8f1b07bb2a73c0a7c3cfa14fc3dee126c84a642f6099b10db28d2f03720326d0c988c8703210190054128a7e1e3511100e91019880a8498620800893645f521324132c0f1b03ca812990aac048414af093642a10150053d48f1b03ca83c5d5398a66c469381b6952b486a8034c81530094c8d8e504729e143e081f404cd08daf54ad21a540bca0d9f4d410bea54e62349c1a4c29d007a383cf81e76a66c547c0a5694ee09d1a42f281530195c0c0f4ec31e44539b269c4e9119718efe266c86d7266c85f52337917ee05fc064f0327c0ca00674033a83aec0ef20bee02fc8339852f02956049b2a619093805e65361040145f5a145809ec84f544e301388faac17a4257ea26d06d721b6119368d27069701b541b7c05d0462d2243c14ee299a1eff04790ee5217191b5e86950da90dae54a885d08294824d9257ea26d06d721b610db4864c4693834b80d320c87069301b080d4c0d8e02ac87910159c895e092b12bf46d72349c0d5006d50856217b0090a17420e300e37051b0a678200a1120110e1052126c8a7a0334237391b9e8d27069701aa00db00be742fa217b00bcc129a178ca5060f9207e552b71e13126f0cde46db21b711a4e0d2e03710375d3a748b8066f4a52064dc337d1cfe074249af266c54a70cde836881ba84cb22d9a0bd20b06095fa2e791b5c8d270dab099e04cf8a9e86d721b651a4e0d2f037501b913a741b894ccc8d27032102f5c0da216d6153c2b3a51aa858c149e2a0b8150ca4be17d4a93645fb817f01d7629271e1d292f549829a811b3e869506d785f4947aa92d83be01e0547c41001126ca927444d09a4d51f89ae251fe8452148e09a9017d48c9b513707dc9189c53a6131c614e20b02fae19bc864e033a019d41d7c0779077b03cdc0f980fae07e381f94521807a64316089b464dc17a417cc86d9469781b901936864c43128321c1ebe851651b509ba04db855982bb017d13ee02d3e44dc8aee06e3274745a7ca0bd0c521d1a4cd9098f03a483b1c0f1c079003cb01e601e6c266c46d7a1b650d2a0d2f06cf81b901936864c4312818b0190e078843c52145851b60576169f113d3efb045204c70112447fc240311e708db8200224d9126e8bea466f2a0c9131e04c80264813281d1e074903b103b1c1e36078e03c801e540f2c079803cd03cd80808080f02fc02fd80f24877c5336236b91b5e86d8436ca1b691a4e06950697034bc0d3206a806ad01b440daa06e60375034ec0d440d6e06cf81b501bb6069c0358836f81b9e06a00372036381936864c43128321c0c84078a433b22a1850e80788443d831690a2c08971441a11483d22285311ff0900c094c895b04ad2261d335c24d9169c8b5f05af019540d0c8562055f015380a9806684253223ec09788b9b0b8d0c5702ed0a1410ac4053a029c013b00d0c89f7078ba19881e348ca7054f8a08850be0b4e45a7a16b816bc05c0173d0401449b224dd50a604a644ad826380894280e024ca12301236409a126c849c13448456849b2337913b4843c541a2115008d204a642f60a0f51a0c0ace42ab012e40cc4283e02d2216b82e9417002e841a19157c054c025e223ec0b908b3f02e322e685b3c2d3916be11aa4d4a862513e6a82d93b8266c85430f0e85f523379501e8bf7064f0327c0ca00ebb03bca81c9411049a82ab0ace8380a1c110de40def03a0039fcc5b49c7008009eef46d7236bd1a4e0695069301b540da82774534c0400823e0a3e94031eef847f813600a50849a4f03071a837a8dfa83b02225c3b2c2fa919bc8dae46d7a1b610db286da469381a541a5c0d2f034c81ba81a760d9f036a0376c0d3806a00372036384d2626a0032629a704ee0864203150303c181c05a445a7a167016be06765143a1538153627da0200211594b7288d64407087b8200210642e44100517d68ae702ba01e851eae8f7a42cd29a050e4a8def0e21040045f5229b80ac4279544030201c080a041513d089e890c0a057c0315030384ec28f3e454381d441db40f1e03e103e3c0f920f9703e223bfd112e05da0f77a36bd0db2869506978367c0dc80b4f432621148190e0a2f1201898a923649dc0f77c100117d48cde464f0194015ee05e905f3236bd0d2a0d9f036a2697939a09e494e389a82126c8bea466f29e0109480ebb1349a36791b3e86d0535c2349c0d2a0d2f060701ba81b8c06ee4e9f2771420022fa919bc8c9f032801de43dde8dae4693834980daa081b42f482c3c5cf47db93a6c2fa91b5c86d94693834bc1b6c06e44d630cde4371237191a4e069503750376c0d0c19da4eb605a446cfa1a541b5e10ed4c9d0cde42ce080654ca68d2706d7a1b650dd4069506978376c0dc80686132c864c849b22fa919bc85f446d7236bd0db28d27034a834bc1b6c06ea036a0376c0dc81d220326219080c80260f460783038450e05c445dd86768200224d919bc8a87054703a7c0ea20ed7076d03c780f8207c207c781f241f2c0f97024f01f111dfea6cf040da21180bb4271946cfa1a541b5e7bbe17d4a6f402d2280651a4e06d506db0748822200f3e444b817a4161e0be646d7a1b650d2a0d2f036a01b900c988c87032001ea54c1e85160302830384c68262202e429abd11dc25fd424c232f8120c174a17d48c0f136d22cfc3edc26eb44eb89aed112e3cfa17d4a6c81307a2fed09d80db64693834e81a7c06b606d701b8813ee0be64326211590b64235a17d48b4e500ca349c1b6c1d2205fda3cf90c2808970afd268f869321a611a4e069906cf01b881b748e8a0c800588032621b891b8c8d27034a81b441a760d6e02da227dc08c0115a133609d713478f3e85f5236791b3e8d27034a836d81b8c0bfb4320064c8200210050b48a01946938349810368846020a228bcec54326d0dc88d2f036c9eef83bc90ac820022fa90ae005720b490936466f215100a8a2b3a15ee0b4f420c8b8f86578153051f41001126c889a044f0b4e828c8263830ba743a0c54069506e30c9b823088d6821e09da83321b68854f8269c09ec8528533d870e828b262b8200a22380884105209c209a713cd0de70e3504f5465f25fd833b2190834741aa14cd499ce285c4a0e19bc86a846aba349c0d3206e20376265a82f4a63c823308db8693818e4b7542f9d17ae844a19bca661033b24c2134fe1baa19bc8db6436e2349c1a5c06e206eb832690c8419da080089df44eda109410de206e3e4c264e4e91295cd0c84844a17d4a60a432101900191c263b466f244410db88d2e06eb819d90bca7dba08028937423a011d409301d86178c2f9a4c1e8c0f0607095e11a4e0d9e05e31f0185f5a1c051c0e86f2037b039981c3e060444e304f5827084f58200a988808288464042b81df909ea898e30bb0beb4378a37b9323686f206f78386c0e6a04f5462306048200229b814fc079e42ab0121014b684bc442789be85f522fed18b48db6469386de85e302f990bd895b6112c3c9a080295fa1301240ecc2e413d93c0027fe1cb486f51c3d25ee12b50e1b51c78e1f86fd28fad0dea09c63be30beb466fa19483ed087b0466d213881cfc903f09eb1db1045b88db8200a24dd116e095a4382a1c191c1c86f206f381bd41c360e2f037a0105109c41f7e13cf0400449b22fa91b5c8daf436ca7d2d1a4e0695069782f5c1a4c06a80368836d80dd40dde035601a800dc8064c430307b8917f69f2b4230011843d0e061602d00206d094c88d74347220b8f7641001126c8bea466f219080c800c8e12ca236b91b5e86d9469381a541a5e0d260354035681b6c06ea06cf8376c0d4006e405fda19d93daa85e5045387a1c08a82287440da2359094c9ebc055f0109025e42fa919bca58005fda303c181c25784693834f81b3c06e211d1217940bcc1f44433b2118408d49e9804539ecc86db21b711a4e0d2e03550375c49b0239947390cde437507bfc0cec85e53e1d0db6436e2349c1a5c06e206eb9f1982f49f4085f523379098005610563875ad0d5086a943552355d1a4e0695069701a640dc40dda06ef81b700dd81d2207a327fe10c720c6f0647019d917f68bd73de10b3e12562931c4a76897f0261075ad0d548d2e036e074884a7ca53f077da1e901e7e05be3be1240334bb07a2445d0900c46dc22e84a5807c503ed08fcd480607a24e91236d91a4e0dae128822f9d0c8405ec46af0bea42df011b91bee8dfa46fda900c0de406f5037b01bc41ccc07400723838f849d6a50e12882349c0d980b3a0f28217a40db29f2b4697818180dc819321b5c24de0be906420320032380bb424f1095fa2fa919bc8cdf46d7236bd1a4e069506db01ba81bb61d2205fda19d9496c0c0e034002f1c19fe97ee0ed881a191574054a15bd07a443c2a29dc3ca09e2b0f221dfc8200a2fad20ba0b37459b2181115fe0589082909a7140f0c7a026a813d93c00140217d48cde46df81b880c98860648db24d0126d0cff4bf70331866dc100517d685890311191c823087a0c25342fad0c08a01e51f80e668372234bc0db28daa17d48cde43148313817f68db6436e2349c1a5c0dae06df81b880d540dd70eb587a3c480a1932126e8cdf42a4015241e7ea4031129a138809ea9e7c14370bea524a891ad0f548c87121a892703a440f3f5201822e808dc85be03e2a18a4189c2fee17d48cde46db2349c1b5c0dbf037123ee849ba337d177c05e103d72321c486a247e03d2218b03a4487da46db2349c0dc4064c431b022e848fa85be037e216b11bce1ca248060bea466f222e808dc85be03ed218a4189c0bfb46db2349c1b5c0dbf0371017d10c988d0718ef098e11b7241e120a2901048bc0f3a4e91236d90db88d270697036b80d541d6b3ca109364643890d4488c8d27035401b300da20db6037502ce83cfc84620253217903ca0a26d06d7a19310d2a063603700910d0d008d7617d48cde46d72425845d08fcd0b7c0df7437e21bc81bce0711039301c500e500731027c01678ee4c2fa90ac21d6b435421aa51aac8d27034a834bc0dc406b8035a8840113dc61520a6ca34a1c370dbf0371019310c0c901617ce85f442f61e6e85f5218a4189c0bfb46db21b711a4e0d2e06d701aa91b3c33790f588c87120201e893a448c4f0315036d91a4e0dae06df81b880c98a1000f898c7791f9a37e947d6a03c437a81394ef8c2fad0e0a8e0e514721bc80dea0e1b039a013d909ea84d5252108ba3e9d0705514721bc809c4504a0c9886060f8a8c7785f5a37dd1bf486f2037a839981c3c23580c0908be11bf218943a4407a242a108e443b6223d911c587d8859f017a4476223ce03d62321c44ba0be642f287b9d34fe8f06126e864605ef0119808c8095a501e07df5116e08df470f22df90dea396a17d48cde432627d010c0c05a005fda7a250c2c06d246d321a541a5e0dd6037807a4033b41300158e1d6b435421aa51aae8d27034a81a640dc40dda036901bb03ff08c8e3dc50bea500c819310b48864006078bfb866f22f990bca7c5a1a7c0d9e06d7011a908a81eac432003238f5e41c1528148d9a0de406f603a0039f8c8ac100511742380442b813d51c368e1e437901bd40e0a0dfa46bf228e101e235f91b921ba90dd88d27034c836b81aae1d6b05f3a17d10bd805e421511e77437121b911a4e0d2f035401b643ad60be745eb817b11a6c75ac95fc10050c4a1d2203d12150809ea8857451d1db111a488db85f5279dd0c98860618ef06560d0d04d509ed0cde46db21b711a4e0d2e06d701aa81bae05f44eda10a88371289b51a4e79ba0de438de19bca3294563815983ad686a84354a1aa91aac8d57469381a541a5c0d2f034c81b780dc40dda036901b700d9c06ec059d079dd3d1291100e91019080c800c5a433b22f1d143c24d9126e8bea517528bf9190e064003d62119812b4895b095fa36b91b5e86d9469381a541a5e06a806ad01b300da20db6037501b501bb606e4025322ce817f685ec063702d9d178e0bea432b01a19158c0abe0f3ba12f1181e0b9a0b8912bf449ba36b90db28d27069781aa00d9806d1037202ce80b6a85ec08542256c12b4846603d6214483db4326a19bca2df095fa36b91a4e06cc036881ba8167405b545eb8676849b224dd19bc8c87032101eb10cec8466037521bb112b48d27034c8256c1b5c0d570253217b05f3c100117d48cde515ca697512fe22c20ed8a1e381f0c22bc0f01040045f5233790f2c07d103c2a79413c5605e9455f040045f5233791e0e8f9e0793817a409841e504f15836b91b5e8d27034a81b300da20db6037501b50167405b545b3a19080c800b0f033b22fed10368bc7032b02be808f41722090a12f2190c0aaf0a130937445d022dc1f760f8e12b51db134bb09364f300cde8200a1c151c1c86f2037a8386c0de87d7217d48c6e0ff80c9b82fa22f9d0bd489e6098004c10261040151a4e0d370364021dc2c847d11098078ee19bc86e25136a349c0bca06ea0ced1d6b17cf0d2706d71e3b8637a254837121b911a4e0d2f035401b643ad617d218de0af60b4905e63c7506ca02bb0b1f82f2818e40be89d17192d051206d727d2d1a4e0aaf06b3835bc13dc14263e9e1c160c52326e08028beb466f2337d0c8c0bde1108a19380ca40ca6033e033e80ebc077a079b03e5c1f8c0600033d07da13f121f7a020a213d909ea86f146f321bd109b406f206f381bd41cae0e7a071781ce41c1c0cd750f5076c40ad408db446f222e813f60fbf45ad8191416fc8a1f02ed01ec11e1e8512064382f180984211342fa219c0155e0dae46939fab82b3075ad426a326a08028beb507607e243fde84144378a37990de886f206f381bd40dfc0701070d8389c1c740e57039d039e80e380e560707039380e8204f6427aa7df42bf489a7026a813680c4204e4030a03118188e21b210f2216e416ec046e446f222e81f1c76c617d48cde432302f7816b621c6464f0327c0ca0065103e603d7d1efe87b94ed88155414de08db446f214b111740b7e435e23ef90bb40d2707872369c178c08f60b8d064605ef086551d4c07c107c301f401eac87bc4ed88321c0aaa08db446f222e816fca10842ed01a0042ae1e060800893745f52191817bc04ca03c523c5d1e34878e0537815542fdc1db1046da2379117408b704ff02cec12b48ade425f016e016fc85da098221df1428635be126e8cdf50bda22e811b6897f02b6076c5150e054903a801db00f9007aa47b323ddd0a048512053781554190e06360326284e10dc8854c2ff50937466fa191817bc0b3b107b8848d19dc0679034002a980d241db1066ba236d11bc8ade465b01148116e055402af21208097c097b0497016e016fc858c10ab084f90adc349c352485391d9c876046438130909a41001126c889e0757a1d19178c04c20fcb85f4866f284f8427086420643819d91e9e87a843bf21ba914de04c2047b0243c1a4e06a4124f0936466f215100a8c0a8e0cb419e9909a275ad42009a7f0d510cde5097019d90dd48d2706d712bf85eb82f9d1b5c8d2706b3835bc1bbc09ee034724c100cc21ea219bc8b5b108422a1c0ea0076c03d523ddd1f1c8512064381554421e2113433802f5cfdb47d2c17ce85f442f61f44832302f7812fe04c2046f21e010bb42dfa0c8c0bde0bf7076c419ae88de432f22ebc5bf42fa90acc1d6b4326232690d548606069701b705fdc24d919bc85dc05dd017780f900fba42f8a76c43f2e845211b70401449ba2fad19be8bb705df817800bc20cfe03ad01dd40f2c0f8f03e883f1c09520678067b081851c36870e470f2387d400a86f206f381bd40dec06360378837fc0e220e2e071b81c800e540e5b039c039dc0df20714073b039681cbe0e7e020a2105408b404d402372236d0b72097f02b7015a40ad8098e04ffa1e1509f0a0811011a81b90bfc0605101aa307c0c200b7b066ba10890fb488ee10470827918fc05b845d30b16820022fa90c988c9642b20313817f68db646dd2349c0d3206a4034c0249d092a84241037040045f521b891b8e8d270697034981b6c06ca040da2fed10cc0c4e3af70beb45ef031e80b5205be100f21089138c0510461f8188019b68cd742e501979176c852202eaa299c48f42fad0c8c0bde1011a2df90bfc2035460f819140bac0cd74288213843334100509ec84f54fbe857e909a804da027201eb9082887be4289015540de286f4437901bd41c4e0712027c016e8190e2042445d03eed402a064c43712349c1ace0d6f3f5908db44bf815b00a0486360e86864c8200a37dd1bf486f2037a81bc41c3c7d7208028beb42ff01354207604f6420a238791c3ea005422d01bd40dec0c1f06fd039f811b6856e0cdd06460387280151bce0e6f0c7d0beb4afd0181109ec940a1ccd0dae037102f9916bc193217d486360637818e4400a04f6427aa7df42bf484da027201eb90c2807be428901554fda410051c36870e470f21bc81bce06f5037881c501bf40414422d01350fa9c2fa919bc864c4321019000cec9f4405fda303834341005126e8beb466fa191817bc1f89020a21bc51bcc86f206f3837dc0e020e1b03910395c0e740e7a038001cb80e6404f6427aa7df42bf489a7026a8136809c80c4606238646d19b68cda454381f200f9804a8033c833dc0f548f6647bba15b80cbc851202aa829bc11b688de445d016e41f1c85e90fd1a7e38b3747ead1a4e7e9217f69d7a06dba1b710d2a0d2e035c01ad013dc283e19bc8d6706b781ba813dc067646430a0f86d70be7848f812640f0084c204878321c17ce8dae4fa5a349c0cc206bc14b70bea46d7236bd1a4e069506db0367c17f68c6f169d0bde05bd816690bdc05c90ba90937466fa116809a804f6438727de91bce0a8f02a481c504ffc27ec50dc13d909ea89c62bf50401470da38790de406f5037881c141bf47dae1b5c17d2169c9d1d1b5f08960f9d111046db267702fa410513b62045a11b7040145f5a337d0ca40ca6066d239e91cfc86f2037b01bc41c3e1d8a082906f2037a8386c0de80734027b21051135e1812140e856c11b708960ee50e660c0906f21cf51db111b7089602248f06866f236b90db28d27069781ba80dc87a82126c8cde42f281798f24424d917d48be642f3012990d5086a943552349c0d2a0d2e036f01b880da406dc0326244400c0c05a0062d230b85b342fa90da20db60f440b668271041485f5231380c520bfb46db21b711a4e0d2e06d701b881bae1f1943211f08866f219310c721ee30ced0d070be90b3a16cd0d073ddf0bc70ced0d070ced0fb642df1e6985f3217b016bc0b4e46cf2349cf4542fa919bc862905fda1b711a5c0dd73dc90be645af05a4849b233790d5006ea033b2179417cc85ec05af012990b4884b0036821a191a5e1bba0c2c1a3a0bd22f9a10fc8402087d0abe12cd04e102ad013d53cf8143a19bc86ea0f71875c833b42f5c5f3c2fa919bc8606031c82fed0cec8c2e05eb85b6836601b441b6c0b3a3d13043110370bea466f219000c840c8e05fda19d9181e05e5169f0400466f234dc1a7c0d9e046b221ed084c1ebc05f3217940b42067645b3a37590d2a1b4a126c8bea466f217b016bc04a643552355d1a5c0699036e01bb017f686764607817942d2424d919bc9e9e45eb817b0094c86a846aba349c0d3206e20376019310c7219da17cc8b4702d0819310b6a9e670dc506ea46eba349c1a5c0d3e034b078b846b42a6c4fbc1560347433790c84067642f482f1c5f3479b82fa479ec5f5430b85fdc1001126c846002309ddc866f219080b64067645e70be68643817a42dac5028717416d10c988c2e03030bfb85f52337919348c9b432001908f1ec24d90be8895f092b0936466f21aa00dd41db4094d1dc2045d1e43869386d1849b233790be88be742f202f1c17ac05ea3c910d27069781b643b9405f445e3878e85f3c36b90db28d270697836d80dd406e43c230936466f277280be88be745e3817b017ae04a6433b2355d0d321bb2349410023c3c05183c6910060db9041610370641064302fed18dc19da17ac2f9e126c8cde435401ba83b86129a261210523c1c9df70ed8a16b10e0a86f21c9f0400421a010c040dc24d919bc8d26434b2349c1a5c0dae03550375c3b9405f445f3a7710253415f816ae87284394a379c1bde06fc038b077990ad80adb0a0509870262895a88881d6885e381a3033b4237d0df88de7038a01ca00e627726094c8479092b0de70e050400424aa125108f409071037071446f3870e8617018582e9436b91a4e0db60e911dd7869706a685ef013183b628bcf4382a1bc83984387827ac1768131c10873b5d0dae436ca349c1a5e0db6037501b90eb44146046fc1aa83b94129a092884ba17cf0401427b213d509ac09c7082904a64453081b8200a223c110c105217d486d8436ca34b81a5e06b103720277913be8c9b464d21868182c2fee0bc817d217bc0b5742d6274480afc2f3e178e0bda0ced0401444b01104088c04144378a1bc81c2e0e27045d014600a028502454f84d985e70676840da243824a424dd098804c612b5040148368427020a410050932870143812381d0de40de7037b01bc40e0a0e2e039001c501c3e0724020a210543b1a1d9242dc82dd816ee07de47db22bfc59bc74b43b123eda0802883b041f9d2982888289c0f4a84d409ed05183b0b086702c285928a7585928eb8a760109a804d80ebe07a5827b040490f4a8a9f029d07b882c3059285f5233790c820c8605fda19d90db88d2e1baf05e50be904014e97a266c083c1d60026a07a5849b213000982129a17d48cde464da32690c70063a05fda31fc33b424dd0c581d380281274480a940acf04ad225bc3a988d2706af8361c0dc409db45672326909b4050602870f5e8200224d919bc8d26035401ba8103684a644338277d0d628d2e036281b601b8e0ace464d234680cec8bce0be90936426001304094c901743542219c1a4e0d5f13bf045a0a03042a20b704014e92a1084107c0501456b8a068335274606e3c2e58e88c17b025342ce82da42fa9189e6d4209ec84f4428b04e9834a8d9f8423881b8cee0db686d72673036cc34b86e7c1b911a5e1b661a5c1b6217ac129a0aa42b7a0aa4140a0b348b3745bd8b17828c84f68372234bc0bd206d917cf1cd80200a12693a000414447f81ec535b6979f20eb0dee46f781cd483ac1005126c8cde42a2015140a8c0a8e074f81d441dae0eda078d83c780f8207c203e483e581f2e1b4f0e27a189438c40f3e45138722039b2853807bb241d51ccc8734439aa1bc80dea0def03809b618e6b1c868380a1bc8e45c1005126e8beb4483016e83944049a4e45a1bc81bee0e270e56810511bcc86f446f72379c0dea0def0717838380e6a060443028306c183c1cae07bb272900f528a2e0836a16f80f8c9a7e052ba6fc912f4046c0d00895a828c1a07883aa1cd1285c86f50517038380f529adb07bb226d836a6295e0802893745f5a1c050e048e0643790379c0dea06f10382839980df20dfa020a2181108b40c1e03070108908fc095a428c10f1873310758200a40a049bc16e82420721631dc41d60a30720e1a4c206e126e9c7042ca071d1122e1075473321cd10de406f506fb81c041c1c08db4824849a824ca21790e0286f21bed040145f5a41c911bc86f206fd239980dea060447030391c0c1c0499442d85988200a24dd0a32130302dd04a0d1ccc87344a1721bc80dea040e038083838264c049949080245c3410236e379088460e2503cf90a3250e617d68a270e1b03dd9123604994380a1c110de40def073301d001cfe0604466fa5fb80cdc8cdb432d0331c67fc2fa90a701c05024ca241838488c4f031502fed1b6e869506bd0295d136c07a945170421d0b72704a17d69c0d44db026ec0f528a2e0843a16e40b7c07c64d3f02969197c1c124302818111ccc99190e690bea45fda36d91a4e0dae22790400452ba1af11af48d27034a8357c0d286a8e17d687014703a1c110de406f606f7838b81ccc07400392039fc0c08905d030281f1916ec1bd909081be785f5226d8137607a945fda28b81b6c8d270aada1b8818fc326a19be97ee03372336d0cb40cbe067fa347c1a3c1ba50296226d80f528a2e0a21040045f52313c17f68db646dd25fb81a4e06990337235d80d300ca7032e0206d0f64899f0a3d040145f5a14602870142e027a818111e7c8605051386de0371a0414420a842710b0005b902df02dec0f8c9b9f07bb26e54374a0a57429622418197c04994380a1c110de40def03a0039fcc8ac2fa91af49a7e434a8313c1b6e2fee35d21adb4d3b81c150e0c86f206f381c880e420b170b35040045f5226ec13740bfb440da36e90d321a620de28de6437a241b50de40de7037a82dec0e020722073d01c840e82049945f5a646d2fdc066e430881669174e2c5e08028538029d03dd90f649b6d020a21bd136bc86f503a097ee847f842710b00049a45bd9ae985f5a37b936bc0def039a8604847f023fc813438381bdc1adb08290cdf4378a1bd1323686f2037a8331c1cf40741067fa1968337435ed1a5c06b92609062a17f704da0d9906cd00a300beb4cf6050b81e7c8604451386c710a70053a07bb21ec936728701438221bc81bde0740073f9b258200a126509348532047f991c828c050b883ac100517d6885a024ca1c050e0886f206f7839980e800e7f03022146033d80f3e451386c710a7407b2483a85fb80cb819ba08028bea45f5a6b050c4a0c4f031502fed1b6c8db746dd2349c0d2a069906c3836b80d700d7a034c02b3909840eff42ed06b4035e4885a0217012650e028e07438221bc80dec0def073301d000e480e7f030225fb80b3486110cdd04014d6b26ba8082886f14c8da1bc80a646b46229842720e028e07438221bc80dec0def039001d000e480e7f0bf70166919b68665162f0937424ca12690918047e12b50f7642742295d0e18890631db0701093304004200a2fad188c191b0d6101051082a081b498201ea509cc0f7642450a5784e713278d2a03bfd35428df746fd21bc80dea06f1038281c801ccc0e060723841d40bb40401449ba2fad0932849a442d0105121388420023f02dec0b34895a46238246858bc2779344a276e08028beb42dd068f034b21a6a04ef2276d34f085fe062386a2811be996e4378a41b50de405d8071f81c880b32883e045d05818200216f80f8c9a2e4212069f814ae0f76427301ea5241a4c121a4e1b8a0d788d7a469381a540dc40db72611119234eb048e05d70499849ba237911be996e46f321bd11bce06f5070d038383412273e17d48d5f4358a349c1a5c0db606e3832691936864005fda31bc0f8c85be045d08df85bd8233c46f42fad187c1a440d24230783024100109840ace46c3a1b151a4e0d2e069301ac413bc8432021b081b85f5a69100c088c1b347f07354a17237bc165c0dee32dd0beb430221838d0dc1005108c0857046f216f80f8c9a2e04eda357d0d628d270697036d81b8e4c2208009a240984236d91b748d27034c8357c0d306876105e206e080086e246e3a349c1a5c0d2603588206d105e277a126e9a004378a37990de886f206f381bd40e020e27070d0383809d089cf4d03a2cb811bc88df4233022dc4ad424dd0932849a42460256912ce04b4140f04014cb721051165c19f0437901c140e1809cf49e8044350932849a437d24fa10dea1c560e020e27024ca4fa024d413a832d006320cb50677d33c807b244d39978853b029bc1dfe98ec1eed0a6f1eed19c80cc08676ccecc349c6d7416e8330a57ea204404f6481d816e830ba196e477fa16f8098407c645672361d0d8c8d270697836d80dc84c2217d686050cdc813d91c36985d037903bfd1ccc04c2030222b39138c0d874c7b87a98200a2fad335e8df7437901bc41ccc060442728135020a4100517d685ba0cc9a271809c804e5062301ea51eec9647420f010510de286f4437901bd41cf407410bf70336d0bb40eff42610243c159c8a5749c20d8785f5a18110e6a8def06f7065b90b7c07c646378326d0dc48d270afd235bc994c2fa909c407a949a3167585f521850138c0bfb4c7087a984d7013580c0884e508291022027b216e81c3686f2037884648cb741b1919368d2f0dc90401446f2237d10ae617208029964126f0401449ba189432a2851203d4a1388138c15fa0811013d91c36870e43790379c0de20705038a0105108b408db42330285cb04c63480f52840145f522fad199c19034c95a17f80c0a1859469381b780dc40c5a430a864b81dfe8539053b03dd90f6489c704d70197009ec903b02dd01c390828864c46f3816000c6c0736184f185d0c7604c1c27b4100517d69914077fa61740bb418ec0c79a13d91eec84e50623029bc0f6484d6020a21bc50de886f2037a839e80e8217ee19b7040145f5a14e414ec0f7643d92271c09c80604473321cd50de40def070d837b809ec84d608290bea4c75230380c1018fa077fa1308159c98f71b0f185d027b263d51a4e0d6f26090d76028f111f8200a2fad318c8604442d0399926c81266138e04e4318d185946938361c0dbc0ace426103bfd31bc911046dba1a540d704c1217d48c5a430a018540c2c18c64507a271c0d728f764697035ec2964138409c409c607bb263181dfe84c2029c82b391b0e8d27035e170d8200a2fad30ba05da027b250b80c0889af0309010510de286f4437901bd41cf407410bf7066e827aa386d0e1c8e1e43790379c0dea06f10382838b80e80071406fd01c7830dc98900c2f2130809f217f845f52361d0d8886c646c72349c0d2a0d2f034c836d80dc006e4036d02fed0be886150a88864c85f521818181c06080bf7061741dfe84c20c41214e414ec0f7643d921568bf8c1005159c86c4436321a541a5e0d770372014780c9887b2463f0269c153e155b456f211900a180414422d09ff85f521ea530c486060c2e83bfd09841814056721b191a5e06e4288f185946938361c30b60eff42ed1438822d041482610605056742fa91ade0db605fda1854185e283e17d487c445bb85c281dfe84c20beb85fec0f52983d4627018a417f68db646dba349c0d2a0d87035c02b39302884da2609040145f5a60a0159c8539053b03dd90f64981444d381368138e04e409a3040ec2dd284144302811680c0895bd2c8f040045f52361d0d8a86c64693834b81a5e0d2606db01b280dc80c9a464da190417f6860a05932219810dc206e126e8539053b03dd90f6489a7054f813c91c36870e470f21bc81bce06f5038281c440e800714038f013e02fdc09ff456f222dc156c256a2fd85e76159c8d2f0d8d0ace429c829d81eec87b242ad05fb8153e2b7a12b4846627430cdf4349175b82002136809c20f76429c82b391b0e86c54693834b81a4c06bc035301b2814ae8486040da21b8092a88370ba48b2685f5a14480f52979d4271027182bf4179e422d05804126e8beb432302f7811b688df446781198142e17aa437901c140e4c0e6604ad216780c08855204ffa1c510e2a871646f381bd41bde070e039601be80e5204f645bf2306c0c1c0422425a8b5a849ba2fad1c360e27027b2140513fe8c1b02a90181112b490230e6910400803177a0bcb813c909ea84d50317175a8200a24dd19be864605ef0386d1c3c86f2037a81bc40e0a0e2e03a0037e80e3c0e5a020a2119011b688de4aada22e8116e0b7e44ad24e850c88055c027f16a8849ba337d0c8c0bde026a0116809e48e1b4387238790de40de7037a81c140e80071406fd01c781cb408db446fa233c08cc0b7e44ad2154813fe8a074286031ec15bc869119ff0beb4302256f4126e8beb4302257e91cce873442320379c0dea08db471783838116e09fb273d04004200a2fa90c8c0bde0312831380c520bfb46db236dd1b748d27034a81a640d480dae06bd01a600be885e20b86813d51c36870e470f21bc81bce06f50378837d80e0a0e2e0385037e81cb41718020a2211808c8081b446da23792ab6886e045d0125116fc89062b150400449ba105408b4081b446da219808cc049544ad223b8abdc441d09c2090f1eed0bea42480510d2be484da0b7121894189c062905fda36dd0d2a06b8098201ea509c409c60afd0100509ec903b070da1c391c3c841443790379c0dea0705037c81c281bf458aa0dc4326e17d4930445fda1ae10d2a36de09ac09ae2bed0401449ba2fad2c82169944cd8135009aa09a703d925a99138c04e503108311c09c807a9420a23dd90de28de6437a229bc0de40de7037a837dc0e020e3a072b839581c1c0e4e03a08591d117408b704ff02cec12b496b1445f025e8141c892e46b7a23b81a4e0d7614770937466fa191817bc08de45bf216e117b604be067fa1a4856f4100517d6864605ef057e90c088857073321bc81bee0e57046f247d046dc10052cda88ba022d05a242d188df7437901bc4082884e203d4a4d18b3ec59100f5293462d07040145f5a30f809ca04f64a0584148200a59f50de41671046f248408204100517d48beb43788399808288604430282fed1b6e8695035c1329832302f781cae0b5b16fd165d4b328236d2c8e07a944e30285c08cc58de17d68df746fd21bc80dea0e66070f04fa427b4100517d6964403d4a591d1bee86fc46fd21bc81bce06f5037881c441ccc0714070f0105109f004f64272814051836181211b688be09068a0e8200a1388138c41020802851203d4a1388138c15fa0b03a1198142e1040422d058402c5204f6470da1c391c3c86f206f381bd40e0a06f9038503968ac4c2fad2c3886f2037c01c241c4e0e570280a562518360e0e430221bd439a424dd17d687050733025690c0885520307027fd221a8715437a86fa849ba37dd0df886f206f381c140e28095a42a909ff8200a2fad20760414422d0236d1bee8dfa437901bd41ccc0e1e20690bc60be9040145f5a135009aa04144302237b91bde1cd6080084014a44057050a24056602b201ea52bae84d4026a8269c0f6494e70979a5281105c14ea0878210511aec8464069384bac11b688ba09ce07c68200a24dd0c8c0bde02792386d0e1c8e1e43790379c0dea06f106fb01c141c5c06f90385037e81cb41589020a21190ac9455252af48d27069315bb86fba1bc87334100108028beb4ad42266c09a804d504d381ec929ce12f3440da20b829d404144908054040c0886142a210401449ba191817bc04f2470da1c391c3c86f206f381bd40de20df60382838b80df2070a06fd039682b12041449080236d11bc955b445b822e812b48b7e448b82dbc42f41005126e864605ef01168221a88db446fa1080119e046605bf225690b50055212dd0401449ba35d81b5c0dbf03710326919368c7e031b013e42aac04f2470da1c391c3c86f206f381bd40de20705071701c501bf4155b4908011980828895a422d01548503c24dd11b68510445b815704ad4100117d4899b026a01354134e07b24a7384bcd2940882e08782545051fc1ea52a64845a026a013c91c36870e470f21bc81bce06f5038881c501bf404f80280a236d0c6c08be064da1b891a4e0d6f229304004200a2fa917d694be44cd8536c09aa09a703d92539c25e694a044170106029d404144908053c82a0206044a882349c1aec0dae06df81b8821e08a3f464da15940c1205f445e30c7785f5235bc1b6c0bfb4317045200cb008db451fa27ec11740d7743e321a541b8c4d8e126e8e66439a21bc80dea0df7037f01c041c1c08db445b82569122e092e42ec848285f524d190c82061c064d22c7d1b8e8d2e0d9514e317d70bfb46938db68200a2fad108c04144378a37b90de40def070d81cd420ae13d60d2a35de0800840145f522fad28128638063b0530413ec94c4442301008082894110457237b91a748def069381cd41b6c0604430a0bfb820024bcd082c528217d486b64a538d6e8200a13c91c36870e470f21bc81bce06f50378837d80e0a0e160388839980e80071406fd03968082884f809080236d2936237a1a4e069506db0371817f68c9a430d134682002206d10ee8d2646938d37849ba2fad19be864605ef022dc1174095a45bf2245c10bc858a05b70181112fc8abb0567833fd0c78140208028bea4312831380c5204f545fda386d0e1c8e1e46db236dd0db88dba43790379c0dea0d27034a834b80d3206f1038881c501bf40e5a06d701b880d7006d206cd81a6028bc041442f482f9d0be2856605e3047f40f8c88ba11b70400420a8206d0b0a145603d4a144809a8513208b4064605ef0237d11b688be046782df90bd20b3e246107a9427c011680a0286360643864c84fb227dd18ec22ba17d4942f4312831380c520bfb46dba1a540d701437027aa4cb0a114136826520beb4a11050b809ec9304098c87a989df94058200a24dd1ccc8734439aa1bc80dea0def06fb81c041c1c0dee282d0401449ba386d1c3c8e1f437901bd40dec06f10382837e81c0e0414424ca126910764f461c3613d608028beb44d783078082884f54378a1bc870dc27dd19368d6e434a8dc68200a2fad220813dd09f52135009aa09a7020a218110f6486f1437901c040932849a4483023b8278084da027203dd914de0a57487821af11a4e35da20b22fae187c40ce126e845a023f0236d0a02897a050b8256909f08e0f437b0e268200a24dd1ccc8734439aa1bc80dea0def06fb81c041c1c0dee21ef047e21e5040145f5a1c050e048e0643790379c0dea06f10382839980df20dfa020a218110c1c44360c5c13d6126e8beb442304cb027201391428901ea509c404640279213d511b684d5045b827ec274286f2038081265122e095a4383238391bce06f5071781cd0143c8c3b0c0909374382838b812b4855c1437040045e3017d11b5c8daf469381a541a4c0d77040da23e8878448409c1c100517d68df746fd21bc80dea0e6607030126510b404f248d104f5869386bc85f5a237911b6934109aa813c909ea8c1e0200222e813f609a703e321ec926c686e246e321b911a4e06950697834981aee06d9040da2f1811f405f442b290f0824d239990de41c0617d48beb464da326918de0c7e05fda18500c82060443d4a399d143c8de71c5f040145f522fad09b4085a027101394093287a94380a1bc81ccc0604430282fed0c820c9a4507a1b891a4e35be1b6c8db7469381a540dc406b8064d231f80c8c0bde05ad84ca4190e04f243d4a22e813f60b7e450f2395d0de438ba1c36905643790705826d0138826081ea608028beb428901ea522081317020a237b91bde07350941813d909ea84d504e30604849ba138808c804f5446da4a0d116e0e66439a21bc80dea0701070701265122e256a23102faa1eec8a6f04d707b28289112c8200a37dd1bf49022437901bd40de20e6607030387825060499424d213d5107e085a082911510955228980acc05ba02ed04b283e2449d05f5437dd1bf486f2037a81bc41bec0e2e0733038780800840145f5a34981abc0d6f035e0206d082a041448a42119009c404f2426a818110c280c3b030f026f80a20885e42ad02418882c1001256a12bd46938349810368579059321b291a5c06d802f48be7870d84f28364036fc0dc40b2648da815d80af00c77192d040046db236e91a4e0699036401a60164c8579103706f207331283820024a71082a081b469321a611a4e0699036401b881b7405ba064d248e48a6c100524628df746fd21bc80dea06f10733038781c8e041442dd128f827286048200a2fad250007c4481124648250604f54217013940b328c260c090beb4318831783024100117d49270092f032690dc48dc74693834b81a4c06ca040da2c990b24857a02c20bfb8200236d91b748d27034c81ad80d900dbf037101a60164c8c9b440da107015de057a020d027d863bc100117d48beb491ca1b210d9286ca469381a541a5c0d2606b7834d81a760dc7040da452119368579092182fed0c280641030221ea5183c04e209e50bea45f5a1814182c063806378181108b00c3e089084f2820022fa9164c85924917818641036857a17f705ba24450b3a16cf0bea469321a611a4e0699036401b881b740592464d2326d0c32060a17f7040048eea47c4242008de48c901f1124168579040da34990d308d27034c81b200dc40dba08da8c9a8232047f50f5291e01adf06e21935040042c602c990d9086c9469381a541a4c0d6f069b0206d23fa08db48fe08de845f114b8229047c809e48e1e437a839680c8c0bde05ad822e85bf4266c890c100509b408570271023790f52919203e224790164c86c84693835bc896410010af2081b46932349c0dc40c8719350401420a21bc51bcc86f446f721bc81bce06f506f781c041c360722038001c841c1c073502002469810368d26434a21a611a4e0695034c81b200dc406b806dd03269193691b0426d046d40f888bae08c90237d22c6237a17d48b2642c9215e00c322fee17d48beb427aa13c9183c0604430a0317817f690cd0f890beb48cf2468409e48c1e20af0beb4278830f881dc13d909ea899b026d045d011be88db445f04610232407c442bc8b2685f5216f80f8c913c46d721b651a4e0d2f06db01b9019348c9b4320031bc5fdc2fa917d686c843652349c1a5c0d6f06db0371c141c0c9a43d4a27180c08864003028bfb8229045b80f888579059324594364c2eb822b211604693835bc22c608de489e236bd0d2a0d36224308be08af828383d4c1a68890c24dd08cc04e1048f8256912ce24ba17d68575057b81f190b7c102e02cca311c58bc1001223c081b4895817683e2416e489e411900f528c870a13040146fba37e9227086f2037a814480de20e1e03d4a105109c413d60b7c07c642f482f182f8c10051bee8dfa437901bd40de20e1e020a213d509c404da03d4a321c507c2fa916ee0c4e031482fed1b6c8d270364015e4160c1642107488fa04d387b285f5234990d2c86984693834b80d3206c80355036e80bb4103e0854218a45fdc2fa90c4c062817f70937422d0108911b6847e0233095a826d0138414ae3dda08028937470da38791c3e86f2037a81bd80de2070506fd0381c20ac0499424d2105108fc045a04ad225e846dc266c134e0a3b0f650936466f2177017742f9a08008bea422481128201c8a2708528431810368d26434b21a611a4e0d2e034c8356c1abe06c8037101aa81b7410a8485602ddc0c580c9a464da43310c142c9a17d48bfb430d013b913bc853a134d040045f5211240894100e48528206d1a4c8696434c2349c1a5c0699036401b880d540dba085422ddc0c580c9a464da18e021580bfb430c8592849b233790ce80675094d093643ec81f102534100117d4857002b881f041f369005482da349c364410052122049a47032381d0dea06f606fd01c9011be883e166f0401441d8108011be9077166f0937446fa237908b808c712b50401483e012651c0c8e07437a81bd81bf40724046f210b059b4100510ac085b046f22cd91bf486f51c8f0beb462f8316c302410051bee0701046f2215824cc1bc50de886f2037a837dc0e020e0e024ca1269126e88df446f2259c12f4256a16ec0c76193705be057f0b3785bb818b02c8c13d90c60062e0c090401449ba38791c3e86f5037b037e81c0e0499424d22158122e08db44b3895a8200a1c041c360499427b213c90c5c085a081d8414837b0e1f82ed040c9189c1f1217d686f146f721bc81bde0e1b039a813d90c6018120bb407c445bb816102c941005126e88de446fa1194119c08b6022e0105112b486f4437a8e0e85f5a37dd1bf486f2037a839981c3c04f64279230f80c6218120800893643e483e9c0fc0402617d68cdf4633018d428041001126c8f3e03d003d1c103684a6434b234b835541001126c8d2603540206d0fa0129a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18782 22877 == neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18782 22877 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 7 0 (by decide))⟩, ⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scPropC 12 0 (by decide))⟩⟩, ⟨(sz.scPropC 12 1 (by decide)), ⟨(sz.scPropC 13 0 (by decide)), (sz.scPropC 13 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 14 1 (by decide)), (sz.scIncC 14 2 (by decide))⟩, ⟨(sz.scIncC 15 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scIncC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 4 (by decide)), ⟨(sz.scIncC 17 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 85, 87, 88, 97, 106, 113, 128, 145, 173, 193, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b42 b43 b44 b48 b53 b56 b64 b72 b86 b96 b124
