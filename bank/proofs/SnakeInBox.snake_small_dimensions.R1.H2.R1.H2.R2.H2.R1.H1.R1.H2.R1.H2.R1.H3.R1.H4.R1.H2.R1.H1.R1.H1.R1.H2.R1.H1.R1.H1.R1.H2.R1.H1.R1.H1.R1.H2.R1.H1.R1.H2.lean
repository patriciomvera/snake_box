import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 25840603750407)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (leaf 122713866609000723063652486))) (.fork (.fork (leaf 122713866717087114120544390) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 1351717)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56628003266567) (leaf 56628540137479)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702948603344208010) (leaf 61026049777679))) (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565646)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (.fork (leaf 64324987412517) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702322458773)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65424633258007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719541)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138589) (leaf 139101174472885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 1646665) (leaf 57729259970569)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (leaf 59929625468941))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131406606491851) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 1744981) (leaf 51132995624981))))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 51132995510293)) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237781)) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (.fork (leaf 65427317907539) (leaf 52232641470487)) (.fork (leaf 65426781003847) (.fork (leaf 65427317907527) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 136903762026697) (leaf 136903761928345)) (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397308512430458568856) (leaf 1794139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))))) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 16309330147) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 16309313731)) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 128108608643239) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1941613)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (.fork (leaf 62129722695761) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 16980599027)) (.fork (leaf 17114816755) (leaf 16846315739))) (.fork (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889919) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4309257) (leaf 4227341))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4292879) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4276537))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4292927)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227413)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (leaf 4325757))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4440469))) (.fork (.fork (leaf 4407703) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4424101)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4424105))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4407727)) (.fork (leaf 4456879) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424129) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440517)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440557) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4456951)) (.fork (leaf 4424185) (leaf 4473337))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4407807)) (.fork (leaf 4456959) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13825064971)) (.fork (leaf 745483) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 9664159760) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11274616851)) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (leaf 1597459))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (leaf 745491))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11543085091)))))) (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13690830883)) (.fork (leaf 13825064995) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1925155)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 98967723868206) (.fork (leaf 11677491246) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 12080341044)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 12214558774)) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (leaf 13825065019))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13825065027) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (leaf 13825171534))) (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xebb0fbd4d0a63e160c8b1c14c23cc13e60b1b1014ca0246f9216dc97e4cde2415d137c9858e89f2649920adc9de4c7b941a312bc986ce82b7267930cd3140485b7415ba0b1d042e87e7453930ae9041982d2c7d930bf30fed4bb264f2208009b64c2ba44d933c01064d4eb262e8217809564cd32415d132c9866185b0c79930b3d0521820ca6993179d056e4932619a60a4b06ed8c32640120ae89064c200419c20be10bc04dd2648c20d4093a4c20041bc208e10bc04cd2619a61f730b79823cc3de60e1b04a585f6c501216dd056e8b92660120ae89b24c35642eb20be89d24c7bcc2fb608329924c2c7444931fb304194f12615d22c49864482aa268930cd314108328c11460953072985ccc1b6608329bc4c200415520ca90744833242f0123898f6e821b4177a0b3d12c4c23f43efa1eec94c4c386c11e61f1b11388c4225d130ca91b44c7bcc3f15268986f68236455132b411fb84ca261296280905744f2262f320ba89644c7c2c191608f304f98292c4811308986da827b412193f098bda838e41a920b209384c3004100a1ff9071c829e41a813d09857485f442f01350986008394417220d409484c5c741a3131098f6e8346c16361ef304f985f2c2eb616f90f7c8328c11461efd1a04c29f416792409857482c6c5013171d0b6e4c026163a2009862e820ca7fe30c9d04194bfc62f0237f18f64832a24fe31fa905ac87d6417d133f1860087ea465e2348105ac87d6447a20be9067d85bec2e760abb05a3832ec149a17b506a04cbc618021fbb043d85cec11760b3b0ba38350461e317b50598829327ee30c011a208fb041a812771873a82fd276e33de105fa4adc62ee20c8499b8c2c741d6523718f6e8334c198616c312b8c2cf410660c9b18b8c7bcc2fb521718f8e85b727ce30c59052c82ba26ce30b3d0fa1820ca74e309531538cf6c416b53271842e82ba244e31edd04818c54258e308050bfc82e1416f138718579827aa50e30cf10b78881c63e4217809fd8c2ba4196217809bd8cce443e3527b1870d88e4416352bb18bf285c6267630d1b07298f6c63de616da96d8c7bcc1a3535b18bce82ba24b630cf9065087be253631f8504024c6c616360adc90d8c24342e760a469758c30043f5209dd056985e8c3f4608630fff85c7c1d3e30b105d4883442f5130b18600835ec16f608fb0b9d822ec1b760b3b04c38349c1a820b53072482354138939319718835ec2e761ec71120837ba5c630c0105d485ea448620d4107248307c3e3e215116088890248631fa9065d826ec15760dbb0b7d82f1c4482099f0f8f830a418920be891e8c30047e021fa896e8cd244448135d185698c84411a61f530b7183a4c1a653ed1840087b741d720ab9059e85e0465a30e9b1168c2fcc1be53cd1855d87c9c642134d184ee826ec6ea20dbb05e383af241a30c290624839246e013751856982cec197626910b9d82aec1d260a270f93834cc2dc608d294a8cb18417d131518b8182cf242a31fa905d485ea41852084905f44e9462df22b91067c4c94611e6095a9128c34b478a317710bf84b14610020e5904aa821ac18d608f30f7987dcc2f9616f913c8c5b843fc2178095c8c23042f01339184798386a472308f304f987c6c2eb6386092c8c24e41c722991875e825e41a81219185358328c13e6175a9b48c35044d230b3b065d85cec15760a270f938b24664221f529a48c7b1c64c20ba89c48c300413ba211106f68201475c20ebd069c835f41a820b3b065d85cec15760a270f938e446642208d29488c35041a620be89088c37b46dc13e118f70820442f01361184e0837d24c23175b04aa827cc14d53211856985dcc16e60d329608cac041b8d34118bb185d144bc209529408c2bcc15b5301184ad8328a40230e39049c89f825fc30abb06e34df861a3a16dc93f0c350477c30ebd15f0c26ec1b760bc691f0c5cec3d8d3de18f79823aa5bc30b3d1af0c23cc3e3525e1856d82bcc115529e1840085e0416223ee18fb9823cc101536e191308fd824dc30d1307294eb8618021fa90f638371c178e173b055d836ec3f760d7b0b7d826ec72c13f61860087ea41c0e0907068385cec15760ebb059d833ec18f61f7b1cb0c3504175217a90610899827cc30af306ad4b98610fa09529b30c23241751266184248ff0274c317a90f638c9862e760d7a9130c381c73022c618b9d833ea68c30ba91230c20a417d13861961087b7250c30c010fdd831ec6602173b055d82cec3d8e177b04838ea84175217a91ad0c7fe41c42096106a04a68645421edc98d0c350c164521a18f6e8254c1ca60d63048982cf2754309dd0fc18360c1d7922a18bfa82fd4116a34a1853a82cf2494308010f6e85fd417ea2b210b7e85e04116a0b3c9390c24b469013b2185868233256431edd0fb9837cc11e60bf30fb58256c1d360bf504518328c2dfa0c7d059e4d886744208a29310c256c11453a218f6e85fd417ea17350b7e82cf2584308a306518230c1c860b3c9410c7b7414060d03059e4ff0617d217990f784df0619a6081d060e8337257831edd059e87bf415f216f90752828e24b830cd305e985f4c15d131c1865f8217c15d13ec18600893042f52177b0fbd82aec1d760c7b04a387fc41442090c9260c3004184209210ff88a90412193f418fd487fc42fe21731053882fa256830c011f2082ea42ef61f7b055d83aec18f609470bf8839841c193e418600829841ac217f107068a90618f60abb07234890613ba0b83074183af268830b3b065d85cec15761fbb06bd85bec175217a913c0c7ea43fe217f1058c85e6417d13d81859682ed4121935818bc18260c1d793981860087ea4120e0d07055d83aec18f61f7b05d485ea414c208290f7882c6417d13481860087ea42fe21ff104b882dc47e030b310b988dc061a820be9065d8ac06157616fa9980c27743f760c7b0b9d82aec3d8e09070402827e42ffa1f83075e4b80610020d2f0b9783abc2f020ae90b798f0063de6094a9600c39bc19de0ae89200c20043ee60a4b0bc08377c15d1) (ReplayFast.packedGroup 6 0x375590ec88d5444e2286505618cbe246ab1edd18ca82b0c118608231a2a8334c50420c9b0f7985f6c10661f1d175c4e95618021fa9068482c241b520bd6962ac347419b9345596ca85ef4177a3c65047987bac1a3a215897cac2004142a0ca515ca4ee5610060ebc95cac2b24144a0b9904d082ee25b2b1edd059e82a0c3e3608f306cd4c6561a3a0cdd042e89e925d2b0d7306994da563f0a0c56934ac7b8c11a53a9587038ff141a0d3295840087b741c36091b058d8a4e411e60af304f987e743ee60a4b05f587c6c1bb6093b0fa58322c2eb61f2306de8ee64167a25d90558826c45b521f7d044685e0415d216f1053987d045f313c15840087b7419a60ac304618208c71ca0e1b048d82c6c11e60af304f987dcc14960ccb0f8d8376c13d60c3b064585d6c167a08331bf487c743fa22da904188d3142f020af10574893a41d2a08a105cc4e3963dba0cd31f3282cf42f7a0bbd1e32823cc3e161eeb04ad884943e3a089d1d1c820cc13620cf1143487f444bd13e658f8d8326c11e61ef304a585f6c414a3c2515124f19619a60ddb172c820cc3e3a37589432c7c6c193608f30f798256c2fb638d893d2c367444713ba5859689a22574b0e1b175285b72474b2821113887eba5b4b0c0104ee8f604121a0e0d075e85ed415ea0d409752c7b7419a61f9b04ad87c8c1b7a33249152ce66419e13ca586998c84419261f529252c300413ba0af50ffe8da42414b09b11cd482ba25e4b175b04f982c6c77893b2585818380c1679332584598350a464b22711968883225a4b1f9d056e85b7410ba28a89492c234c1bc60ebc9092c7b7476f21f2304c68230c2f7a0b3c9512c334c19ba1f1d106c4f0963e161eeb070d833c41062356904618208c49d13fc58b9d83aec164e092716484ef1615ba1f9d042e8b712478b1f6307594f7165cc20d4296e2c256c4b0a25c584798a2a2738b1f9d04194a7162d920b9898e2c5b0c1a2a1f049f62c2b7450120b1d1d6249b16165a1ff09d62cb8a419a52ac593f889c82658b27f906f68203c2ee2088e9a62c7b7414863e7906514a31618b20a59072c8900411e6080b0fb582c441be92b4586698256c4b0a3d4584798b5163e3a0ddb0419495167ce20adc9ca2c390c5bf12945866983a141caa0add0fd98d91613860833072d82bcc17b53245840087b741c36091b068d823cc15e61ef3057587c6c121609eb047585c34167a0e43058182cd4171a17f50ba0830c24b0b095b0bad823cc13e60a4b058d8f9c42db936858f6e87bac1c3616dd072a8f9c412960d4b0f79827cc193616eb059e85c341c86098d0bde8328a4e0b08f312644ec161c860cb504c64cc164a0a0add0b6e822743e3a26049282c7b741c360b1b0479827cc3e36175b180282cf24c0b1edd06698932411e6095b180282cf419361ef304a585f6c6191300585818390c16453ff9844e893225ff308eb1bfcc34d413e927f9845f85dc43fdd2bf984ea89fc41aa63df9979c833ea5bf30b0306514d7e61caa3e71157c8228a53f308f305c54c7e610021ed1040b85e9c1a3a0e591a3c85b7255f3325105254cbe615ba16dd042e8e8e259f31edd072a8f9c43e4608a304a5836f43de60c9b059e4dde613320d0493bcc22842f013b79870d8256c19ba0d4d0f914f5e63dba0cd30f9182b0c118608331d1c82cf47cf30bbd07594b9e611e62c789b3cc334c10560a2b06ed83014106616c305824b1e61c360adc9a3cc7b741c36091b047982bcc3e3609eb059e8390c2f1927b9870d85b727773178d15dcce1c4123533b98b6f85d4416ad3db9859d832ec1376173b055d836ec144e1f2705e38eae25d7328211b5cc7c6c4d7333910b6e4eae613ba0ad313488c84413260a93046983af42dc60d32945cc35041a720ebc905cc2e5c2ea217b6979cc5cec144d37398577825bc3fee09ef1c9c4cce6170a086e919ccd4e42e1e0d510bab4d4e63ea217510bcb4e4e611b23890949cc334c1c360b1b0479827cc1bb6175b15344e8e619a61f1d044e8a72244731edd066e8227415d20a4b07258252c11e60af30f798366c12b617eb064d87c8c50420dbd044682a0c11fa1f4c92ecc7b7417d61f1b11d487d3243b31edd070182c0c167a1f1b064d823cc3de60e1b04ad85f6c71b20ac31eac4e36619a61f2304a1883664f3208329facc2c7410652f5985e482e626eb30cdd042e835342f1a1eeb04798aea27ab31edd066982c0c167a0c9b0f7985f6c6f312159866e8353413192e5986698292c1bb608330f8e8337410ba0d4d05748263414320deb0759827cc1c7520598fbe829ca7f330d9d066e4be661d2a0d189bccc85c4106527998fce82b7277331edd0669836f412860b3d0419823f43f3a16cc9cccc20043dba0cd3070d8246c1a360b1b047982bcc3de609f30fb98292c15d60beb0f8d8376c18760b9b064585d6c161a282105788cea42e8208c305618208c2f020a83041982a84177a08cd042e82ba451520a1907594986610021edd070182c0c167a1f1b074d823cc17e61f0b06f9833c415e2174117f4c2b842f0137e98f6e8334c11860ac3041182cf4106617bd0f8e87e324bd3080106698202c3e161eeb057882244154224e9066e87c74191a0833046682f6c15e617ea9274c7b7419a6085d06a682ba412960b4b0f7982fcc19361fdb059e820cc2f7a1f1d04c64d5a619a622690fce8217415d20a4b05a5823cc17e6095b0fed8a9a63e4609430419489a619ba0e8d064687c8c159a2f2904ad4a1a61bb617db047987bcc3e1616f313a482bc277530e190b6e4aea6515216dc99d4cbaa43db923a9847e82cf27b53171d05744b6a610020ab104d88f42273530cd3056185d3410660c9d066e4baa6199a1f23047e836f416792aa98f6e8334c11460ca3046182b0c799124a98b6e83064155128a986698292c1bb63f299ff882ba25e5308f305f54dca618021fa905238251c2e760ebb059d833ec3ef6346106a04e4a619a616dd056e85c74163a2e298bce82e7453912629860085ed418423229848685ea4128e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd011f388292c11e60e0b0f758386c12b61f23061882b0c7472178d06a687d72530708011c4187b9c156e0ddf051f82c0419022401047987bac12b639350f9182b0c74713883984187c5c740530838f6e8334c74060ea304d18368c11ee25c105258392c129608f3057987bcc3dd61feb050d85bcc10020d1d14a64d80e55f23e709301c23cc14953a0387378880a54071f1b0479820ea440735fd0f6e8334c103a0c1d070e8f2f43eb9300385748292c12960b4b14ea823cc3de60bf304ad820ec19361fdb1ebc4d7f63dba0d1d1d7e836743eba091b15ba8e5f4455936fd840d82eb24dfb3b250f6e4ebf64f6222fc957ec7e4415220d40917ec36743eb93cfd869a836b259fb08011fd68ac7454fa0d8105c083024141217690fb4885f42f2a267d0f6e85b7412362b75115689ec472fb0af305de830ec1d65217d933e8f9f611522e7d8b6e8d9f65b621f8a933ec7c74455a2bc8953eca6f414d20e6904b4822743f1e207c923ec7c441551387d842883a441a81307d84e4822a240fb3ebd0f6e8cb54579a2b75115689ec42f7a0bbd0b818379472e935bd86008314413220d4094decbaf41b3e0ddf1f5ecc27457912ebd8f6e8334c617a081d070e85b3c6f823cbd93d88246c56ea0af30bde827ac131930bd840087b7419a62d5d056c85b6410ce094f0680822043fba0a3d196a8386c12360d1b058d85c6c455a08f3057987bcc13e60bf30b6987c7414960ccb0485827ac18760c0b0fc585f2c17360c8b0bad839ac52720ae906518217471ba3add041787e943e060e63075983a542d920ca905cc826c43e213add8bc982a0c59ba35cd1fe64f376194a2a9c966ec38443dea24dd861887e3271bb0ba5047c8284418621f8d0bc682d3456ba0e9514e24ad761d66095507568326411512d5d873787b7419a6339d15e68cb541c36091b15ba89ec4455a08f30579837742f7a0bbd0b8185b4c3e3a0a4b0665827ac72ea29390574826341d2a24e905a68a712673b0801066887b447d3a2bc89acec334c17d60ddb041982b0c3f3a0acc9f4ec7b7456ea22ad06ee87c7468f12a9d840087b742db209d904a785b3c15d20a15056482092613b091b115682bcc3e3a09eb1c9a49c767c6a227110c84ac763dba0cd3071e824f41d4609a306d182f4c2fa61f17047b82f74107a09d31d368fcb47ada0869044e88072783b0c0104ee82e14100a1ff9063c821e45171201d86ce8af244b0a0e1b068d8328c11e61ef3060d82e6c15da0a8304e482e9455da0a9e98f6c322450120bad048d82bcc103526ed870d8acb415d92aed85e28af244b0a0e1b068d85c6c3e4608f30f7982fcc3d861f730bd587e2c1cd6171517648255410320aa89eb6caf241c3608f305258306c4b82085d10b6c5b2415d93e6d867d82fa25cdb0c0104a885e441a813a6d8fd28294c19b616db047987bcc14960d1b056e85b7410ba089d05744feb61a3a312c97d6cd9243f5137ad9a84826ec555a2dac95d6ce71419a533ad85698349c114e3ca496d6c96b413b935ad8fe885bc24b5b0b3b04dd8ff544d22173b06dd82dcc19260a2705e38a492555b0dbb05e388902455b232d06694f2b619a60d9d15e48386c11e60beb06ed883543e993f2d86ce821d4579208ed1d96c386c565b08f3060d4ccb617b20be49196c386c163608f304f98376c2eb620749496c2f9412a9312d96e68e8b4726a09eb05798246c2db93a2d8fc787bbc7a6a1edd06518e5144f720e0316f04e0b6157616fb05f44c0b66b0209dc9016c2cec1a813fcd869a85b7457721f8c93e6c3504129217a895e6c8f347d9933cd9d0685e32479b0b0313d88cb525b9b1f8f1ce64d73610d2203506184e736466a330d13664c7362f4e176507334fb3656ea32d49766c263c11ca17fe9366c7b7419a62e4d071e83a8c13460da30f8b823dc4e9938cd8bd48a3361af608fb0b9d836ec164e0d271c8849d36596a08011fcc8386c123608f3057987dcc1836081b14a6c85345ee9314d906482bc2429b3a3504004f93617123bc89726c89347f31364d855d831ea4c9b17a70fa88399a549b0dd70fa8830da449b1edd06698386c12360d1b058d85c6c11e60af30f79827cc17e60ddb0485827ac10360c3b06058322c2eb60e6b161a8e4d43e463e3515ba82b0c2e0617bd05de826343f1a0d0d05a6820cc698a0de51b868200418623c15057887c041121370d840082b0410d93b0d8fa882d4410ad330d840087b742f2a2ff507008240416022a0d130683ad42e060bbd07378e5d24c1b2b751fcc4e83670e20d5a9506c20043dba0cd307518368c156a0d9d066e8246c15e609eb040d8a8d25feb0e6f1dfa8b2d472693bf58f6e8334c55ea0ce90f8b8b0d43dd609eb06f58e2d411e60af304f982ef41bb60d5b071d8c1d255eb3b75040087b7419a609a306d1823dc7f320e1b047987dcc18362f758bc0836741aea08ec9dbacbae47f692b758f6e8386c163608f304f987c6c2eb627349cbacd9d4131a09eb05798246c6f8223549b3ac334c1a1a3b791baa823cc12360b1b06ed82bcc13e60c3b0bad8c1d61d662075906a87c8a7f6b1edd066985b741c36091b058d823cc15e609f30f8d8376c10360c3b0bad889c43e460ac304618b6542f7a0bbd1a62826b4143a08329e5acd78450412cb584f582bcc12363f989c5ac7b743dd609eb047982bcc3e360d5b139ac2cf411861f22959ac23cc14962c00919ac328c7a6b175b04f982c6c7f312535871282192726b08010f6e85f54106a098c9f1ac334c15ca16e504aa498d65e7217529d1ac2ad4546b1f8d056087eb2446b08e304f285d12586b0801066887b442f193835875c832e42e29303584f283512406b09b105784ff5615a60b3b065d85cec15760a270f93834cc6422269496eac364c69a135d58600829441b220d4094eac292c45aa21d586698292c169608f305f98256c3fb630d4996ac367458a922d584798250c60212cd585fe826e41b7217149c6ac2b743f3a32f8986ac228c41ab0ac304194fd561822178097aacbb243df1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16dd059e8346c15fa1ef3170d49c6e19a616d304a18ad141945231b8f6e8334c1bb6213304198346c7d460db30f79821f45c3716db04294d86e12b638290bad4e86e10021edd066982e741b661f43059e831f410fa086d0bc482e242f022d8b05744dfae12b6175b0479827cc16360add05ce85e74515135eb930585b744b0a0e1b068d8228c11e61ef30f8d823ac7fe53aeb8f6e8334c719616dd12c28386c12360d1b15998328c114608f3057987bcc3ee60a4b06658272c1a560cab05b58306c3e360ddb0fa587b2c1ad6081b061d85f2c1d5608eb04228aaa4531623ab05ce85e741ada096d041982ba4698a09430b9982cf478561efd06c4838945782086491d5c7b7470560ae91855886ac167a16fd057e87bb2435708010f6e8334c698a0c7d053e821f41066086d06d9836243dda17810fd082be44a6930ab840087b7419a6312b041987d0c167a0c7d053e821f410da0d890bc082e842f920af904324c4ae10020cd31a628250c2e663c2b06c485e04578217c904324f0ae1002086d068c827041369382b840087b7419a621cb04198d3142e660b3d0f7e85bf415fa1eed16c582f242f020865057c89b0c1b82086c90e5c7b7419a60db30fa185b0c5b160b3d0bba829f43dda0bc9043285ee415f138cb840087b7419a60b1d0b8e834744c163ac5056e8386c12360b1b047982bcc13e63ea30fb98292c19960b6b060d87c6c1bb617f304858322c2eb60ddd05748aaa410660ca30451836cc18fa0a7d16c585e042eea08ed0f7687cb411321fc10578838c25b17080106e482e641b421eec94c5c20043dba0cd31d1089fcc167a1f4304198250c2e6609ad05d682f041369348b840085f443fd21781075087ca2411708011c948386c12360d1b058d823cc15e61ef304f98292c12161f8b064582ba42de20af1044c8802c1261360b8bba87bb24c172df3056e8386c1a360b1b047987bcc13e61f1b047585d6c7fe608a29005c2b043e513ff393b8892825fe729a1105182fd24fe71edd063e821f4135933f3859e88fce2dfa0afd04764b7ce3dba0cd305ce85e7448262dc505fa85fd4194608a30b7e831f411662fd29979c2774519a3cf384f182f8c5b8534f386ed8c64a49e71edd1549823cc12b60cdb06518228c12a60e53043e82bf45fa53373920987db417e93d738f6e8334c1c36091b058d823cc15e609f30f8d8d9e41876175b059e85b4c40a609e51a624f1ce3f1627329639c7bcc3f160aa89239c20044b6633490f6485e041d120aa91bd9c2e2c3f1608f30f798346c405123b386698376c6cf20d150419496ce19522ce305c587e2c2f3a0b9d14094bace11e60a4b057449ace19a616d310294aace10020e1b068d82c6c11e61ef304f987dcc3f160c8b05548dfc42de23733856085e024e6737891e244ecce19120ae89599c386c1a360b1b047987bcc13e61f1b047585d6c6c41313386be8ee5242670cd30b6e8c92415b93633858d89f224c670939073c83af2546717e117f44c8ce3dba0cd306518228c728a094317e987d0c2dfa083312d18e50a5fa71edd066982cf465c61f1b0fd98b9e247a70e4304a18d9c25ba7089d1d624d74e679a0ca292e9c2dc42fe139d3840088c94629a16f11ad6820c47f6136d38b7889b4e3e363ad3847987c2a55a70ae905598366412a93cd390698a34a59a71edd056f8c7044d920b3c9469c2394754530d38f6687e6241a708e51bd64fd4e3ffa0ebc97a9c334c10660d4306ed823cc3f3533538466833747aa7339105f54b54e15a60b2706538ba5272a738351da14a54e55c60a4a98a9c7b741b96095b1729c5be43dfa08a29329c7b747ce235f9052587bf46fc53c5392d1820ca58a716dd12c28246c19460af3042d8350a40a70cd3045982acc1946175b16e2827cc14d60b1b1cd1825525b2717f505fa87e842f82178094c9cc70c100131938669820cc49921fb30639824644c2208a29549c376c65270cd30b6e82b74662608331b898a2a271271edd0fcd8256c19b63dc506514bc4e2f8217f49b89c36643e6624631589cf6c412a53313866987ecc176608a315388394a4a270c83044182efa52270a4b04a582d2c11e61ef305f98256c19b60c9b0fed8d1224427099905744f04e72520e1b1df18a62248271f6b04758a04e11e61ef314548db0a7fc70ea504528307a6fc708f306e585be277c708f30fb98832267c70c011bd68ea8c44821ec705e385cec1b760d7b04dd89f327dc71edd053e8290c3df23fa31571c23cc1b9532e38f6e895c419a53ce38f798326a59c70ca91b3e82b7249c70dc10bc04e38e165a0b510bd487fc46c9a177a97b1c200418120a090b948375a56c70c011a2085fc43f760c7b0b9d82aec19f6177b18b1c2ea442a20a2906a04b98e10021edd04ad82d6c11e61ef30f8d85f2c167a0ad90f7c4918e19a60c6b05ad8255419660ca29fd1c7b7419a61f1b06ed820cc7c6a271d0635829f43de617cb0f7c4968e11e60dda9cd1c366415b929a384648c68e4dda0adc90d1c2b747d47091b11a182c6a6d4708290fb887e6275470c010fd4827745b5a3fc30bd482ea412920a4906a0820a46c4520a3873a85e027e4709dd06bd823ec2e760dbb0f6382c9c1a4e32110fa98d7441b260ebc9c91c2ed41d79292386c485e02624708ab0ba24848e2e121745058f4b88e15e636fc9b11c2fa419f616fb04fd85cec15760dbb05138371c114e321104698378c3dc62dc29fe1c27741af608fb146685cec1b760de30f7187b1c5b8733ad075e4d70e1342178092e1c9ae4149539c3870d8a70e11e61f7298e1c27847ea921c3869a836327d870d2d042189a226d870d1b0b6e49b0e100217c1051c4ab0e100208c1061c48b0e10020e1b058d823cc13e60ccb064582e6419e23f4384508eb225e870b450ba28370418713b43840085be411820cf891a1c2bcc13e6085b0bad8350c194539438fb58386c13ea0a8d0b6e4f90e174217809721c5d841a81364392d8820024c872cfd062c8296412b20855073782004530608670beb85b3c179e) (ReplayFast.packedGroup 6 0x384f8bba833b2509f089906588dccc3e513f8f840087c0c1c063d8f07408260419a21f17126b4f63e100221b718db8da3c1b020b810604828243e522e8f9e8389bf26d1f0801163b8b9dc5a1e094f137e87c6c1d3608f305f987c2c17161f6b070d837cc2de20add0b6e8bf5c3e521ec90fb68d8442f012d0f84008bd5c19b20d4f06e7834042f1e082f1c9487d941c36091b068d82c6c11e60af30f79827cc14960cab05758306c14b6093b0485827ac3f160c8b05748f37415e216f10bce826c411320eb1074c8393c59c6170d0f948313c134a0b850f8a87ee4149e30a710bb8dddc10260aed053987cb4115a082304c6824c26eef0c011d4a837e410420d41063082c941b0e0b870b9d822ec144e17271648485de1386293904984b9de1cd21f8f17ab499de15ba16dd05ce838642de225c50f854b1de10021edd0bea87f541a7a0d9f0580832041bea1f6b0475823cc3de6088b068d82bc42de20add0b6e826641c32240098dbc5b3c51ad21b78f6e8334c1c7a093d07518268c1b460bd30be9823dc696d2cb78b8e8c7b2696f3937125bc386c1a360b1b047987bcc13e61f7305258306c3f160c8b057885bc4691625c10b648266415d93937840082b742dba28090bce8970459120a4b04a585bc411e61ef305c587dac3fd616f317eb85eb43e5209c10f6485e025faf0801065683a2441460df495ebc5e74142a2d8b1eebc7bb44ab617749aebc334c4dfa1f1b064d8811c11e61ef3070d8252c2fb63ad78b6e85e74173a3f28916bc334c50122e48966bc343c1aa20d56926bcdb4c4df938d79b5d89bf251af0ddf065f8df047eaf37b1137e4bd5e4c3226fd0f8d8326c11e61ef30f858386c129616f114ab8266415b929579dd482ba262af098f05d7835442dad2e578bd3835441d4d26578b818240c190609bf0bf38233c176e2cd29a2bcca5c1b7e0c830f8189bf42f5e1fff0f8d8326c1d361753047987bcc17e60a270f8582e2c12960df30b9d82cec6baa0d8f10238aa5c3dae2a17130c4aa5e70fa0c00994bc5bd4592e309706c74b25e5d8e3509044182cec4c6a1ffe984bc885c2f5e1751173687b5c1676173b051385d4c3ffe2821102387c6c19360e9b047987bcc17e61f0b05c58252c1be60af1150bc5bc469162212910bc220c44e21fff0f8d8326c1d361753047987bcc17e60a270f858252c1be6173b059d8d6f43dae39d31d2d4d79e195224a9054c82ba253cf09c912d94c79e13920ca890f3cabf418013ee79e33827725dcf1ff7157389b9e11ca17650fd74ab9e109e32871f9389a9c16ce09ef136382bbc6cce096f0b77837bc4ece27a7063749d9e13ba09d50b6a8beb419f616fb0b9d82aec1c0e0a2706e3820143ff21f5318998234a6ccf09dd05978259c3f5e0daf07178f19e4f4e09d517d6833ec2df609fb0b9d82aec1b760a2706e38f91a4f4f32c719088b51c418e09dd06bd8289c4e8e08d30b7d827ec17c609e3055d836ec1b8e2dc29353cbb1c438e29c712e385bbc2ede1f511a8482cbc3f5e0e2f1853c32ec79a22d469f93c5b7c1a7e1f2f0fa8830043f5209dd051a838d417ce0db70fcf85b7c3fbe0c3f0b9f83904117a1f2f070f8c9ec141a0a4704a38351c2e760ebb06dd833ec180e0b270fbd8249c160e2fad190882ea42f5208d3062487b1417d20c2916384971e157e1f5104d74a71e3fce1f5104b34871e146e1f510bdb4bb1e2f5e1f5106df49b1e3f5209e906f48a61a658f0b270f938229c2e760abb06dd835ec197609fb13a34831e2e760cfb0f638991c4e8f0c010fd482ea42f520e4906248dd225a8f09dd059d826ec2e760dbb051382f1c7c8f3cf304694b91e46723b0d04574991e11f60dbb19794a91e3f0a3ec31dd285efa788f1faf04eb82ffc14fe177f0fc28a1844e4120478f8d8326c11e61ef3070d8252c4a892b87854b85bdc18fe17af0f6b836fc3ffe1f851dd24a61e3eee0b3704fb8e9541af608fb0b9d836ec3d8e32f29943ce01c2edd22878f6e85df440b12c878b898fd62690f1f8906d64921e15ba179d056e85b74173a28a89f83c20043dba0d8105c08302414120b3d04548f41e53f21f1a9683c23cc1c3639289283c30a417d139078b9d83aec16760d0713844f81e173a0a13072982bb4740f2b2d066d4a81e59760cd29903c2bf4440f16fd0b764f01e10021edd0fea830d411d93807840087b746cf617d50fea830d41a7a1ee7055b82c0419020d0f06f682cfc61f63929062c8296414aa3e7112008392c169608f3057982fcc3fd60cdb050d87f6c52f608ed05298398c758930fb86698386c123608f305798306c1bb6081b14bd823b42f3a0b9d1454820cc1cc609ac94bdc334c14261f93041982c741359367b8fc78e2ec6d7628211bed4c9ee2e7e0ded05874f1ee19a60d9d05ce8d76c1065387b8bfb837b43f5d307b8bd3837b41d2d3fbb8f6e82cf41a86177d0f914eeee1bae0ded0f7b4ceee4b7617f10ff8835c41ce223d092ddc7eec18f6173b055d82cec3d8e09071e0e4daee19a61f1b064d823cc3de60e1b0bed8b2ee15ba16dd05ce8fd6271770801052a839541ace323b0604828241212090106eb837b43dee2821068187c6c113608f30579825ac3fd60a1b04da85eb41b5a1f9305ae82bb264773e7105258252c169608f30f7982fcc12b60cdb064d87f6c689237db8ffb89f6e1bda0dee9dedc334c1b3a385b0fae8b3e4163a20d49aedc7b7419a616d3058e85b741c36091b058d823cc15e609f30fb98292c19960c1b052d87d2c1ad6081b061d8322c72b60ae90bce8a66c4ab60b3d06de8d3143e460e9504e183ac41731255b92c487b7272b71edd066983794698a0b3d1f4d85df42e661f229d2dc7c6c193608f30f798386c574a345b8bed884ca48b70a4311e24e16e118609750fa64c16e3dba0cd306c28228c19460cb3052185ccc167a0afd0b7e8fa6c15d2179d0f768a66e11320c99116182bc27d3708011e1587fa41b1228709d4dcb62c1792360a994dcdfac4b09229b8f6e8334c194608a304598290c2e66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd314c485b7415ba0c9d2f90cd3ccb7024f21847987ecc4c415721912082d4474c147218be5823acb6431ef90b7c8b64c10017321840087e2c2f9643218554832a43df216f906e08f90aea430d7b11f092482ca431f730b79823cc3de60e1b19445248613ba0d7b0fbd823ec519a173b075d836ec164e0d0706938c8448c4308050ffc8c4cc3ea56a218fb985bcc11e61ef3070d8252c2dba0add0b8e85e744b81742186008964413b96421856e85e747b51782186968aa22b043316306005a08654660800a410c32541a65702184ee9a304bf8229b1131987fe2bf830e07048385cec15760cfb063d8ab128f831fa9056982cec197609bb0b9d82aec1b761787051385bec3e4e0bc705f489fc46422302d044a8354cd3830dd507499c7063fca0d32a8e0deb0415d20a4b04a5823cc3de61f0b05c585bcc2de235af14a75eb0685820add167182c6c113209f306458a53a85830a9904cc89cbab9830e1b068d823cc3de61f7305258f1ca8983179d0b648c68ab1833e1104005a3063d8e0dc73860c5cec15761fbb0b7d8ab12fe830b2d37a057d061b660e52b7a0c30043f0a17511d5087b1c1b8e0bc70b9d82aec1b761fbb0b7d826ec4fe27d418ff88fd04ea816d41851b8210c13ed7541859883502aa8376410fd4595061bfe1f6504d75e50610ae1f6504eb5a50611060cf8a4a0c2e74106571418f6e8334c2da60e150fce88ab4450e0dbd16ca5d906148e0e470b9d82aec19f60c7b05f489fc44ba57241996a8333aa4831fd90bc0589061d720b3ca120c23cc15e60d2b045588bfa9883173331405d10619a60e1b068d82c6c11e61ef304f987c6c2db6175b14108394c1b6608a2afc0c8a6c10656f818ffc839e414f228b8abc0c289c720e0926a3c0c7d541b897b818bc282212b7030cd304198376c2fb608f30f798256c1936227118a98328c7dc632e2aac0c5ca42f8a0954a2c0d94042f2a6a8105ce82b743f1e4480a8c0c7ea419f60d8705f48225416496e8187038341c2e760ebb05938249c64220d52ad40d120450116a818f6e98204107a0a3d2e4058a063dba1f230bbe8328ab9030cd3224085b744cee0c9d2b0089d2289030e1b058d823cc13e61f73064589d24789d60818f6e8334cc602329b14048386c123608f3057987c6c1bb628a9061d820cc698a1f8f059e58c063dba0cd3049e8268c1b462809070d97004496d65018fc7924028a031f8b064582aa43fd216f0a480c334c53fe420133008a9fc2dba0add13a483274173a56019d2485bcacc031edd066983a8c13460bdd041e8274c98020a111d3f508061c363b7f2e00c23cc3ee62748a600ce7fc7bfe0a833c0089d2474fd78018fb9833cc11e60af30f85821ac12b60e5b04518af242dba09c3070c8246419e2090504aa4f7fe54fe0a5313a48a70c19b539ff87088a9fa53ff0d9b05cd85e6c11e61ef304f987dcc1116084b13a48e3fa45ff0c450ba24f3fe19a616dd056e83274449138ff8b78883fc3fd21728907fc20042de2294f0be883a842f013b7f84008386c1a360b1b047987bcc13e61f730fc58322c2de2294f0be887fa42f020ea10b944e9fe429e2a7f8b6e892a41c321f8b0b7887bcc1115247f96ef829b47a7e0e2d1e5782cec3e760cbb13488c29c2e7608bb055d8291c144e0c270f938c84411a62dd506318f6bc557e281f073385d441d4d2abf8f6e85c7419120aa905c585e2c3f1608f3057987bcc1bb61f4b06b58206c18760c6b068d8f27c2f7a086c9e9fc2004547e0ad1073385d445cda0ea718538a53c3ece088b04c48269458e52a3f940f8cd241912280919278346c795e1ef3065d89a44614e1f8b055d87ca46c3e1f2704e48269464222dd5060f4b77e10021edd1f17838b46d76264d140f8fabc6536171d070d8246c163608f30579827cc3ee60a4b060d8376c1036085b06458a53c2de22da90be8820c43fd217811e3d8d76c1d423fbb0bde88e2272bf1703113887c6c19360e9b047987bcc17e60b8b0ba5821ac12d61feb070d820ec2fb60df3102f838b46d75205f970f88d3c16761f3b065d8f6e44d2230a70b9d822ec15760a4705138309c3e4e321104698b75418c63fe31b5d8f27c503e17a705a883a9a793f171d04008334c3f9a0c2d04918d47c10da093504da87fd4168209c112528346417260de504d9820ca6a3f0cd3060c820641d6609550419831cc11b92e1f85d28d87e15523c1f07538d6f4131230a70fb34f07e1002281f0f848bfc2483f0dd705d28bd8a503f080117378386c1a360b1b047987bcc13e61f7305258332c16d60c1b0f8d87e2c19160ae911388d5bc1c5a294f0b788b6a413320899065885e04158220ef1c7787ca42fed38ef9a8489a4410263dd69077c7d445cda0cbb134882aec10261f2719088b7543e522bd705074d5be761a3fcf1e5785b24614e0ca904d28caba5cdf2fcf1f578c6bc15d20a4b047982e2c5d5e3caf065d89a44614e0abb0f938c8445baa2baf0ba8838bc475e092e95d7c295c1cae23af84d28c79a7b5f0ca504d28307a6b5f0801065482aa41d42373298d7ce53c6d5e20ae9f57cf8bc5d5f0e2d1c944dabe134a34af1e578c29c655f0e2f0ba88295a795f2e6d1ade8215a695f0e2d145782b72715f0dbd0f914a2be1332342914a7482be665e2e6d1ade880bc10ad272f94a7832a46d12088a9997c32ec4d220abb040987c9c64222dd517178f8bc1c5a3ec49f17cec347f9d2e2f901785e742d920add0654820b4171608f3066582dac18362bd7049785d441cad202f87168d3227f9f23390bfb4bf3e44e21f1b044d8326c1d3608f3057987bcc17e60b8b0435834ec129617db06f982ba4729e36bb07168288c1aba28cf075282e94469e30a7052b82d44181d28cf86698d53c419f0cd3074a82acc10660a7313998204c4d22234f9a848d6f42f2d2d4f8fd88bd626a9f0955058a8fd62729f179d046e4a53e1c5a0af098a7c5ce41a09214f870d82c6c11e609f30fb98322c789d2a4f845989322649f086916448f13e15e216f11a45838645cf9) (ReplayFast.packedGroup 6 0x6609856e8b38c1a361ef30fc582aa4e4130c8931045482653ce0e4eb104c5b2415d142098fc29c082f813089905d85702610021edd0bea87f541be954098475833ac3de609f32c04c346c10964ef0a404cedc41a3570098b6d8276c3de60bf3068d8312c9de16ff184ae85fb41b6a7d70abf8ca64cf3e167f18f918961412b6175b0479827cc14960b1b321058fc61c0e0cbb06e38ea8478396df198a688324133216f1070c82ba28be3178527885e7c6145a59f186419e442d3e3095b05ad85d6c11e61ef304f98292c3f160b1b2778cd79c15b976f1ac608d79aade30c8314c991c828de30bd104f85ebc6fe8209653578c7fe4e8420804b978c2cece1820cbab178c386cb98208f32e78c7dcc5d916cf184008292c12965471047987bcc1d120b8b0b798bb245fe170f184d5836ac11e60af30fb98292c2f166b70a7b8c21ac18d608f30f7987dcc14961f8b35b8cbb245f914b718fd487c642f3a0be932c882372fae30c010fd48277415aa0d55053289c843f76087b063d85cec11760abb059d825ec19f617fb060382eec2e8e0e470606833d411ea0d41049483af416620d39059082fe418da0b4905bc8313417d217711869551c61496094b047987bcc171616f3176482aa2e0e3095b05ad823cc3de61f73052587e2c9f632ec913995dec62e46095b259882d6a8f63098904545eec62e761ec718165aec610020c3915618bc4aa7631741049858ec610021edd04c08334415a20b3d1369833c2ab631edd06ef8df046f620b3cacd8c31143e8969b18525823cc1c161f0b070d85bc415ba16dd049887c74758976b19d3f94702ad630b3f0f8182b7a8d630985072a87e5418aa0d23071b87e3c1ade1eef06b3932c2b96317e70f8183a5a99630def06818280c50421f1b054d823cc13e616cb0f958386c2e5637c10622831bcce620963197182e74408d673197a1820028e631f1d044e8cb8c18ba0ae8a598c23cc3de61f733198cbb24e64143319f1a9e44410d629c314c9534c675422be11736554c615a66e8104f1834cc192a0dd5056282492e2630c0104ee833ec2df6173b055d8381c19760dc737c082012cc6309dd040287fe44e120939073c8ef82e4630c010fd4830a414520be906a087cc47e114c31860087ea41c920ea906248350417d20a790fb89ac42e0630801045087f22c06308f30f7987c6c2db621a0b7e8c5cec2e0e0c872be8c2814110967d197f9820028fa317c907125ef461d121780ade8dc9845cda27092bc08381c752a173b07498364cee227aa0a6e8c206417c975d186698e32c1166087304195e74619a67d910b6988a6c40a62584a8e8d6e44725161d1866982074183a0a1d1be08386c12360b1b047982bcc13e60c1b0f8d8206c2eb608a33e688328a85a31fa507295f346cea21edcae68c7e9412a56cd191f987b7299a31edd066991d44103a0c1d050e8df041c36091b058d823cc15e609f3060d87c6c1036175b04518328ccea327f319f951d466bd644512da8c20043dba0cd306ce8ca6c6d76392905ce85e7411460ca3070d8246c163665211209823cc15e609f30ff982c2c14960c1b052d8376c51521f4b06b58206c19160ae904199a64453160de5138d8290c2e66305b04e1821c41ada0e6d1e1587bf410c22922a228c2b74408e0e1b058d823cc13e60ddb0bad8228c19464f9137c8c9f6c2edd4f91866988a6c46360833072187d0c89415b91870d82c6c11e609f30bad8228c46360ca2bec8c334c49e638933a208f14aeb23173b064383212cb23091d0b9885f9418921718b4c8c7b7465920cd2b8c8c230c18ea1f4cb0c8c7d0c114541918fa18304c14e55e9185618228add230c011b8087ea2ed230c01067d85bec2e760abb0fdd832ec2fe2097106a054a46f5421ec50fa450a463f5250911d51572463f760c7b0b9d82aec16761ec707239e24644822da4ac48c7be4d12316f90bec82f647da15091912095c841b8e0a491c1657c461b9608f311d953c462ee20bf0bb88c277415a61ec7059383af42fc60d32b588c33d42ec14b1184ee82b4c3d8e0b27075e834cc137a0b3317a95344614620d18ba88c7b741a860b3d1af087e6af22308010f6e9784415b216d904a785b3c15f242a13eb05784619a678113608834a4942262110f698374c11be17a53130528466f8209ff0bd28a622c423441104ca85e542f4a46a0b608d4e84dfc244110bd282e94171d4411b85099e82f02317932f50900442e4a08e529d09bf84cf414011849b9cf848fc27060b7f0c334c3da60dd3070782e94c4c147e18694837b486c237c11599832fae7c345e121f087f7cadc143e186009b784128256e0b6f0d5784d9c21f9f2b705578613ba0cbd2b7051786a7426ee13f7098784d9c2175f3b708363ac3c30b4f3b7082fdafdc30ce53b708243addc3095f05479db86174a67a0ab70c34a4b5c21fed04af91682b5c372e10baf82bfc8b4172e1a17082d3c139e45a0a170d538419ca0d5f22d05b386a9c20b9f0bef9f682a9c37061069490d84122e1f7f1be08386c1a360b1b14c4823cc3de609f30752822943e3617cb047585d6c1a3e0c9f045197984197e17f534b082fd286c30e6f22d05f58619a60dcb0be5823cc3de60d1b05ad85b7415ba2a4f06515a58610021edd125085bf43f420b3d04be82be2bcc372611a848fb9c44821ec706e385cec15760d7b0b7d8beb4b041726184dd8aab4614d62618f6e8f8d410d60c6b0535823cc3de609f30f8d8fe8c2f96175b172982cf290c3081b0bd65c186a7427da1070782e947c6a086b0635823cc3de61f73399059e86531216dd056e8334c4d665b81279089322a7430c8f1be082e9453117da1866991684174a29890b6e82b744d665f20a2d0cca6c194651a114c4826542f2a46a0a8d0c334c2dba0add04598eb12bd430e6904b49c284132a179505d291a861d4a3aeabd50c7b1c164e22411c8852a8613aa2fad1efc82d4ac5433c53070d50a861b9617cb047987bcc1bb60d1b05ad8f3fc114544a18f6e8bf4c167a08a3192887c6ae143)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4739912095c843d8e0dc705e385cec15760dbb06bd85bec1376582113a382ea44f023929194d829bc18de3fe30bc28228c10de0cc3060a87ce47ae55e3984148b742dc730e1b058d823cc13e61f1b06ed85d6c55515a3986f792164185d4a398fd79c8e66d763929194d88a6cb7217c399b5d889c2b873085904ac82e5410aa0a551f388292c1c96094b05a5823cc15e61ef305f98202c1b961f2b04b587fac3f36095b066d82aac2de60c9b0fed97d64180608a306518aaa4d32275d90fb099164185d75d98fb787b74f9b21ed7056b8215cc8b229930bab8d12413ae08e5112087b1c1b8e0bc70b9d82aec1b760d7b0b7d826ecb0420ba913a38395c119270d9052b5f366e9b20c2f322c8a64c2edd74d98b778d12413de08ef06f7821bc4482178534605c366b4b20b3d057e87bf414497f59abac8334abeb377591554889c4185d7759a3ac830baaeb338930b998254a8eb3227104518328cd32264590fb08a64c2dde08010f6e8334c68927c590f6b8275c11ca27a7052b96964167a0d43057e87bf4163a17331da185c44136a08a10436828942e120e571f9185ea2b4b308010f6e821f414fa3643066285e242f017c598bb79716610de08ef06f785e1411ca7820b22cc7b743df226531a0456166129668599e71889c290b317a5382cdf644f3a226b31b5c501662de60c9b3ecc57e662eca08d93c1053e661496094b05a5823cc3de60bf304ad8326c3fb62821155454e666d922270b1ccc7dcc3e367d9991389ba62bb330b9d19715b6663dba0cd3070d82c6c11e609f30f8d8376c4766175b0419833f42d8638af059e5fa669912302caf4cd6304cfa16e9997649e4429d331f210bd85da6619a60a4b05a5823cc17e6095b0fed9b26295330cd3070d82c6c11e609f306ed85d6cd933651904195326618020b3b0bdd8b90ac9330e1b068d82c6c11e61ef304f987dcc3f160c8b13a4961a2fe332d0706ed57c6619a65d0913a487dcc2de608f30f79821ac1c36094b0bed85b7415ba6d190419831748b020ae8b68cc334c193a2ad2ba8cc21d411995519868a82c12ca330e850b618228af2330a1307295646619a616d306d98c682e2330cd30fb985bcc11e61ef3070d8256c2fb616dd056e82c8c11664940bd0cc5b745ba60adcb50cc20043dba17d50fea827d2c43340690b9283154132a179505d287e94134a0ca5200c8e4a2f0331f1d1ffc560663e760cbb045d82aec150e1f072be8500663dba0e1b048d8346c163608f3057987bcc13e60a4b05158306c3e360a5b06ed824ec12161f4b06b58206c11d60b9b064585d6c11461f230601836f4c3d20c3d2e0482a0ac3d308010f6e82574b4d20cd90b6c87b6414ce083706a785d3c3d9e0dcf0be783404147a178f04178393c149e0b0505418313c2dea1f150fdc82e14e6d21f9714a785bc411620a6d0b9692da417da3f8f173b998c415d23a9504d885e7410260a7310bb52da6dfa208c6b9b4dc5a4552e0b3b065d85cec15760e070bc385bec3e4e0df913f88c8441baa17e50b6291f02e2d30ad333189c4c41c0e090713f885cec15760d87059387e1c642269c12a98569a63dba35d7059e87df411fa0cd33034820cc527208b30b99911a415d2646986448f0aa88d316c90bce87bb2b0d308011e278a53c2de2284f0574581a6173a2286a034da7c4aa1258893f4485dbc8f520cd90fa7891ca8f53512906018228c16460a850742826141b0a492925548299c106e0d4f0ba787b3c1b9e17cf34c48313cfe824d311d508210c199e1ec706e3820bc2e760abb072987eec2df627f1112882b3c14267708a554dfca448e60bd506f3826dc2f3e0bdf041f838fc2e5e17ef3fa0934c475421edf0f638371c71aa173b055d92a2413bd7f29840087b741c360d1b047987bcc16160beb0fc5832a48492247305ea87f54106a0de704db85e7c17be083f071f85cbc2fde4d3106668ea848d1209dea494d18a43f2e2472a894de0a48c5224730400834043f2e0d853d6091604d3620ae8a314c20043dba0d3d0580832041aae0d853d6087c8ccb120e1b068d82c6c11e61ef304f99140448017829840087b74929217932a6482f542faa1fd5041a8379c136e179f05ef820fc1c7e5cc90b9787e142ea26f8904ef927242dba0add14f3896cc2d92658905ce8227c16461f231d1c82994f99246b0a4e4c386c12360d1b047982bcc3de60a4b04f587e2c15520ca93d648a79c113d7ac9853285b2415d20c19044487fa4143e0d8d3e64dc0843dbd5cc984c28220c11454cc9868e830c41b1954c9bea485b7415ba2bc9123982b3c14ce083706a785d3c3d9e0dcf0be79a6242ea225b3054c90d2453ce658905ce8393c16461f231d1c9a5248d614349853294822fa930e1b068d823cc3de60a4b0fc582aa4e4120ca8bca4c9fc4b29325bb11285a52684120ccea4a4c20043dba72490bbc929241a7a0b01064085f74187a3929068d87bcc17360a8329c482c8a94931f8f12395c926d31270490b97891ca8493080107509f022b89308010f6e8228c3e460dbd16ca8250c77320cfd075088eccf811704984008261489121f23058083204a7116f8986ce8af247aa61f4cabc4c386c123608f305798900410364b898b8e832241b59538992d985b24cb120e1b068d823cc3de624010fc58b122cb13248728d0823cc171624a8b4c4c20043dba0ad90b6c85e3c130a08f8bf44c372c2f961fcb047987bcc13e60a4b2c0451a263d8e0dc70b9d82aec95131fbb0b7d89fc444a16289b97897f0499127af0ae44c2cf418260832a644c2f1cd1820dbb04dd8aa5a89134d093d848811ab1130cdb13019c02291130cd3070d8346c11e61ef306ed85b6c10660bb307295dc2619a638d504a198a828e135cc119e45ec26130a4d0914c487c6c193608f30f7982e2c129635e6ae84c3614ed616d0994108394a9a13098511389e442aa137e090525823cc17161f6b070d82aa42dba0add3b04832b41be97e09b304958246b616e0992d18386a9c1309852cf85d8263eda25b2ab04cdecc5891) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6995870a820ca932b0b2d15445c6562dba0add0b8e8c9c2832b16dd056e82c7457596e95bea0830029d2b092d1e285da5665363232ab4ad3a64100166958b9889b128d2b178511285ea5613ba57211908838347b023f530fa958a561af61f7b0b9d83aec16761ec704a39e242a92b429119f1978e479a578959f308228ab12b08010bc08fb842e2170958fd48291c1c8e09471b9485cec15760ebb1314833ec18f61f7b04f88f22417d16b15ae8a90c12962b1edd066982cf465c64f210f8d5f4563e420b98ae8ac7d84f2222e46a68ac2774197a16f70f6b8363c16fe59158fc297e62d22b09310b78524563ee616f306f9823cc3de60bf304ad85f6c1d36761586519f3e411456615ad0a9fee44e367a18ad0ad0014bff247f90b7782dbcf82a5be506175f0566d2a0b670577825bc13de09370fb78213c1bde0c570bb79fd043eca175126f2823bce5e24c892fe08e4a4f5e23c1d0637912e410dd7be5ab7287fdab7cb3349374c5af962e4a1f6504b28299412aa099f0f8f87b945f2a0ae8a6f2db8e4679175e5870d8980cc93165e5870d8256c2dba0cd306518228c116641e4a8f2c21a48b0161e584cc9d99283cb2f53066985b4c3f6621a2a772c2ba41d627664ab72d6d9499a21f6125128d86c194608a3391c9f594df224eb91c948386cdc7208f30f8d8376cd3220937042782dbc16ce16ef0577825bc13de1f6f0617837bc11de0c570437824b46d2a4d653f4c8ceeab6cb093705b398d9296cb361b06519f5941145636584b782bbcbac97d65bbfc98992bacb0b6f0427919929acb08d9062b5d59610020cf10b7887c8418e1796585749d99453360cb105dc9799412aa0a252cd882f92bccb17952b329999411897665a98282002accb0845129a599963e4a0c44a332d60142dea361b06518228ce47246a53132dfa942dba0e1b048d8346c1636171b371c823cc15e61ef304f982fcc3ee60a4b06658272c1a560cab05b58306c3e360ddb0fa587b2c1b560d6b040d830ec2f960eab0645839ac60b60801066993c1410661fb306d9821cc7436728526e8836243fd209550bc085bc415424a44bf52c334c163a171d3f8c884cc10660873394251a962dde4a250f6e8334c194608a32d1285b741c36091b0b8d9b8e411e60af305f987dcc14960ccb0695832ac2f560c1b0f8d8296c1bb61f4b06d5835ac10360e6b34c89b8942da60a430b99832cc13861efd0b7e82bf4ea4a3c2b2f1282ba4824a0954ba92c2004bc4a0955209282ba42e2a0d8905c485e04108a17c90612504961b320c990f7657896132a56c4b712c334c9e0a083304398e86c9ba256c504aa56896163a171d29125289611ca17652d1c54896fe321edd0669820cc42660ac30fd9836cc3e860873070d8246c2e363ea3047982bcc17e60a7d043e87dcc14960ccb069582dac183608ab06d5839ac15d245c504aa82f94fb8a1f451d4d83112fb8b08010bc49b7165b161780a6e2c256c2eb608f304f98d8ca8b8b0cd306518228c42661fb306d98386c1a3608f30f798292c19960c1b060592612ad8b08010f6e8334cb08a0b1d21dc85b744b0a0e1b048d8346cdc720ca30451823cc15e61ef3052185ccc3ee60a4b06658272c1a560cab05b58306c3e360ddb0fa587b2c11560d6b040d830ec2f960eab059e9a6443dfa16fd057e925147856086d0574826d42f82179d066087bb470560bc9062282312928b0801252285e74b6a20ae90fb087d0417121781042285c848fa25685046c8bac472625c58a522c20043dda544505748b62c17921781062287d042f1223aaaa22c20041b120b8913bc8c2aab08b080106698e4a41c36091b068d82c6cb72208f3057987bcc13e61f7305258332c18361f1b06ed8206c1816175b04198328c11460b9d06d9926149e0a3a1b1d7587d042f020aa1045087bb2930b171d3ae882ba43ec22d8b064885de41d4a08a52d4295a1613ae1ed7072b9798414ad5a85846c827bcd5721f6eb942c7b7419a60e1b058d9b8e47d4608f304f9837743ee60a4b066582dac183624c9064585d6c15d208a314cd836cc3dda2d8b0bba53c163dba16dd12c28b14c12360ca3063e821f415e6081b043654c1619e253b1057850c163ec279111fe757416100217810fd887d04158216f0b282c7b74194608a310998246c7d460af3063e821f490c14105871b96012fc0b0cd30ff58256cb80a0ca3058e85ccc17594605866987ecc1b660aecb502c7b74194608a315549a644640e09c2be02ca04410355c058f6e87fac3f36095b06518350c10fa0c7d0bd656016b7f27ff90ffb8cd24f7f2176eb002dfee46fc140058fd29c162fff30e590ffb57fe666925a8113a48822aeff335eb1c948e70cd04147f999a49efe6b18235eaadfcc34a4e9f2085904ac829547ce235f905258252c169608f30f7982fcc3ed6095b066d8326c3fb60ca31a248aaa4d3220def04729f3e4b8723695317c827bc2dde086f047787dbc18ae272134608c0b44b7562f98fb08e88446717cf98f6e88f4c19a56cf986bd9eec4ea4174f9a0bc87d84f22235eb075f8b91c1b7e08af0bb28d75413760dbb05e392ee419a6302d18538247c725236bb194d8386c12360b1b3fdc8328c114608f30579827cc3ee60a4b06658306c1bb61f4b06b58206c191675d1182d820cc10e63a1aa0bcc5bbc13de176f2f5c916e42eca1f6f1c948386c16366e391599823cc13e608ef0fb987c6c1bb6175b34108328c11463695062b93e44d32208d91b709a304e5e20def0437901e6605a3c1cbfdcc7b7419a60e1b058d823cc13e61f1b06ed85d6c194623d3045152ee6177e43b9058e83474a3a143b98b6e896141c360ca30451823cc3e360ddb27c8516e61a3a25851919566e618021fa90ff88d1043f760d410b9d821247cd95eb9861785dbc9d7357f10fb985bcce23208f30f798386c68b56ab9859685bbcb47208e52e48830bc8e723ba51f7385e1418de086f1c94912e61c36091b058d92a6411e60af304f98238c163a09e50f8d8376c1876175b07599a6441145) (ReplayFast.packedGroup 6 0x532d0669942b4114639453f02823cc18360ddb2302820caa15b0cd304ad8356c2eb608f30579827cc18360ddb049d8206c1636083306d6918148a5a2a06a996c2c743ec60a4305d68328c7cc2081aa696c334c10aa0ab30b6e594b6440e1edca296c2e5416ba0a72ac96c2e7414e5692d86d982bf465c5712d94c996c82a25b0d1b05ad85b7415ba2d2533165b8b63dba0cd304b182d8cb911662d8f6e8334c1766083304599353419a616d304598270c16457c2d866985b4c3f6631a0a616c200418120a0904548375a885b0cfb0b7d85cec157663f104375c0b619a657cd3016c2074183a0a17073b825a416d2630d0fae55f36d79a0e5506b3839bc1c6e444cb5e6c39bca7994bcd8fdc97f0413f153cd871b9c732c79b1edd06698386c1a3608f30f7987c6c1bb6093b0b6d8254c1cc60d6324449b132e39b0d6728e6c7b7419a6754d1b0d93334baea37e106ca831541c360d1b2444823cc3de6204706ed824ec2db6083304a9906441ac60b3ca666d43341c36091b068d96e4411e60af30f79831543e365b4ca866c5b7415ba171d2ca6893242fb608f30f7987e6c19b60c9b39a69c8e2b69b0ddb042d85b6ce499734d8f6e8315412a66d0906b182cf41a864d4d857e82c8aea9b0e63058e90ee42dba0c5532265653619a6083305d987ecc11460c5507299222419b616dd04799e652ec9b0ddb0fed823cc17e60e1b05a59c652d49b0e630419529361b0a77f8b926c334cda12095307318358cb2320832b626c2cf483220832ba26c22741a31544d8599834cac89b2b13068d5113618b20a59052a97c32d09b08c3063a83332e09b1f610ba88907c186d404d84a187c746ba55f8db0f282ba2df1b0d433a888bd4c10b61f433c4a51e363dba0cd330c685b7415ba33133cc6823cc12b60cdb06518228c1ca609530b9982bf410fa44a0bcc6c334c3e360ddb041987ccc74e2229ab0c6c334c1c360b1b3a20823cc13e61f1b06ed85d6cbf01468da5468220c474a0eaf1b5d52a36d91a36bb3002982342f4a0e67061b928e2d91b37c1075785e94d419548d84008334415a20cf0bc46c7c2c1916688d8479827cc1bb60b1b15035823650426a0d20868a81abe1b291305745bc36180217a91914835ec3ef617b50b9d83aec1676094706a0833d41c19630d959a8386a861b17a534a05f4361a3a16dd048d82bcc1d1609eb040d836341b5a08310fc45a43650427614a486c5b748e620adca886d8014c21b720d1f38504361bb617db047987bcc19b60c9b10d055836130a0c2eb306c2c742e3a0833058a82ba2d41b0e1b30188346ae41b0a4b04a582d2c11e61ef305f98256c19361fdb316a550363f760e8723c089c82f01b17b51878837341819480d860087ea4de823aa10bdf87b1c1b8e0bc70b9d82aec1b761fbb0b7d826ec2fe21ff104b882dc4522153f586008804413b943f58516838b42ead5df5874985d0c1ae54df58fc4821b2ebeb1fa90569987d417d20c490b9885f9457620dd5054e92082c3eb0ad305b8830a4112a1f9906ea82974e38156f5866982f242f3a0a25164382372d5eb0ded0ffb52bd612aa1ee504f282ba449920b98be7ada5d4d0e95cf584c4945d2d9eb0cd506aa82d941cca08e536ba87fdaf1eb0c85067a8370c72460c0cb87ac5d04146150f584008334c1b960bcb0be5823cc15e61ef306ed8242c3e96081b06358346412aa0a3104e08385410da08e30419575d6185a6004b6bad9854d0aa1fcd0416830b42dde66b538ba823bad2eb09890434945d2e2eb42750bb7545d615d24f71387885b242f3a08a9046e82e2c163a08f32e7890752f4eb17070f8385cec15761fbb065d8d6f469014275850285c1c3e0e173b055d87eec19760b6f1ade8d2043edd587584c89ba42d0eb0ae9044487b94e76a49b505ec85f647da216f916288372c17960e15047982bcc5152090b0fa593442e76b0cd3176487f843ee616f3047987bcc1c16174b043585f6c14620d1904aa83274d32949b58f7c82f2c2f961fcb057987bcc13e608ab06358212cab020d44b35ada8d4b96a176ebd5ac7f2c3df15ab585258252c11e61ef306e585bcc5eaa2ec93448572d6d66a1f6104c88314416de0c013748835043e7608bb050382a1c14de0c6f047782dc48e6a086f0f9c9c1542df209e52f8851cd6b0320c8506e1835e2d66b0a6f05b7954d43f521f6f04779b3c469020ae90fdd87c6452a15535863787dbc13de08ef0f728d204e0aa1fbb043785cec2ee262f10b8e8321c11ba0c8505ce85d0c1b860bc325889dec2d46b17e9391a528d653f21f72b91ac23bca06a17393e1a508d65d660dcabe1ad73542df22ec90fb985bcc11e61ef305c58252c15d20a6f063782b248f6150358fb785cc4b9aa65d50ff887eec2e760a6f06378321c1392098936789cd5411520ae9043782e2c3f16179d050a87ce411e61ef325ca88ecacbab1edd0fb085be43df20a6f063783ae42fb27955059e5075610020cd30b7c87be419520b8b047987dcc19960ddb041982c5412aa0b9919968d70ac5ab0c2d22aa8d7e2f9ab1f39346a573561b961fcb0479827cc3ee60a4b042593ec2f1ab16f92b4a83412d1ab0a4b07258252c11e60af30f798372c155616f3059582114aeab08010b7c8ed0c104a299304509625296ab0a2d275c5cd562ee27b80a9aac7c2415d163558f8d8326c11e61ef3070d8252c2fb67a54aaaad815419a5655585ce8b5128aab7cf906515e55610021f1b074d823cc17e60b8b06e5837cc6fe20aa9127187be29cab227105d2912241d36465591688bb22f4ab0cd31d6b8811ad4ab0add05ce9a812e4ab6a190fb58980ca8114255ac6087dcc2de67119047987bcc1c36094b0bed8d32479fe0ae8b42ac28b41a224e08b82ac7ce4182a2c50b02adfee464660add0b6e8256c173a3d44bbcac386c1a3608f30f7987dcc3e3608eb2f4c52e5619a60c6b068d82554156608dcbecac36cc3e455d9592009b6562f3a4594a6cac36b4135a170906318e3328b2b16c906765e6562e3a24c8accac25645189))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a43bbf697f042ece314f0ffc5890e13ce0eb705745f10e1cce0c3705745b10ed1060c55052a8359cc887080129c183024141209090bb487da4aaaa678325c18228c3dba36bb059e82bf48cba6facb3c1d2e0c19460a433f028968cca094b8384ad9a2342eb5538386699860c93060c1d050e8df04ab620e1b058d823cc13e60c1b0bad9b3441145498387379460ae3070b9f194d5460eed2a646cb0c1d6a0c12b6175b0479827cc163637c10b6e82b741cde7819323656a0e194608a31ca298a0c1cde646cb141c334c103a0c1d050e8df041c36091b047982bcc18361f1b040d9f342d1070cd33816980b41cde7f02b041c5f6419c60b44bf81c7b74957a0a850742826141b0a0e5506ca91ff41bba096f2b069fff41a5226e704278315c1aa20b6f049b838dc1ace66032c8182d9ca5f9590384008af2410ea0d9d35be9200c1c3608b504798a78415d60beb0f908ec82cc070b3507218cc1490066c03200185b72e4073929068e8386c123608f305799e00ad8070e1b048d8c91411e60af3044e9e00e15d609eb0b868263290072bc9043a8346c7bc209f4a001c7c7452897ffd8ffb8359c1c6e7795212a82b74173a737ca3fec334c9afa16d304b787b741ace79fd0f8e85b741c360d1b047987bcc3e3608eb059e829d46ff179fdb8fe87d84fefa7b7d2b065c7f6ddfa5efd2b0682d9c126e66fcaf7ed0954fef96efd840482e9c186e60fd337ec7fdc4dce0e373a7e8315c16de084f297ec7dbc1bde0aef0b77827bc11de77ed04375d3f63dba2bc906ce8386c408e08f3059e82bac17d60b0d38c8583f6fefa0e37212a5fdf61a52737d26168fc1c10960a7504f9833ac17e97b7d862b835443fed6b7d95e4821d49011737dbbca896cc15ba34c919b95f5f63e3a09431ddc85b729afb767d071b8359c3dba617d056e8811c1a360b3d0f79829d45ff1617d86698eb14173a089d04199b8242db9767dbcde929f412b6175b0479827cc1636641ca53ec20043dba0cd331de8cb8c10662f5306ed85f6c3fb60b23047987bcc17e616fd040582e2c3ed60e1b0b7982d2c1ace09f505fa85b7415ba0cc10b8e9aef4985a76f10ffb5aef610020d29058887c04758963bda6de823cc1c361f9b3e1682b729b7b1edd0f8d824ec167a1f432c965e6f619a6415d375e82c8c1a862f53042d82ecc15e6091b056e5baf619a6095b0bad823cc13e60ddb058d820cc17660adca55ec20043dba0cd32fce8204ce2ba0a8104688334415a216d10f688369c18ce0ae704f38385c162e0897070085c0414d20e9731ee945743dba0cd30b6982ccc809a08173b1e8328c114608b3057e82cf43e36089b047982bcc10161f6b070d997941c560e5b046d87d741cb2095905ca8224c2eda0d9d05fa993741385763d8f6e82b4c12b60b5b0bad823cc3de609f3051582fac3e3608eb058d82cf415fa09fd06fe9a13417ea1705060b87d842ece0b1d3a0e87d742dba0ea704ce82164125a17850f898d20411ce1fbb0f8a85cec164e3211069982f0c5aa563dd8f6e83774d3ba0a4306518356c2eb60af304f9830ec16364d2d2f0e5a7763dba0cd33c6e8328c11460c7d06d9820cc1bb60bdb047982bcc10161f6b070d838ac1cb608db04fa85fd41126176d043a82b7413860e5904ac82e54c9bb0d050f9c82c42f1bb1edd06698256c1ab60b5b0bad823cc15e61ef304f98272c14560ddb07458206c181617cb047582c6c10660bb318e282b741cb209590b9a827d42fea0b6d0b8982c442f720cf9073e85f643f1217acb8aec38dcf4b9515da0ae979741145415d8f6e9a4b419a55e5d84ad823cc3e360ddb059e82c4c1065465d84799f812f4bb6c5d2e2e8256c2eb625850479827cc4d6634f318d8571766466646cb62ec7b7419a60c591f388d7e412960b4b06d982bf43de60bf316e28326c3fb63cc9065157e763dba172d22369b8741bba09bd0b9a8359ca21a69ed388e87d84ad3a0ca30521824dc12de0b6705778315c109e646d1f388292c129621d53b4c823cc3de60b6f070d85bccade247ed047785bbc8d39569d84ad98fb46c35469d84008334c194608a306218290c72524105042c8f9c414960e4b04a59da6411e60af30f7987dac1cb616f304fa8270c15421fb3053685e043eba0b41048e87dbc1802095d04969cbc44e42769106a087eec10f60c7b04b885cec11760abb0bfd85c1c190e0c470ba38331c3f6a0bed240e821bae23b2b330bfa87dac11e60a4b2df657876163a245ab70ec20043dba43ed2356930741a3a7fb91bfc834d4a21a1f5d066887b44962a0d8d0b7e9e25413d54c1d86b39afb2e83b09592a0ede234a919641d8f6e8334c3e360ddb049d976b2903b1fa90726821342e620a0505f482a546d460bcd06425dfb699125fc13978901e28fdb1f850bc2828bab7db3e711c945afb6df1a3ea306518d80c725163ed93018f9c287db0cd30b6982c74f2da0d6712c289c6c194608a30427824dc93d969ed84ac9293293db08010f6e991b412b20b951f388292c1c96094b05a5823cc15e61ef305f985b2c3e561f6b070d82aac2de60b2b064d95bc43fb63a210fae82cf45552699135d887d841ada0e6d05be87bf413ea0a250f9a822b4188a1781181a85c8416ce0b6f04b782bbc2dde0def04f7823bc18de0a6f0617821bc3ede0c5705b294fd46d2a4bcca2b6c28941889796dba36985b4e2da0d671f385c5b6149608f33fd6585b610020d671afc8f9c44b0a0a4b07258252c169608f3057987bcc17e61f6b050d8396c2de60c9b0fed8e884d40a1f4113bc5d1b6c00a0d673236d9854f7c9446d84008302414120909365699eb4163a7fad04799beb2ff5b1feb1e7e9f812df5b1edd060d87c6c694216ecb3d6c7b7419a645ad04ad85d6c11e609f30f8d8376c12760b1b2ed6c2cf410661f4305ce82b74172a0a72a2d6c334c114641ad1971820cc17b60af3050d994b2835b1edd066987ecc3e860b3d044d82bcc14360aeca356c7b7419a61f6b0475823cc3de61f1b06ed82d6c167a619104195b2b62e6a) (ReplayFast.packedGroup 6 0x91304198cb8c1a06410cb179c200419a60a53066d823cc3ee60a4b06658306c1bb617810574820cc162a2d8ab879c336c84820adab079c5ed4176a27e0bfb9c23cc19b642d0b7b9c7c6c19360e9b047987bcc17e60b8b04a5837cc4e654b739b4a9cdced2e60c56a9b9d7344c0e60cdb04ed87bcc11e60bf304a587dcc18962732a2b9d60849862723104d45a5ce180209dd0ba8823bcf4e61f6ea0b9cceec4fe20cfb0b7d85cec15760e07065d8371c78397a73a6449cbc4bf8242730ffc85ed4176a2990a139c300413ba4c89397897f04100a58730606823d419ea28b8ac39c391caa820abb0fac831eccd296073864d85b6c50425cd0afd9c20043ee60a4b29aa85e02af670c7b374a59ece12fa09b4a3d9daecc2f3a0de505745aece1cc63370a5d9de30ce94643b322a958ece782a3294a1d9c334cc00a41d3331998ccc6c360d1d0b6e8386c163608f304f987dcc1616098b052582fac18361f1b06ed824ec1916282104199b664d5657ab38f6e836f4fc656ab38f6e985f4f6660e4304118cce4167a60692f498956c1c2a0ae904649c0c441fe35392e24910b49e661ff706f68beb4103e177f2ca48275a9e671ff717d682ea4f0a67521040f5ecce3dba62810f918feb45fa617bd390158cce3dba0cd30b6987c7412862b450b6e98a047f5a0e1b048d823cc15e60aeb0f8d827ac2e1a0b3d3f19c5ef413195e3394108340c14060c9b1e0092432cc670d292319c34745d725a33840087b746c360d1d1bf08cd241c36091b3af2823cc15e60a4b060d87c6c1bb6093b048587d2c13d6081b061d92f4c1d1247a316ca85df43efa08fd310c8a4e488d2174130348be6415d14bd384008334c2f0279d3041982e743dba1ec912ad82cf41b7a17bd11569c80af3a71edd04a198a04167a5e1d0bde8379449b941d3840087b7418120a0904849194c89a65953068e8df84bca63e7d048d82c6c175a09a50579827cc177a1f5b0bad8b65415c6094331405134e19a60dd732a994d4c3dee3ee713b3834741a6e16dd2f298386c9b2a0bad0479832d411c60c1b06ed8b65410660b9d12ad54d4e50420d03050187c6c11e60e1b0b6e82b743e3a5d98b2a9c37b4e2a54553871b9d14af2a71fa523c65654e3f4a0d0305018fc1ae2a71ef728a9dc0b46d762820a0a9caf241b3a4592af29c7fac103608f305798376c12362a06a329c7d84549a1f2905c587e2c11e61ef306ed8346c540d7c538fd282aa48f1a3cb505c55d14ec8da6b63069487d4480a5785386bd87dec2e760ebb059d87b1c1a0e3c1ca029d3a4c1b3a6593058e833741c36091b058d823cc15e609f3057587c6c1876175b05868a0845dce09e504718d3141d66082312ec5964e725245938f6e8386c455a08f30411836f415d60b0d12ec5064e118a6665066257a4e162a2286b749c970c15d14e93866995a7474b6282117739404c6d2a3929070d8246c11e60af30fb982c2c14960ccb06958306c14b60ddb049d87d2c11560d6b040d8216c18766a133d8985e74173a0ae9041987b941712656304718f0aaf6271edd28898279411c634c516ca87df411fa4d13057482e2478554d138400904945b16255b0bc082f242f120c45043685f0411895113840087b7419a608331fdd836f4cac647a30f9182ba42f120db304399b712d4271edd066985c74163a0ae91264820ccdb323fbb058a88a1c885a0dbd17d687c8c6fb63c4720d19b3e46cc15013840087b7419a640e32c718386c12360d1b058d85c6c11e60af30f79827cc17e61f7305858292c13960d2b06558306c1276090b0fa5822ac1b560d6b040d8216c18760eab0645839acc9c60ae9277297e34ecca299b065883a642f025d05267188e24163a08331fdd88a1c1b7a1fbd05de9f654f2c94ce3840083304138216f0b271c5c74cac6395b1fdd5638e15ba16dd109985c74163a270517525038e1bb61fdb047982fcc1c161f0b070d82d2c15ba16dd0b8e97e32d6c771630ffb52d8e1c36091b058d823cc15e609f30fb98292c3e960c8b3cb15558e4fe26e94b2b1c5c74171247a2bcb1dca8c454a2da90b8e8f932e2c708010f6e8d86c66924aa32b518e4a46d760e1b048d823cc15e60b0b05258332c18360a5b0fa5835ac1036085b061d9be8c2f3a16c921d18956c5b2a0dbd115682c74698a47a30bca83a541d125cc1103882e62df470ae90b8e83224d7463fbb23d1c7b742f7a0bbd04365ae8e19a60de52f0e991a498822d94a1d1c20043dba179d0b648956c5b2a0dbd0bde99fc48346091536cc82e64163a0db13de888e2283470cd304e1821cc1b660b9916c587ec2ad473a5b141059a8e10d60e6b047982fcc2e362028a551dd794725172a3870d82c6c11e609f305258322c15d209b111525d28e10b20c59052c8396412b20b95042a829546a7276c32fe182ba414960e4b04a58352c169608f3057987bcc13e60bf30f958386c3f36095b055585fac16560c9b0b7587f6c504251230ffb5948e19a6300304118250c59f208330fce88a1aa2477623068e87d74758a0d9d04a198a046d09762385868e2ecd4461f57053f8ef6c548d6a2395738da543dba499504eb9b3e42f520ba90b8482324b046628116ca87ef4f0470ce306625608e3dba082306de8350c59f222350fbe833f48ad95fc384008302412120dd706cb87e14d7861fb71c5d92652d78765c314108340c14061f1b047987fac1c360d1d05d687d741cc65d98b2e1c30043dee3bbb367c8fb0c42220ba9063b8e80c3ff20e4304b08b65416fa3890bb61c38dc15d2610d05258252c169608f30f7982fcc12b60cdb064d87f6c19462aa90ffb9fd646fb63c4715238315af1870c0304219030ce05a70c385c787bdc1cb26614a061c34a4e05a1ef723a182564c21a09d73fa0829fa8e8760053df25ed0e3e066c42ada1cdaec18b20a59072c82564172a7c4331219350c1c6e0ae8a6a1c200411a20cd1056885b443da20da7063382b9c1c2e0b17044b972c41d4e31cd172b87e14b4860c1735218205c1a3a21c2ad21c3674ea31)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x403b870d823cc3e362821381653f6e3f9a082d0716839fc11ae1f8537a098a24b8160d1f0bb28323c1cb208dd068d87bcc2ec66072baedc20043dba0e6f3dad829641cb20959052a8f9c41496094b05a5823cc3de60bf3070582a2c3dd61feb04ad8326c3fb64cdb0bae9fd6c2faa0c350580826b41b5a17630fc45336ebeb644db06b787e3c9f3144dbbfad82f54107e0e3f04ef8343c1aae1edf06969c7aafeb71f8f3c2557d6e9eb61f8f348653d6e10021edd0bea820d416024cc8bdaddb16cbab55b5ba9ad9716ad6b72f2531ad97a448895535bb00298d6e1ade435b94108dec4bc655d5ba12d8df841a3a0e1b048d823cc15e61f1b0485827ac10367e5b0fd287e3c1ade796abf2dd396c3f1e282130025396e10021edd0bea820d4186a0b0104d6836b41b1a17630ff49f4341861425b86b787e3cb8b756a328e65b16e10020c010f6e827743f9a082d0616838b4cd360bd50bea830d4107e0e3f06ab87b7c13be6f410fc2961ccc5124c8939789a82cb8160a1f16d285c9415aa176513908343c3f760c7b0b9d82aec2f760cc737f887dd4181a17b505da85d8c13120d41075e85eb412e209790bb09cdac1035669b8b77907accbd6671b278d85c94154a0da505b79fc2c3dae0d8f063f82dfc1d3e171f3978823644e421fbb043d831ec2e7608bb055d85eec19f60bbb0bbd915ca9e37796b2eb59e12cd635671b866a87e1416ae1ed73f855ac6e19a65a1b0b699346c14462821044d82bcc1a7646aaa68dde46419b60adb047982bcc16160ccb060d8296c12760dab355582ba449920b1504aa90644f4360e13053985b0cda157a1ba68582f92b4370cd3260d820cc1bb617db047987bcc19b60c9b3d799b422983708010f6e82c741cc608dd1ad8821a41bca095526f58254c19b60adb047982bcc3ee617ab0f8d8266c3e960d6b040d830ec1d665e1d061182cf47856091306c485e0416ea2cd4a6f5c248c50422a0335d9597ae2e9e17cf06fb87e5c199e0acf38f5dbd042eca61eb8fc29702a83d70801060087b7413ba0d290fd290dac15b209d90ba785f3c3f2e0ccf05679bd043f0a5c0b2c3998a24d4164c89397882b54149e2da5139087eec18f6173b055d8331cdfe21f75060685ed4176a176304c4835041d7a1f4504b8825e411564c9939b5c2bcc1192178b045450daedf16796b3ab5575ae10d60c6b24b5829aaead76cab2cd59d1acccd66e6abcb5c386c1a360b1b24b5c23cc3de609f30f8d8376c2db6175b21455b9ae19a67b0b2bd585eccfee5666b866982c541b320c9904198376c2fb608f30f7982e2c1c366073045482ab411b9746bb1e68334cb6161edd066991eacaf5608f3066d8254c1ca60d6305d98304c11ba0b3d0b8e8db22af570a4b355582ba28f571edd062e9e6ac11e60ccb0f8d824ec83220b3d06b18254ca6e609db315582fcc189616c904545e6ae19b64ccaacd5c288c14060d0314108cb8c3e36089b064d823cc15e61ef3070d834ec129646abb55582ba4162a72aab555c5c74173a08dcb955c3174f5e60a72b155c20041d120b293e8a87c42d9570b1d0731981cc3de6094b04658346c147608dd28558248c8f6550ab84a982b6c15e60d6b040d9ac2ade570c0104ee820bc167e08df0f7b827fc1d2e173f05ff87ffced161725066a82b542eca0965053282e3c3e3e099f072c8262488561fcd0416830b41c5a177f053f8275cbf824c893978961cc69027f4116d2821ec18f608bb055d8201c198e6ff10fba830342f6a0bb506a083af412f20b3905fc510aee186361b3351968ccaf960b1d04f28238c2dba3e7d04aa8246c2f8a0af3189155f2e3dba0cd33ce58b6541b7a1f2322e5823cc14960ccb04e5832ac1bb60833070a82e741b6616c335f25172e171663f2bce5c7b742efa71cb04798ae92e3970cd306ed824ec10660b9d070a88a1add970cd305258376c127624c9057497a4c10655acb8f779792c8296494b07379f32c105e594abe65db32c3e06176eb665dfd2c2edd4ccbbd798394ae9970a551f388292c12960b4b047987bcc17e6095b066d8326c3fb6454abfa5c28b43f1e08010f6e8334ce71617d50fea82c0419026a192cca87dac11d608f30f798376c1a360b5b0b6e82b74194608b32ca65152e119e0adf21455652e177e0a2d2e255252e2d9e0ddf065f9ce2c13fd414b840083604a4955e4b840083a04d4954e4bad259e92c11464dc5044e89612f4976c4b06695692e95327a18b525c26042fce738b074b5492e10020b8105db9ce2c3ded5c4b859f9962ad897644b0fd9836cc67620adcb225cd91419a5444bbb848b3f2f0970a4b04a582d2c11e61ef305f98256c19b60c9b0fed90a2adf17080b06058282c11e61ef304f987c6c1bb60b5b25c5c7b6c8515738b85169ed0aa717661523a158e2e5f5a27670b7d8bf8460596d8b85169162a9b17558b3ac5c28b42edd558ba2c585dbacb170bbf22c5db10c180626fd0f8d8226c193608f3057987bcc3dd60e2b0bf58252cb685768b8b7a92ecc3f9a082d0616838b4fe156a8b840085b0c638a551904d085ec285171edd06699b424504209533445820cc18260db3059e821f42e45688b8f6e8334c14c61733059e82bf42e457f0ba5b98ea849a620dc7055d85becf4160c56a385c2f2415d17b0b866996c2e821a0832b585c2c741cc608dd0bce82ba41bca0c892f0e8f0aada170bc920d15342e3dba0cd30bb19a834821a7af304a9820cc19b60adb05ce823cc15e608dd0525834ac3e36093b045585c74188a5ef2bd05c7e144fe2480cb505c381c120e173b055d82cec19f60c7b2ab15702e18027a7304ee5302e100217632af98294cc0e608a905548336c15b61ef3045082b2411e60af304a590fcc15d20d2b0455823043dca4192bdf9c277411ea0cf5075e907cc43621ec6b1f9c262460f943f3840085e043ee608f3040582e2c48f955f385c58312c11e60bf30f8d8376c13b628212e689b8b41ca541f38600983cc13b95ef3b17982ba42f120b150fa29064410720b3cbd79c334c1426) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x638b3a9082ea41b3a29a2b50bc21641cb20959072a9d39cd82e098f134485b5ad82f5f6713449b39ae82f0ded0fae8323c1c36091b072c823cc15e60beb04f58e16c760a55b0bff3c334cedce081d060e82874142e0e7704b482da43f7e0c2d2af38323c1cb2630d066e50f9e1b0a274915595779e194a09a5064f96f441a3d55e78600837b4c7163ec33a908235c175217a904ac823246346081313488ea546b420804bb73c7bbc91cd56e78ba082ad41b1946e78f649f1ec7cfa179d06449ba4ae5cf0801217387b72c5cf0d85062b50b9e3f1e44e70fea9da2ad9cf0d570fcb9da2ae9cf307b07538aa242f4d44e7840087e3ced160b0138735239ec6ce4b66b873dda2c3dbe0c2d1bf09fd9e765a4f66afb3c343c1bee768aa7b3c20043dba768b0bea830d4156e0c8136ca95e2296cf0d6f06b387e3ced156367874283614885a0c573ca4821ba9acf661521d19be8aaacf0d8525515959e1b3a5e531c948386c11e60c1b23d19459e4ab62d94b0b3c34742dba6005070d8246c16366333047982bcc13e60b0b0575827ac19166d9931d985c34f5662d953765821a410627564ba33c2bbcc8cd5467b9c582afac8cf0cd33d7d9b49c103a0c1d050e87f4c142e0e770b678377c19fe096905b483abc13fe494b04c28220c2f4a16f521d39ce9e1cb2750716d882372874f44a7350688684e05a08dd066d82b6c105a0855047982bcc13160d2b05b58306c1d1608ab040d9ea9c1a260aed047685f248c0e0eb90bba5ea9e10021edd06229329c12260b3d2e938358cc1060a010fc482eb2994f08010576823b42f421fc8a253c7c6c113608f3057982a2c12d61feb070d8336c1b16176b050d920ec3e1a26e104008394c12a61f5d04168244c2ec60d632e9382804136a3486ae93c7f24709d6d2787379ff1c1bdd7527840087b743ef20ca1075c85c44167a1f413c115c49eaeaa0cf91da1825141c8a6e8704365b89e3e360c9b074d823cc3de60bf30f858252c1be639d2a513de444922a20c8a913c2efc4a264b54a113d983419a57c27858e82372b84f17850bb893a54f4ea1fbb05029d642884f5241059e5e09e10020d19387a82aa2904f70953813c38347b027bf2b013c2e3c804f4e55330a5ff1e3dde77c6afe3cbb24aa0e5fb305545df1e10021edd21c382f542faa1fd5061a834f43dce0ab704db820fc1c7e0b010640830f42e5e0985044185e94ed8e0adf05169a8643ed608eb047987bcc14960ddb068d8f9c4652576c78b7a9131c3dbe0c2d138d9531c9c960cd3062c829647ce235f912009da6411e6644b066d97d02a98f6b5b10ea8f9c2898f5f47062c829647ce2240105a5823cc17e60cdb0fed921eabe8f6747073182c7412a67c0504d659d1e3f520cd325c3820cc1bb60bdb0fed823cc15e60bf304058372c3fd60e1b066d8286c16960e5304a98204c18c61763050f8e4a43f9a082d07168277c1aae0d13044f83194f08e0d5d1d62836b42fd2170906448343c2e2208d90f7c85be41bb217392a0685cec19f6250728c05e11e11ba0ced0b8e8232415d26d95068785c4411b259070b7c85ce4164a0d8705c385cec11760dfb057d92dc2970f0a1305ce8f01c740e0e52a1c3c20043dba4187056c85b642f1e0985044185e94861a0dcb0fe5823cc13e60ddb0f6d921ea830f0d6727435fa1e2fb24df4af43c35944e8d6e87b3d987b729d0f080120438302414120909061b8220c2f4a6486a543c7b7416b61ef30be585b6c3df216f904a98394c1cfa0dfd17315921e19a63e072086820cc90f60b1d07318b88c15b56087872c822a2810f52fb32835fc1e928208dcaf83c2e2c3f160c4b047987bcc17e61f1b06ed82d6c9a0d6b078fb9823cc12b653078fb9837cc11e60bf3066d83a6c85154d0784ed90a2aea0f16f331985541e2dc237f0b283dd01c185a435b38165641e16aa17551a4087eec10f60a7b0b9d822ec1d760cfb0bfd82c9c17f608473afa5181e10020cdb0f6d823cc13e61f730fe58e942c40f0dcb0fe5823cc13e61f1b06ed92e2ae80f51530416828b41c5a0c2f04c28220c2f4a796b2eb59801ef0967bfaa003cad8c16e2097111e8966e471c577fb8fdd835ec69020cd505d45efee1002410d243d8336c3db608f304f987dcc16160ccb04e58306c14b6093b0fe595bec173a0a13046e85c7415d20b150539906445b1616c30bc09b42c2f723b42ab7ddabec19a566fb84c28361410ad7afb8bbc824dcf9f56afba60d820ca95f70d85071697c62a5f70a55072a9e12c7ce17cfbaf5d82a141b0a0e550fca83154b2f61fcd0416830b4145a0d2305b78315c1cde176f06f78359c3f1e1eef0b77827bc19de0e3706b787dbc11de6f412e0598a242eca0c6f0ffb826242ec655f31a088254c115270f30fe29302ab2f71eef2a3d837ba92f738d5070d8246c1a3608f3057987bcc3ee60a4b066587d2c3f164709040083674f8f61781074485d04e89a620904545f1ee100208a10f90822a417323b32aa3dc35bcb0f616cf201d8df02b0f70e6f0fc79454a90f70cd307298254c14266a4ca03ddc0b450422eb90f8d8326c408e08f30f798386c129617db116b5aeee1b3e0b3f056f95ac4ab766a18a1ddc253c11be738b042f5b6ee105e0bbf3addcd75cd88555bb8fb5823ac19d608f30f79827cc14b60ddb0f6d944b41ca541bb8fcb9ce2c2ead5ebbad6585bd43dde080137959b0ecf876733b359d9dcec130208e9044b838042e02633b0fe6820b4185a0e2d060b8205c1d4e6f410fc29702cc512172518e687d9c1cb255f337c587c4413120aa8bb9dc20041cde75db05c0833dcb476768ab59dc219c2fae75dab99dc279c1d6e75dab19dc359cac75433b8bd3839643f4a79533cb59be2c14060d03141098ec419360ea70f8887bcc3f0a7c530bed90654131231f9060b98a243ecd563b87379d76c19ee4bb32d1dc5c942eca096506eb834dc1cb255f326165f0ee162e17773aed5b0ee19a6081d060e85b3c1bbe17df0fbf82bfca076483b8fdf830b4c075503ba7ed980ee3eba) (ReplayFast.packedGroup 6 0x16d3058a8a4b2db5f7c3923a1536be3f9a082d0616838b41ace0cd32ea798abc15ca16e50f9b8253c1b3e0a5f04ab8397c98ee0e0f072c82e9412aa7aaf8435831ac11e61ef30f8d889c4ea0d62af8fc78315c11de1f6f263b838dc3fee0e5905d29f73c845e762f040a942bc13be40aea857d6cbc3dbe40afae6a98bc4969e22713a8387bccd9e21fab0bed828ecef9d5b2f84ee8334c10de17850bb89a304b0e670cf06b789c84b84e707125a787eec2e860bc306e1889c42e761723075e92c44ea0e09bd0b6987bcc18b60d42bb17c35bcb9aa62f125a79b3c444e275070f7982eac18d617db2817508be1aae5cd5317892d3c44e275070f798252c17561fab063585f6c147677cf2817c2554ae1e0ae928ba85e7413124b9526e85df3e3dba0cd3074a9ec3c142a0e150574820cc191273b52f0e989042df17dcf8f6e8334c1ade5cd525a7889c4ea0e1ef306858252c11961fab0bed828ecd59e0e95048a83454844e2c01041983224bc3a0d19059e8e54c14616acfb67892d3c44e275070f798342c2e1608cb0615824ac17560c6b0bed9213c180a095532fb837949e1d70cf84ee89fc416b20cfb057d87bec2e7608bb075d87eec150e088706f882814f1ea23d0a5a7c3a6c8caa6f72a9a7c23cc15e6081b25c49a7daba9f0c0305c1889043d8e09c706e382f1c2e7608bb055d836ec3f760d7b04138289c154e16fb0f93826ec64221f8f38fb835bc1cde0e370ffb83964174a7e8f3a8387bcc1a16094b0465830ac12560bab0fd5831ac1a3617db34c79213e10020cd3060294e3c12aa0915068a82ba410660889064e9e09c1a32084b0518827cc3fc20ec13d5a54e3e19a609e50f72820cc15d231c5062e82264b9aa098920ea9821c946a2ec8b4c7d863c12aa1ee52e6a973d2c31f7b0f20c7c2854d0e97e8fa3079d41c3de60d0b0b858252c11960c2b049582eac3f560c6b068d82d6c2fb65cd5298782004c11e0e573f8783a54844e0a15057483224e76a0d190f7c9423e1d820a30b047c2f14f61e7f0f84aa95c3c17ca4f0f857485e749729570f8669824641bca7f06bd87c334c844e08dd0639836642e29530f840083014fc1e0e57248783a54122a42270574832241a320a310ff083b043df1490f856982554e7ee65f7064a95132fc1f7055060a87ce4cbee4b95068282664f1a9460f93f89d41c3de6170b04a58232c1856092b05d5831ac16b617db047787dbc180a46953460821bc16aa4ff704aa9cfdccbee0a6f25ca837943e723779160053fde3f520e9521138245415d217e9064482fa493ee0d18b9fbc334c15a6095532fb82ccc19664b95069985c8c133a5df4b2fbc334c10660be504349aa2ad3ef0c1b2eca527de16e246f0b8fbc34a41bda2fad2f4382ea42f52582104648ff8c1ade48f7062b51bde172a08550bae8f9c414960e4b04a5823cc15e61ef304058372c3e56096b0ff582aac2de60c9b2c489d49ce24d48f7aa4a839bc4f021785071b9c5dca6ee08f30655829bc10de0c150f9c828946cf20813059987f8c16a5537786e5821ac3f36095b0637829bc10de0c150f9c8255419f209e50bec88dc41a861722b8bbc2e542eba3e7105258392c129608f3057987bcc1b96096b0ff582aac2de662770537821bc3e727126b13bc307cf9aa0beebe3bdce9c11ba37b11138531de18020ded046c9209ce04e5c91314a9bc342e620a4705d48212413e2173b0530880b2df6f17790fb28210c15de68b70f86833bcd56e73b70542942dae76f65b705968ee9482e60d6707379a85cab6e1eef2f5b556de1d0a086eb2dbdc6dc11d21f170753825641b0a541cb8dbd8b9c1cde1eef0fc7835bc97655eb7afb387e3c9d6f08010f6e92ecc3faa0ab705809fd9c72516ab78fe6820b41c5a78b72e5b932dc150a7372ae5bc3a9cc3d60c16a65bc39bcc96e61eb3673592de159e09df3b455e2de2dae61eb06bf5a2de816e0a850677942de1cde1eef25b3502de19a664570fe692d5ccbae75210f779a0dc1cb25137060e83874142e0e770b678377c3f7e5de71be08386c11e61f7305f590f9c11ae0d2d073f8990c70b60e432ad8544de10026b57066882b443da208e9040b8334cfafa5c37056e8af24173a0c170419834b41bb60ea7047987c2ca9195c37870d82c6c11e609f31ace8322c182e548d069683a9ad06f76d731c582ea4119257d706779df5c1cde1f8f06b79d28aefaf08e925b355f5e19a655d7060e828742d9e0ddf0fdf8df04abce0e1b073f823cc4c8627b1060d8390ca2cd55d7873792d9acbaf1edd0669837b4ddae0ea304d18368c3e2e08f7043f8263c1cb26e56b76bddb5c1cb246d6bb6bc5e9c191e0e0f2fb351b5ed5ae08e9067492d9ad5af080106699ad5c103a0c1d070e839dc2d9e0ddf0fdf8df04e82e0e1b048d82c6c1cfe08f30579827cc1a5a1f73060d827ac191608d713a48d6b4c3a217813d598b6543d92255ab5abc39bce5cd4b578742836141caa0d950fca83154885a0c5713f8834b48aae0cef232b5155e3dba0cd307518268c1b461f17047b835fc10fe561704c79b95e6fc22cb722608386c4c0625c0a32bc39bc1ace1f8f2a2b9abd4ea421ff7060082ea442221ff904b0821bc18f23738aa2bc34a4992d645787379ff9c19de6a170f779f25c9d2e62e721cb92a5cf52e08010f6e8990c12865b9725d987f54106a3cacadcbc200415a21ed107539523475a6359ca1cbc7b7419a61fdd051e82b3c199e724113218386c1a360b1b04a1823cc3de609f306ed82e6c2eb60833054197a429d2f08f1134487fdc3f1e52972a8b5ea5e3dbe08170fdb9d14a952f09df060b92ecaa52f0d950fca83154d92d7c978416830b42f7d6c97b58b9325e3ede0801068e8df841c36091b068d823cc15e61ef305258332c15d609eb060587e2c985a0d6f24bd973042e1a46e72b7387c42d62f080104c08334415a21ed1040b8305c63f20d1d06ce825d466a55517840087b74e5ce0e8104c08334415a21ed1040b8305c185a0d1d30028367463f208fd19a95585e1bda)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x499f06ab7a20610b20c59052c8396412b20b95042a829541adec080d040fc40415bdc081e88085de415de096f458082a5c19ee16f706c78f9c41496094b047987bcc1b96095b0b798326c44e2610d0651991643ec229934a809d19b1603a5011f388292c129608f30f798372c12b616f3064d889c4c21a0ca3322c87d8453260b673a33824dc3fee9501ae1c837b42edda501840482e9c2eee0dd706cbaa404e8ce0b5129256a40611cab1010b7abc40616a2696ed880da0fc176dd101d70082024174e08b704bb85ddc19eebe01861b8375c2ecaee01bb459362b5c033e7105258392c169608f3057982fcc12b60d3b0fed825bd44020d1705bb823fc3dfe0a8f066b826bc1aa274670bc995e7cd8be0abed100db17ccbfe2e476e0082d9ce8cddc01860087ea42f2608e56c00b40041a120b090fbb828dc172e17b704d48210c3f0a0ded3a9076006152e17af06df8210c1bda2b87268a9948cc219d001860087ea4affe09d106e885c5c10821ee90ff38259c1bda5f7eabffd77fc3e1a610d32918300c9b160ded3eff836bc15ae591504bf5f7fed16e44eeaeffc5bbcebfe0ded2ac55d7feb872579f26c5597fe3f4e0bd706c783a3c2fee170f1fe79db5c3eca7466a0ffda9fc2f265d7f0bbc87d94d8be16df042198bfcaace507f38c18fc9c8e866167207f58bfe16de78ff315f82bbce9fe16ef3b2f5d3fe13ba0ad30bd187e8cc67d78ff86949937ab1ff0a27071385cec15760b3b067d95eca81ff36bb3d3f9404abeff09a70fc2823642e5a1ef1367c87eec10f60c7b198085ea42e7608bb055d839ec1c4e5290aebfd4e2cc75e6c5f04b385ebc3e5e0daf051b826bcbdbd697fab6f889c43e360c9b1023823cc3de62ba5070587c2c1c36094b0bed8f3fcbf197a7fbb2692d8c83296a7fb93f901ec19bd727fb23f909faa4ff17b70b6f92afa84ff468d04cb87ffc13ee0bff06ff85cfcd7bd647fb03f901ec3ffe09f705ff837fc2e7e765ea83fc2c3cc57d607fa03d8265a80ff0a8504c2836141b2a1f95062a8213cd97e0b6f05b3825bce97e4bdf31df98afaa77f17b7255f58efe100233491c94963bc1c36091b2e60823cc15e60a4b0fa582ba42e3a0c89068c8fd0c7cf961bf8f9792f7c67717ebfba5f97afec57e6219071194afc41724abf0ba88335c15ae1ed73def52afe1d7e0dbf245f54afe2dea6c42b15fc363c17ae0e8f05479d97ad97f0d2925ef9e2fae97f17af06d7828dc135e6bdebc5fcb91c16ce096f385f522fe157e7bdeb85fc2bbce8ce08e504f782dbc18021fa9299f8342416121f77051b82e5c2f6e08d906f69b3e41351533f8b779ef7ac67f4fdf0bc982394e07e4baf0bd79b17c1b7e0ded042185d4c95420a27069385cec1b760b3b067d823ecbd0e58210b8f83a7ca716361b1c948386c12360b1b047982bcc13e61f73052587c6c12761f4b06459e0fc9a2a2b8738a09112af07f61673cb19404ad07f16f506419b10ae07f1f6123ef93824f2220dbf0601837b468ad4fdfb23387ffc8d1a177923efdb17c5d8d7bdfbb2f835bcd7bf73df25efc5bd4eb7573dfa0ef826141b0a0c55337d822bca2a61faf336f87d8416a23e2f310c8decc669227332e6082d2c7d922132a0efd7b7c2f26468caf6fd0d7cc5be66df25d7822baadbf73af25b259b7e89de1725066a82b541aaa0b65047283994833d62df8fb098d7c115e538b060192d7c1a525567326fcd86c6f6633491c948daecbca60e1b048d823cc15e60b0b05258332c15d60beb060d8296c3e960d6b042d830ec91dd4b5f8bfb8e1ec11ca247eb1afd8ebcf221435fb23387ebc177e1f613c88889c4c04e1f1b064d83a6c408e0b51047987bcc17e609d70f858386c12960df336f885b72ecbf1779382f9317cc8ce0d6f362f96d6cb2964bb30ba887d442e4a7941257d82e3ad8bf16f522c55317e2f261f65242f85bd49766579f0fa893adc1a1d485f86b79362ae0bf0e8506c2831549b3e179333cf95e7c1ade5d9f0bb755e7e2dea6fb6b3cfc7d84873e2cd706ab834a4c432175107119c95415bd439fb6cf85bd4bb3f35d734415b67e48e62338a6cfd919cf33e515304eb85d44db75799fb5dd85d441aad699f96ea89a42933f17513fa09d19c3eca61eaa0cfd0c7c191e17f706078bb34141e0e0f06eb8343c2f4e0985314f94a7c78261796a94fdf0e4d9e9629f8416838b42f2e6cf5048185c0c44e209230f8d8226c193608f3057987bcc1c36083b056585dac1436094b2b8f85c748e166b1eab8fc2374173a32e304f28238c1d656b1f8b8e82c7415d232e30b898af5a863f0cd3348f9787c103a0c1d050b839dc1bbe0cff075782614f8ed691f867387cdc1b3e0b5f069782614f55e3e34af0fc20043dba7c1f0bea87f54186a1ee7055b82c0419020a1f044f98fcc1716534f0bc55f07ea7de0d85071691fbcf03e08f705d782844ba11781f84008334cbe320c0905048240418d20c3726168f9f414220b8b1671823cccaaa7faea3f7c399ca91a08e705088222c13922e88a9f7c30bc130a1edd0669917bc1d4609a306d187c5c11ee716ea2f7d67bc1ace52eeacf7c200419a60c0905048382412120d37261685cdc1716178b047982bcc18360ddb0455888d410660b9d0b8982bb2a5df402731789b3c4969e5cd50616889c4daea0a573e7a8395a89df0cef34b7830bab1df179d0b6498dba91df0801330a918cc161a4d6720a99be8c1b3a385b058e85b245b2a65671a6283a242f2a0e950bc09f1ec59c5636f870d8346cb98208f30f798332c18161f8b31559821a8adf587339789a304f121696f84c287bbcf8dd716fb678999bc2f3a216d060d8286c11e60af305c5833cc9f61666f92e0832242e3a0bad0ff58206c11e60af30fb985e2cbf8d7c6fa6d787e3cc0de0e5907379abd41ace0d6f3837838dc7ce2585930865c1be3fee0e372e1c581be1cde0e372dd75febe1bae0a11120f85e2c3f160af30f798242c11166914add7c359c1ade4bafa0139b6bae75f4a273713889c2c75f6355113850ebe19a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0e107169cebd0242697ed870c5bbc16ae1ed705cb9f1bc3ec2c96106f68d424197609bb39309cf7c15760dbb052b820b4185a1f2705e38c8444482269134cf8e57c10260e572c488372c2f961fcb047987bcc13e61f7305858292c19960cab060d8376c12760c6b068d8212daac21ee505c485c74a1e9d5618b7782ba4142a179d05e48b62c12aa4af516a795bd411ba0e051067725862f2efe210616ac587d54275070f798342c129608cb05d5831ac1a3617db47306798610021edd045c832e4884d8e61ae6abd9863df296615d30a19832cc30ae90b6485e74f84e41d4c330c3224ae1e2908dd30d423c1001da61847282d941ccaf06105ab87b5c172e0e570bcb8295dfc420c2d443087d85d54208012d5a962441b9617cb0fe5823cc3de609f30fb9832ac18d6084b343a9063c159209550b9482a24148a1781055c8209310c316ef336f7c1862dde0e2d05b7b060502421f6106c7ab10300c309d73a33838b43ec2c180cfd0c2004ea0e5f0725439881c3de60aa9065485be43df217db06e082e84a60e1780ddd0c26141b0a0c550427824dc1cde1f8f0b77af68417aa1ee706f382f7c1c7e172f4a40b38837b430b6706b3bb6833b4316ef56e07b6871b421f6178608315b1b4316ef3a3385e4d33421f650472995042f5e1f2f4f10828b4cdbe08aeccd0c27bc16de16ef70d0825dc135e579f0bb7828b480fde1a1e0d0838dd7d41c1a18b7785bd4af3e44eedf50c5dbdbd430a2d789067a875d42a6a1062f6ba86eb16cea1fe6087f9c2fce0bb7293f75a874d4217e6cb50dd19c2f26aaa0d350c28b4d07dc6a18bdba1a86145afcc0fd50c5bd4126e16ef0577913bbd5434b4f11386aa862ddee4a0e550c30043f5216ef0bbcbd48413d20de906d3820dc196e09b706bb83104148274670bc9a928502429121054287e14172ee4a1f920b0603494309dd0b7787f34105a0c2d0516838b414ee08770bdb82e5cda821f8547908291c128e0d470b9d83aec1b761ec705938249c160e321123109ea831e4309dd056985bbc1c1a3d81047a83af43d8e09c706e385cec11760abb0ffd8381c144e0a07054387c1c3e4e1ff904028281464220b39046987d4c13c60d3304b983a4c1ce62b7105bc7d48612ded520da90d01fcd4fdd5218b779d19c2f26579f5c9071486142e16cf06efa36037243176f0516a73041cde1f8f672087b9dcf81f121a03f9162b62431f65047285fdb22431fa90b77837a5af020a36c090c34a53c41fe21a01382f543e9ee7c0cf10eb88412deb620d710c25bdad81ce2185ea87d3c2f3ee7c0db10c213dac4308010b77a6084130208d106688369c13ce0e17044b838042e0217a70bf3a8884130a0d850733ab7041d4da2218b77ab0841cce9c213a3390cecaf3d9c218fb085d45f041ac218bbc82e956842468d074b6d0862dde1793336f87d8453120add5c1085b73f043898107536e086163a0b9d2dc0660861002bbc10bbc8261416dee7c16be08282412120dd705d2930b417161f8b047987bcc18361f1b052d8376c1a360b5b11389a953af83427f0bc9975fbcf8316ef06f382adc136e0bdf61406ef062dded3c105ea8379c156e09b705ef838fcecbe172ee9e0c5bbdeb820d85203f8365c10120ba7075b833dc186e0bb756e0c5d44e8ce17932bcf7d70616def6c105b3820042dde8ec168e08202418120a0904bb833dc1bae4bb30b9287d94c10e5f070f7b74706a0fe647f0bc982bbc2ddeaec14f609317c95461ed6cf60c2e5da7028980d760c23c4126e62fec760c30dce97df6c18ff382edca77dd6c18b7aa6b032d830e59072a85e9c161e0df707078323c17eee880cd60e7305f982e2c16e6085cbc2f1e0c370733834bc97bde2c1866c8319c169e1f4f4a607f3061ade1f8f341f773062ef2acc0ce60c5b3c1bbeae40d660c39bc1ace16ef0fc7a530417aad8c0ca60d4afcd8be0e0305818315480fe3f0706eb763061bce0ab704db82f7c1c7e705f5a407c307d48216f50516bbd052e820cd9063387f5c169e1f4f04e787f3c80fdef41867282b9c116e0d4f0bcf8357c3ebe407ecba0e39041aa283415da0824fc2dfecd40dda0fcd0417aa09e7075b85d3c173e17df30df7cd079a821fed070b825dc3d9e095f05ef9fafb068308d105d38299c2dce0de7048b8325c80fdcd41e8a0a150410120da7041b832dc136e0d77057b9fafb0a83de410f77839bc1ace08010b7787e3cecbe0b8126168ba3ca57dd14185518225c19ee17cf0baf838fc15fe5ebedf20c33fc9295de418b678377c19feae41946b94afb9c8338d7295f639062dde1f2f0b9785e3c2f5e0c37073383abc12ce0baf051b826bc1a5e6bdef520c30bc2ea2176ee520d4afc19066c5ef920e81055882080904bba0905cf020e115fc0609062ef20a1104888375c176e08e522776b107c082177905088244441921f7306f9823cc17e6086b074dba104196e0af7113891d0bd0831eef1138bc10412be56def820d1d0c10be3e350b92913bbc083cf8173c0681061d6e0db705cf824fc83fdbf81e7c0820242ed20977047baf8039f03682106f982fcc1d369780ebc0db3e474a99781b510bc603cf03db8165c082bdc127e09bf2bcf82ebbb7030809075b82edcaf3e0c36e5c0ece041b6e0b9f20ff6ce06126edd80e9c0d47944e921f730b79823cc3de60e1b04a58ab23bb030e6f3a5f87d94df6e0abf7700636061cee0d770bef87dfc15fe096905b48df041c3608f30fb98292cd04220c918e09bedc1d5d89818677ac603e30326fd295f6c607c30208e90f8b9d073c3031eef50c0c7e3d83030e6f071ba2a05ad02084f5b409a9fc11ca55677a4085fdbed031ef3202c6da063eca6a7eeb40c2d9c13ba0ad34140825bc109e0b6f0577bd204a67e1f774640828db9503ee010fd762a0617aa0de704db87d3c2f3e0bdf041fb0a061c7e7bdec140c32f4157a0e33049985bdd99020d293a7f73206aace0d8ec640c24dddc01f4819b5d934236903948174409ef7b29031fcd0416830b4145a0e2d04ef87b7c15be) (ReplayFast.packedGroup 6 0xa2d042f87cfc117ed9915e4873ac781026883042f7dac62d9e0cbf6b58c28b4d10596b184a6824b50561a6b1ee2885bbc3f1ed9514d58a1a8541019ab1eb50839bd4d420bb7515887f34105a0c2d045faccc43e7da2b18b7797b7b8563b4810b9760ac63e1ace310b928295551620a170b678377c19fe0aff4098827fdf162afe1065f828b4636e6442fc58e5544191e0cbf05d2ba2c73b420eaed458c39bc1ade0801779883a043e2e0897409883a5d92a295510bd385f9c174a9da107337bcc63dde1f8f0b77a04c566620d2905d29362d8e621fff654071cc613ba0ad36598bf5442f461fa30bd78210c57f1cb318b77b2745dc020c2ed998f24c5ba62bd3126c585bd55fc2c411042185ebb7a63955132ff774c6114a0ea54f5087fdc13ba0ad3046c82d455fc20ded0fd18218c5d620e9f05149001ceff60b550b9d8361c1a49c9318b779d19c3dee1fff05c787d8595020b513cf882efb026317930bd287e94e8ceae310b7a9ce2b5c632e4732ff738c7e8a2a3d13a3387d859fa2175105a8b08c5b4620c8f0bd38343d0461da318669b88c4103a0c1d050b839dc2d9e0ddf067f9f1dc1d5de23186b78359d0461c23184a7a4d43046308010f6e8334d5062093d07518268c11ee17ff05d78263c14a60883066d87b6c13b608f304f982fcc3ee61fcb062590c8350638831481887fdb1063080106c087bdcbe0e704cc818e7f443f5e178f2f839e12c4e6616f318b89ac1b3fa31f8f7550a7e841bddcfd1df20835bdcfa20d510f77a55442edde7d18f779052cbc961f8f21ddbaf443f5e738b04577af464a2679f129139e4453f42170f046cad94574a26006d1e8c5e4df2a2ad5106b3a774413defd50cee8c7b7419a6d9d1071e824f415460ea304d18368c17a617d3047b8263d3b42716f05d7767461ade1f8f6ba8add4593a309dd056985e8c3f4608630b9e87cf418660a330bd787d943f0a08430ba89e9d4e5e227213505963fcb0e63089053687eec10f608050ffc8354c2e7608bb0baa8235412f60c0706438361c3e8e16c70fe3839ec100e09870ba382b1c2f8e0c010fd487f0c12ba16ef050282d0db1a20d415fa88348416620d250726838a42dd20e9cec68c30043f521fc304ae85bbc3f02097105b0821e4167217c304e285f342e9216e9072e6fd4618020d4119f882de41a42780d0642827341819b751ced0830bbaea317790669aed44103a0c1d073b9f1dc191dbb51f9a8a4d4413dec1a10fb087fdc1c6eb160f9a8c2d941ccae35149a8da47c1c1de351acf79b3d444e24b4f0ffb7f54615aa1f5905acb068418a25874d6a8c7bbd2aa20cbf0b878217c119ee550caa8c28b5ad81e551c090828b415be9ea126c57e54611ca1eef6ca8f454411d20ce9044bb25475fc217e70516bf3053121d151ee28a854413deafe0d0a8fc9443f1e8e510f9b8367c1cd20d69042f8995c145a4330c728e7a850d420adedb28c21ac18d608f30f7987dcc3e3617cb1138be78374a30e1b068d823cc3de61f730f8d85f2df3c1f2518fc785bbc1cde825126c582adc1c7eb480c128c22bc2e5e0c376f50771462d9e0ddf057fabf84197e0a2d57207d14619a60859062c829641cb20855402882074183a16cf06ef833fc15fe0c8f602885e4c11caafe1065f828b5c0a352bf1fab87d7380a3ff915f20601461cdebf90ffc8c2d44e8cdbf918f6e8334c2ddebc915ac8838f4127a0aa307518268c17461f17047b8263c4b820a4b04a5823cc3de61f2b066d85bcc14a617ff1766837b4137e0a2d2b7882ebc62ae1f8526448c0b4e5e26a0b04029abc41bb20b45058f6d6461002fa110bc9b66441d020981183d85f9c145aca40ecc8f06441bdae811040087b744caea191056c85b642fae4235067c68646eb16e880e0c8e5b041bee0dd706878363c145a0ae932ff85c3c1496094b7208823cc3de60dcb0b798326d5522c1a105b283994181e46f705076aa462dde1f6111a7826442df21ef9059d85ce53cc2173b04078cb15c3c1bc91cf88be8442f26e4914b60837dc2f4e0a2d6f88997fdc822e010f248c2395512298916f88b80441806ec116c0866246112eafe178086a2461002c091074082604112eafe1132b85f9c145a52bee048f7c45c0220c0376088995bbe230935528867c463dba0cd3071e824f415460ea304d182e8c3e2e08f704c7897041496094b047987bcc1b961f2b0fb58336c2de6a3110bff9d19c18a6088318ab68c462f2608e557f0826fc145aed11132b9c4b3da2316ef05d78c55c3f0a4c89367c8c0b42f5227a71091694463f1e1edd0b77ba204145a175d0bb7a9844cbfe0dd706878363dc82217790574a53841496094b0fb08264411e61ef320f982a2c1b961feb064d82df43df20b3d073e87f64fd0da61185a88239413dec1a0fd08dd19c3ec2821105a883544bc96414b05748292c11e60dcb34c4ba204145a74cb05df608461bee17a705c78375c1a1e52faf608c277415a608e505a8abf84121a17a30fd1b8b83c8230dd7068794e638823b1211f17997fc570ec1a0ec08c995de022e8118fc7ba204145a0adf26c57c04610020e8104c09b62c2fcde0118400b3f841b020cf706ebba20411ca0a2d05dbabf8616a2c1a0e7f0c20043dba16ef05748292c129608f30f798372c2de60c9b71f0834f41c7e0b0106408343d6902e88104728b804145aa080f1f0e378562421f8f7440828b4cbfe2e4726c5b06842f5e084315c36378610021edd0bbca978415b216d9067c69787d1020a2d60f085dbbf3c316ef0fb082a4443ce16f90f7c82cec2e729e610b9d87fbc4ff2e1e18fdd85e15f5c1c1e18b77a6b8419ea09ef4a7087d8416a2234f0b7c87be4167617394f3085cec101e1fbb0bc285dc5f5c3581922f882a5447a19ae184ee82b4d79c217a30fd18363c16a208e50406b8b86128e5873075d87b54124e0b52de70c5bbd29c2234f059d826ec2e760dbb052382f1c44821ff4ca70c5bbcf8de0cd522b77138611069fa0c270c2d4411cafaa0dc70c7d852d41d8e1a0c3a0185b4c2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3f593e3b7c4263fda0d77073fa0ac43f7de109cb60a55443f1ee20973048285c1cee0d7706ef82bfc197e37c10647a76841a36f6810757798278c1208e96b10718272012ba0906cfb70237413d6210f9b85d7c1c1e085f4ed0834bcc7320ba50479821ac7c69e209ce04a26043ec2ac0906cf8377db813812106876702611ae09576b106b026e8ce17934804b9025d01208d76290a2603c81316ef044b83a9c2f4e17e744c095e7c14220e66f404e20242ebeaaa104ab62027a012f061067bb91c3a01381210bcb64026196e0d77409082f5b80130c010fd4834a563e20809068482c241bd20da7041b832dc136e0d770b7ba01c5b7e20b9704ac838b571c2a180edf8c5bbc11b2b5f10fe6830b4145a08770bdb82d44e8ce08e506f6826a41af61f7b047d85cec1d760dbb0f6382c9c128e0d273d4a6d7c7d102f1f104fb8239533e2b9f10bdbb1a84d8bdb9f186f6b2a8509c199f18fb082d441aa217b72704828dbe3e317935a906c7c7d6e274670fb0b7bc4130a0d85072a83155e1828570ef78c7e3d6de19ef18416830b41c5a0acf0667a5ac43f2db6f1e57887b9c1b3e0ddf05efaabc4105a0c2d07168277c3dbe96b106ab6abc7d102e7c0e578fb3c413fe08df06ff87bdc1d2ec2f174409a9fb85e3082d0616838b42efe0a7f4b588275bd9e3f0f10478b014416a20d5121dd9792c8296738b2a33822bd02620883447887f34105a0c2d045fb38c43e7d88f1f4409ac53e1e3d0f16db88235ba1e3cf710516838b487ea233917238255c1b2e0ea7066ba04c4a5f6d8e0e7b8eedc412ae0d9707538335d026241bb744085bd43ea2d8e11d866edc612b28980edb8c25641c5a8980f5b8c2b4c2f2608e54ab8838cc112e0cf70be785d7c1c7e0aff4038bd5c411e28d710416830b416fe96b1063f635c7d10274fefab8c7b5c12b20e2d3a7f655c7c0e285710fc7a61c572e1857186c28235d00e1b971f8b8bf9c411ae09590716a26043ec2c520f8b8c355d676209590716a260412221f6160d082b7bfce316ef4138830b4145a0e2d21fa8255c1b2e0ea706f6b06846a1223391723832ec13767261055d836ec14ae1f2705e383a946422224158709a67c7ce20e5704a59a1648ded8271fa38823a41d4e095944c087d8583429ea1362f85f9be8e3e47104aba91c5d7620856f238c2565a0e1a471f440b3a8583421f6144c08365cc6bd98718ff68385c17be0cd74038825641c5ad071e0c087d855541e07184788236415deffb0c038c39557741ffb1d7f0b0ec42ede0a2d5bd883955774216cf06efb2ec36f631f8f59d8aeec4186e0e67069783abdd102dea0ddd8f2ec5d76208e9362f7aec62dde0e6f770072ec619a6081d060eb8143676316ef0f7382adc1b3e0ddf615870ec63dba16ef0bbc826154d620c59052c82e5410aa0a55132bbe6c41a7a1ee706cf8377d41020a2d74407e6c610021edd7b58a46c415b216d9043385f5c129e0cf914a98f9c32363a1b16b5885f9b4363ceb10fe6820b4185a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x985072aa01c50ae2955106bb82bfdd1620cbeebc4f84243f9a082d0616828b41c5aa8894ec4ace251712d38904bba8e24151d8b89865bbbc2412adb389f8848235ba713c389040482f5d47130e597ac470e27bb12f589072cacc242f2ddd89f3848365b3b130da7070b83a9c182e82b1040b7d627d91274670fb0b7a25b912d6890b92ba624136e0d570f6fa0ac413bde989f8c482f5c4172c4e1051b7c62703121797627097c1d85120a6504b28aebb0313a2896144b13856611de8985bb82f7c19ae0dff0547a8a243f4ac4e104d775a27b912da8904db8343c1aae1edf04ef87e959c61da89c098bca242ef29c89627082f5d6611f289e144882e545121ed74c4485d5b45131751498470a2610ae0aaf0657828dd0561dc8984fbb0bc33913418740307b2262f26888906ab87b5c172e1797066b85d5df11298890bbc82e9561c1f8898b9287d95b1c27940cc44c5bbced160856d444c20dc3d9e9ef0c444c24dd2612ef095f84a022505620bdf0f7fa7c2301130b7f04efa7c237e130c7f0f6fa7c273b428f08f784c257c1cbe82b1052f63c2796121f616d84b9c258e12b308f384c7edd2d620c76e384fec2556120caefd84e5ac556120aaeed84c25dc151e09af5584c2e9562c1cb09c430825dd86120a8ed984c223d05621f0ec984c2afc3e7e82b1045f70c2619a69da14430826bc174aeaa1317897354ea0e6cf10f798342c11960bab063585f6decc21fe10518a1984a2ea0ae904c485e74875e) (ReplayFast.packedGroup 0 0x4b78213c16ce0b6f0f77b0025af12))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 13 ||| pos 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 13 ||| pos 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 13 ||| pos 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96)) (b13 : f 13 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [27, 44, 65, 85, 87, 88, 97, 106, 113, 128, 172, 193] := by
    by_contra hno
    have : (neg 13 ||| pos 22 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 27 : Nat) ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 172 ||| 2 ^ 193).testBit k = false
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h27, h44, h65, h85, h87, h88, h97, h106, h113, h128, h172, h193]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b13 b22 b32 b42 b43 b44 b48 b53 b56 b64 b86 b96
