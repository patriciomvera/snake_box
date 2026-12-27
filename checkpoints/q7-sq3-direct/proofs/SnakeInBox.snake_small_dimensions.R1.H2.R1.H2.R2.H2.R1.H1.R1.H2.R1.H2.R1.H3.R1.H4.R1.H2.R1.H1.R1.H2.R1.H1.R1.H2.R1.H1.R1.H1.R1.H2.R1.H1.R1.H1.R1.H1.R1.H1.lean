import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789811215)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 97316510998665)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980840614172431630340)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 14698143899) (leaf 12550627475))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128105521160359) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 33538124898317)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 61027123585067)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135802102669463) (.fork (leaf 100617327796375) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 119311039013061)))) (.fork (.fork (leaf 128107668971721) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 121510062301381)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 61029271330887)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 122609439695047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 121510599237781) (.fork (leaf 119311307415701) (leaf 134704738771093)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 65427317907527))) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 119311441748119) (.fork (leaf 122610110881943) (leaf 122609976631447))) (.fork (leaf 118211661586583) (.fork (leaf 1777753) (leaf 53332287348809)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 119311307448473))) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709)))))) (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332689952801)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))))) (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174052606756504830124) (leaf 1957999))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))) (.fork (leaf 62129856946225) (.fork (leaf 62129856913489) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 62129722695729)) (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 140204310323415) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440295481)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 16846315755) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959))))) (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 141304358985951)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4309325) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4505991) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4473273))) (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4424145) (leaf 4456913)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4440531))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4538837) (.fork (leaf 4424153) (leaf 4407775))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4440565)) (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 94569274638376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236)))))) (.fork (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 1925235) (.fork (leaf 37716295688) (leaf 37850546188))) (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38387613732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38521847846) (leaf 38790381618)) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 41478251061))))) (.fork (.fork (.fork (leaf 5128809) (leaf 5145195)) (.fork (leaf 42820592185) (.fork (leaf 5227125) (leaf 5309055)))) (.fork (.fork (leaf 43625996859) (.fork (leaf 5390985) (leaf 44297167421))) (.fork (leaf 5407371) (.fork (leaf 5472915) (leaf 44968337983)))))) (.fork (.fork (.fork (.fork (leaf 5489301) (leaf 5554845)) (.fork (leaf 5571231) (.fork (leaf 46310679107) (leaf 5653161)))) (.fork (.fork (leaf 5735091) (.fork (leaf 47116083781) (leaf 5817021))) (.fork (leaf 5833407) (.fork (leaf 48458424905) (leaf 5915337))))) (.fork (.fork (.fork (leaf 5997267) (leaf 49263829579)) (.fork (leaf 6079197) (.fork (leaf 6095583) (leaf 6161127)))) (.fork (.fork (leaf 6103631) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xbc7c8a6a072d83a5c0ee40f6703dd03decc0c68aaa225ea249d0ca0d8162f1f214e01dce07b403df1818d141c0a0f02840142415540aa70797a1e391e0ed97b05a581698169c0b4f03dc23db91ed6845a044f0231d0da086d1436921b101b160d8e038717a210dd40dca08afc5e5854db78f914d40e5b074b81dc81dce0f6703da01ee81ef65fe9429402ae815765dcd054db78f90ee40f6707bd965dd0af860360783a299c0a60053203b121ea90f428b871dbc8fba877d009266f1f229a81cb60e9703dd029ec38988aab42373a53861517c801536de3e43b1214c414cc07aa43d0a2e2cbc7c8a6a072d83a5c0ee40f6703dd03dec8f320f6e6ff6a16980f70887a02e0141007dd44edc1f678efa0124e86506c0b178f914d40538029c8396c1d2e0772077383d9c0f6807ba07bd81ef80c8c4d114327229e8b5400d7a46bda35f91e5e866e066f819c88f388d1e034b01ac80d34068e036821b45621a06c406c581e390dd8070e0375549caf1f21dc81ece0f7b63fb5e3e43b903d9c1ef65e482cbba15f0116e5e3e45350396c1cbc0e9703b903b9c1ece07b403dd03dec0f7c5fae2fe803c1d10f65fc4b2e35e3e45350396c1d2e077207b381ee81ef65fb603b1221e8bf868b7eb2215e3e45350396c1cbc0e97074d01dc81dce0f6703da01ee81ef60c2a5f155e3e45350396c1d2e077207b381ee81ef7590abc7c8e5b074b81dc81ece0f7b05a581698169c07b847b737c2c1e0edf9d442b021e8bbac1d8abe9a8c1e029717c801536de3e43b1225b80b800b8b0200a2a6dbc7c8a6a072d839781d2e0e9a03b903b9c1ece07b403dd03dec15b63eea1f678efa09a22df7803c72286c113c1ffd6f2aabbf908e8c4f2bc7c853e2fb72361d0d880dab02492236811d4484a0f43040142f136058bc7c8e5e074d03b9c0f6807be2fb087c2d0af205788ef909274328378f90a720a76072f03a681dce07b4037d21bf155fe06c4036401bb01b5e30fb0248a1249be623cbe1536de3e6f9122af81436050c03c723cbdbe420762429702e2cb02c5e3e472f03a681dce07b403df158a1639a86fa437e21b100d900d8706d7812450802de3e472f03a680ee40ee707b381ed01ef608ea023a01e85104eb0e3047f87aaaf8ba296c0b825e3e472d83a5c0ee40f6707bd830a8a08176361536de3e472f03a681dce07b403b1225b8bcaa86c406c382e2ecbb42a6db02c5e3e472f03a680ee40ee707b381ed01ef607be04df0143810f6597145bf17b31183c5eef03b1225b83456293d0890a1e391e5e86b24a515e66852f02499b02c5e3e45350396c1cbc0e97074d01dc81dce0f6703da01ee81ef607be056d901b02242beea1df401e391acc86b46b958337c0ce4058646ad81ab015cc0b5a17f0024d90a7d3f66b02c5e3e45350396c1d2e0772077383d9c0f6807ba07bd81ef8bcaede9e48afa18580e1c8e1f43620363814bc3eea276e0f0c4a9f650a11f678efa00da006e9036d17aacaa6a1e3a124e86506c0b178f9127c0a76072f03a681dce07b403df0913d558c654a124e86506c0b178f90a700a76072f03a681dce07b403df179e80f1c9a13044f0e64c54ea09ea4463a22bc24cc85782c3d04014493a1941bc7c8539053b039781d340ee703da0361c0dd8082744d723e2af1f21dc81ece0f7b052f0efa07dd44edc1e18953eca1423ecf2f1f229a81cb60e9703b903d9c0f740f7baa6b58162f1f239781d340ee703da01ef8ab425e5543620361c0e1c23eb13df95c903d5578f917161d8a124e8a9b4328218b00bb25e3e429c014e40cac0caf06f701c7819b41586bc7c8a6a072d83a5c0ee40ee707b381ed00f740f7bbb9b040142f1377c1104c096f04bb8391c1c94074003a103b981dd40ef703be03bf8b91c5a9c4258012c409640966055301550298c8eba4683a1a150d0c866e0338819c80d180692034c81ae40ce00d2f06b381a44bbf45e14443d59cbad6782a6dbc040ed642871782d183c1c972f0487768a618b32dc24d780c61c08b5605ab81de573043bbe16fd1806153694972b208c6c4599618b603b62286dc1ec2a6d14ce0a66089083b591dbcc601588682ee849fc1db2080289276e9da104410fc0886044381114093c0720039201cb80e620738073d039ec103e5c8e2ee822158bbaa887a043d81c890e4c8966052ddab88733a2d3cafb027e316fc58cfaee6965f50af977260960096602aa16b3ebe4d7631121e0a5e05c3964217d9e504005a581698169c0736473537654bb748c2abb1b0a9b42f121941b02c072642870231d0da086d1436921b101b160d8e037101c080e1c071a06ff837281bee0adb02c322ca91656857805cd02e7c0be485de465b217f80ba409d64274216910a600c5609bd0a9b6c0b03078bb1a072642870457d2486231e2f776ab21536d8160391225b8bad48c1e2ea322d2c0b4c0b4e046321cd91cd486d04368a1b490d880d8b06c701c080e1c0dff06fb8457cbae40b8bbadf05e26c0b016057b1c1789b02c05854595a15e2430c2a6db02c5d4f03932143814ce2dd9436821b450da4903c43620362c1b1c07020387037fc1b9404ea601921789b02c0b4b02d302d380e6cdd421cd50c2a02971751116ae08c64369236381bee203047fb40fb45bf31fc873522d398fed74f80be4857803060b4782f1215b80bfc2caeb59a24ba2e6e974c90a120aaa2e4736c34b90a1f32b9f48b4b02d302d38169e05a82e8197480ba4e8eab2e920eceae91a11981cfc8966ba395d012e8e2259ae7fc38fc1cde0e6b6e458734ab0a22158ba268eae03e203b39ba0e0a5e2d5c0789ae86a3a781d8c87c043e12297ae35d71c0ba12dab8073f5cffae832644c10f773f61e1e8f0e4743dc8b83a083bdae5a41d49b91a3a9e1d96dc8b1d950f9a07cb3722c7cbd635cb61a5ce62e76a39b81d540f8703e6244110eccd68f06afb5f9c3c442499193edce74535814d80f64e4fa0b816422080085e1425c012e41c8c0e7f03a081dc40ef562ba121e5ccc4233038fc0e82074c074f01d58b91c5cd145a796ab43a8d5f60ac28d910443d017083a8d585110ac5cc345070283c0a100509055502a9ec4dc10010bc2dcaf425c012e41c8c0e7f03b881de81dec5cb42b53212c409640554b5c905a605a7016a00ef0dc8d1ddd5ca1472f81ec81f0e07c42e5221698169c05a803e1372343e055f60b1f485c23b5508b72d7c021e80878431c1f070f84077ea55a203c3371c018545c8f45a581698169c0f976e358f96abec2eea855559ca82cc016a8b8d685542e4221de81f0e07d9b8e1568f0f115c8043b881ec80f7971c20bc2dc7842f40397c1d360f8f2bf1014b83c2571ccb8e0d9736b48814b83b5558510a5c0a5e4749052e052f15851ad8e2156ae975afd2b0a22158b64a5b8a42be021ec10f408760e1fa21bc1b0e8d8a436321b101b160d8e036801b700dc006e906df037680db40dcf071b05408b83c5c4b03b301c841d8d706e124c8c9f45c3970fd171e05c8073703aa80ef40f8703ec958843c441001b8745c1a4205039dee1cc397ede641001124c8a9b6c0b1706910fe044002208392db6240c2a288212dc809c889c7425f0267cb7ec0a9b6c0b027681c9cd63f0394211684fcadace140d077103b0a2e1eb2fc1700080085e1464fb7015179e0c6f031c01d641e2c8768464da30a81af48d7e46bfa19b80ce40ce7066d81a381a0c92da1536d8162df296f880eb823c146151441096e404e444e3a12f8133e5bf2450d82278473e5b1b42a01fea854db605813b4075e4260025fcb6281450075f21d810a18045a02a48a0682002205ca142c80ab7a4076a2b71b42847dd44edc1df40f0c4a9f63ecf02462245db7a65ab62a9a8eff9db29121820021785b79a84b8025cd68eab2c5aac820021785b02c0ac70565017a01d3607b20202810200f088ec6461502e1cb56c09da078f36e51472e0f566dd5219b819f40cff034601ab81af4048c448ba13910c9c897e05b70567823841941b02c0d5a2b11abf800940053e065b830fc4b2aa4eb065b21164175c095f423c0245d0b728682694a019c80d1c271e153687984286011684fca84460a3722a5c0a0a8c4bac3d58622dc2a3df9169e05c2adb35b5451d0210f010dc24ba06c3a36290d8cc3391f080f838b5fe431c2d8695b390d880d8b06c70efa0a1423ecf1f75064450da006dc06df01b68091889174a810236808f05b5e44932253c08b209366d8488efed8142499124e893f4a37012800ba0093644a736c3014ee2aae49743e101f0716bfcb69c3bf50f0d0a9b461509f8cb558076444b7010e4086c238c46c3a36290d8c86c406c5836380da006dc037001ba41bb406da06e7817001536d816288212dc809c889c744cf96ad813b407904260025fc28a007ac6d8a01e6932ae054947c50c6e039e01d680efc07c82195a21ec10f40f176d5c0769ac0b021d8387e886f06c3a1b100da0c52209a204d228910a9b450d814301c9cd63f0e510b4fb1b1094f0547051b98664249d153684a0029f024fd0f208459b56f0aab42ef21511258c3bad169f65ce096204b204b316bdd0eccdaadb0c55af243d901ef00ec2daad86395ae442f0a327d18de0638073b81d64217e8d074337035e8ac288c9a461523a484933585110ac5ad4443d010f07c1c3e10049b2341d0cdc068c148715f61169e0bba7d7158d743ae01c840e7c0ec605dd4601854b946e82b101cc00e9c077407b303e280f925ac144b302aa81d8edaadb2f359ca2cbcb6af4b55a3b1e14bc5614442b021ec0f0a8c2ab5590a1b3bc90927454db60581436089e0ef229fc108b2597a127f087aac29040045c394284a2084b7202462245d138e84e4420c8211ca05e206e0c8c04d002a2875c1dc6410050bc4896f04bb812f012f4097b0723839280e800742077303ba80ef80bda05ef167e01dacda3b2ce5a15f01854052e054da22dcb4ce5a56075d225b8b4ee8b8b23cc83bbd16ae2f4542d3169d03bcc2a6d0ed88a1bb4bb0927454da2b6c30b286c4036c0bdbc6250093f476db1df40ee0854a62230926442b0c3fc1d748b871df414284122ed037189d0936ad2011e641dde8b57044f169501d74ae7842d359ff8493a2a6d121e096e189a050a9707a87794368249ddb3f685c00362024dc14ee05561f750c444155685450ee10b7e2b8c21698b3fe0b8b1d750a9b429402ae815760aae02ad167310b500b4b02d302d380ef28eef6d052215861fe0eba6d0d01db1707ab13542500249918540b871df414284a0468936448ba19c4151c04aa61070c2a05c38efa09db83ecf1f751408d0ce20690281002a6d09d85624076f2297c8dd01dc2b3f6076c454da30a8b3fe0eba4298829980ee08ede63beb0fa85c38efa07d9e3eeaa1990927589aa24dd89cc2a6db396857c2cf0a14a015740abb0533814c80a6057ea075d23b790ee0d7185df4142847dd405a605a711ab414f63b3f707b0927454da69380a1c09cf46e3a37290d880d8e036c01b482a0459cc45a581698169c08ca43bca3bbd08b22f72127f05c0ae3156c70eed0401454da1789141c0a0f028401424154e59a344b7825dc0978097a0723839280e800742077303ba80ef80ed6476da1db1adda59ad03bb22d3cb19e8a6770930a9b42be021ec139e8abb053395fa8b21685a605a7383daccf21cb80f640f066b47c31caccd21c900ed4d691b2135995472f81cc40f08d7dfb21f04014493b6058b2f88411043f02218110e0720073d81c990e528e4f6cc0165f510f644bd45a58231d0da0916334910a9b455d8cabc77ea399eac288856b13705d04b4d0f7f45a7d7499dfa8f6b8200a2a6d12dc45a21c8c0771ad71092744df165b512775852124e8a9b432836058ac28893e0535014e00a720a76072d83a5c0ee40f6703dd01958195e591145a581698169c0b4f02d401ee11edc8f6b428716525141e05080797a1e3964c4045a2bf32cac0ca942a6d0c5805d92c0b164d8ae468df75d7e88ff0ae568d8e1d1b8fba91bde0e3e05c3833680ec4896e0ac30a9b431601764b02c0c1e08afa1c390e2286c4036501b400dd20dee037d01c780d920cda02b0a25b80ec48b87052f0efa078624edc2850953ec7dd43ecf0200a2b6c0b0a85792a9a8209d0f1c84c6489f05c0225ec0fb839883ba81ece57ddb1f55908625ed718872356b88200363f9102c087e0733364050a136402b1fe568f1c9709be63cd58f744df0142463cc8731074d81f12b6fd63c90e620e9b03e215b383c2563b5897a8720074335a3c3a855d24b1b4d8e9439040fb820022499b02c58db6b8f21198119c08cf075581d680e7cba1342941428686e43a1ab71c399c0ea15b8a0af9633e12cc0aaa039083b1c0eb8076103b303aeabec562b416fe58c22c62162a41d76878403b503a181c960f06add9096f077556c78284962e912de0e4703a003b981dd4549a1d7556d9020021785adc284b8025c839180e480e7f03a081dc40ee80ef6ad4d077a07c388ea0afd61d9a16fe58a643d9431c82003628908140816ad8f56b82b63a15880e620e9b03e215b0abf15615d0af80b4f2c479622112de0e4703a003b981dd40ef7077f44bd85350396c1d2e077207b381ee81ef712f6b0c2843c2c3d9620d1f6d61ceb0e68b8e073783aac1dec07b903e2161d0767421f80e400724039701cc40e700e7a897b0b86add705e1464fb0ce4b0c458674637818e019540e7703ac81da151a0326e7c1c3e10219090c70ad715b3a0fb2f84e0f08076a07430392c0f100726078b01e241e0c0b7fadb1268e2c1b01e140f08076a076b03c1c1d0c0e4b03c401e190f008eff439303a1c0f120f0611e1221e8387e8d87436321b101b1c06d0036d054080b8256eb42d302d381e1ea39f1e1d0401443d8646c10dc043a021e0644c349c0e6603e603dac1cce0f6a07cd01d400f208eeb0413a361d0d8c86c406c701b400db415022c0d90ce6b7141698169c195707cba77907cb417890ca08bdf02f8018640c340c36061b819640cb4073a073b03abc0eb00efa07bb01f181f5e07dc05eb02f6cafe88b4b02d302d38169e16fb47d5a1f491f368a0e02848540110f61e2aafe48aaa897b57d82b6383e6dac28c0fb45c3821e8767c2e1ab72c2a6d14ce0b871d75067158771b5b4d110371dae44687aafba57df2bec56df85a795a3c7bf55f6c170e3b1aac2885c2021f0f7e8200212c0096204b204b301550af928731074d83d9c080a040807633585110ac4402124e8a9b432835e05af5a8539053b03a5c298c8d074342b59040cdc067103c721ae41ace0a1b0a4b862d863621955566581ee11edc8c4b0797a11692d741005124e8a9b6bc2853191a0e86856b20819b80ce2068c035c819c01ace14970c5b065550c6caccb062581870595a88560f2c95851110c088702220399d0e5287364727a2858285086d04368a1b101b1606ec037518fd839001cf9ac28887a7c110a9b6bbaa11980e400e97075583abc0eb40e86439f2299c77e4f81a153694c64683a1a150cdc0671035c8359caeae8e5e074d03ddc0f7c0f0743b12299c0a1c043c2300a669c2242410605bf017080f7094c307b723dad0f1c91788f370a9b6b6395d2d42ac5614473d8399d0e4c912102870b32c2986cabe0e4423c1ac290562039901d380f6840324258025980aa814c64763a341d0d0a866e033881a300d720d672b9a81e1508795852ac82149718d8831ad0c6caccb0c5b0312c595a8856702339b911fe0e64c75fa0f2f43d521e395f181e860b5358a20c5409af036201bb0503d5851adc4843e2b8c95b26b7255b24391410050bc48977025e039280e840ee703be15bd463ccd6c703bb22a6d0a1c56c9054da3ae914ce096e04e7a371d1b948dcb4362036380d9006d80369036bcadf20b8b20f90b5705ab03bbd741c7d8e10ac56ee076b352684fc60eba443d0776ab639a4e9a040a9b934156e5ab71b5b9153f08c5f2b72821eeb71415f1c9a43b3ab6741e26b6c43e6ab6fc15f01856e4d2ad9c56d843c2214240a5c0c2a3d5b56c3193f56d542be08ecdc9a4c7990a1207866905b181510ac30ce478556c22a51b5b18ad8e1911452f0e66573c415f1dfac85f10af82fb27ca72fb27c0b0a0f05539528d10ac56bc2b5dc605843dc337830a0317c53f06446080085e144b7812e009720724073f81d040ee40774077b01798ad4c850903b521700ac288856ad4305c02b47158514744a6be3ff30a0f055388e8951a0087b135f096ed53f08eeb5ae721ab91abe866e03388341c0d48a15a169e0eeb443dd61484df01424acc285a605a781de11dd6d614442b021e8387e875c46c521b1914b60d8b06c70a4391b7c06da03462346d0d1c95020337019c40ce40d0706af81a08122e847804932249d1536847c023d03b7d126c84a011df824fd0bbc845902a524b18297030aab21c39681d2c07b203de03c190a12562e351106110a4ba1ac91acc86b446b5219b819be06720673833fc1a8c0d5b035603398a0440aee05ad05eec5fc03a7e091924cb09c530e15cf10685563e14c3ab1da1ac90cdc06925f1d14972b1aa1538187e09e648d6d62582f0b39b40bd2d13346932337c0d3c57261a768d3e4337019c40d641497a04705884587a15b9dc94c5f831a425f9020c35685fc04016a94085de4a469497861f829f80c6886b9435d219b819be0d1e0693013b04f34249d0ca0d4a345c702e58172e05cc073783aac1d5c0ef603dc81f101f1607d807db03edc0938093a065595689ab7207896add817001536c6012ae72299cabac5597452b829681ebc87a66af19181011d407d152dca2b6c183c112156c3a8d8d157c0ba61d7e87fb07d542a6d169605a605a703ea90fa2850e04b7045e0ab4208cb52eba22697a842a6d141c05080793a25b822f0142a230207d1876722978ab2e85080793b18100fa2889e05ab82b6c16548dfe46ffa1b101b160d870387037d822be68aa16fc4601ab6d05090615014baa7942a6d17160ece452f1565d141c0a0f028403ce91e4ec60403e8a2d5c15b644bd57ad216980ab00ab7055db48f9dfa8f9a8200a371d1b9486c406c70361c0da408ca4465a22bd2285555d183c0c2a0890a18500f1286b246b3a3e690cdc06710349034ec0d5c0685034805318aada8b7e054dac34d169605a605a7018c01f5487d1428702e2c1d9c8adb2a9903c9d14fc0aab637983ce909d8045a04f32111869002caa153685e243160170061a68b4b02d302d381f5487d1428702b6c56f4d53206fb2362c1bfe0e160717016510b608bfb0c4954f203c4b54a00b800a9b63008c6907d9e3c311df413b70a1423eea2a7d8c7690fa28b4b02d302d3c0b500faa47cd2143815368adb2a9903c9daa6a0ece4533825b85f22af50423a2d87849333445092954ae1536889e1a4da2ca915760dfe48b1c5e8829f14080aa142aae124c8a9b45bf1180463483ecf1e188efa09db850a11f750c7690fa28b4b02d302d3c0b500faa47cd21438a9c48adb2688a1250a9f20f27429f140801556d4fb2a83815218d5b1ba2193e8ba70667817790c9ca3bf46bd219b81a3c0d5606ad02d6a82c41a71a16434ea1536889e1a4da2ca915760dfe48b1c06c84df017008c0231a41f678efa0a1423eea18ad8c7990fa28f9a45a581698a9c2d0cc05c58ece82f13532da08017bb024622b6c11b405b14385238591c2e86c406c5836381b0e070e06fb01c000b0a9a2a42ca2305a430c2a6d0bc4862c0767225b869360adb2a5983c9da6968c7b02d821c291c2c8e1743620362c1b1c0d870387037d80e000e2f17ae1a2a849322b6c69360f276688a1250128e04a22a54a191a604c2a6d1ebc853116c3a23a890941e9a193ec7600653549d84b31408d2904177a3c275266113c045a62b330d8599d24ba020021785a4be8562056382b280bd00e5f074d83a780f8c07c8020281020179607844284830a80a5c547907bf22d3c0b8429fc46a3a1a910cdc067106838357c298c792a0af805c02a3a8c6903e04327d163454614258812c812cc10054763219b816ae06b906bd01939193cd46403e121698f0cc2b6ca4e406461ead0adb2a2e01f090b5208b7a8b705a63d5b059828109498ca8820f564323019391af486be46bf219b80ce2067206ad034f80cec068e102522dd90ba8047c0802a10d014fe09c7451d8aab854da327d14745272076334f30196e540a29f135021173c0a7f02ac02adc15760abe0a812177948fe27bd1d8181b610db286da4357235791abe86b04358a1b101b160d8e03370337c0ce20672067381b401b540dc6037a01bb80d380d26035f035dc0d404efd464f22aad088c089e032e015212b023c7a5fc09b7361110927454db4db40f448a5f29f083c79187e0a7e29f121280173c24eb02ef34d2d0d5c8d5e435821ac518f6066e066f819c819ce0d5a06b7034981aee06a002dca18d11556847803142ef4513ee04be297289e6a9e69005854da19411436479b42a009ef40da086d146d321b101b1606c8038101c681b2e06f8065b22a58a6cc8cd70ac3066e611105d202ea02a6d0bc48cb70f56a1768a6da07a2452f94e4d0ab00ab7055f025a82a04a47f13de8ec0c0db086d9436d21b101b160d8e03680377c1b540dc6037a038180ddc4efd4223022789b9c146e478f338880af25341461f829f8a69685f242c32312c18f60bfa031a214710d7286ba446d019b819be2f48200b0401454da1941a650247f13de8ec0c32e286d04368a36990d880d8b036401b600e04071a06cb837fc1c5c06f8065b22a58a6cc0f1e69a6830fc14fc0827482d822bca6828798466b14a500ac2d35d42a0c341853d831f8193c8d7a5db5a19b808dc401608028a9b4328215000ac28cd629a08209d09949012080286504277030fc14fc534b463f01e89a69a0827482d94d050f308c4b066b14d0295ac2268a6954d265826327a09989012124e85e24316018900be48b2f671121741225422bd2cbc1005124e8634435ca35d90cdc0671068381a500d38100543408346c0a9084a0048b2c7052a14093f446d012f847ba848218cb8827854da2afc155e0ab6055d0143014360798478f230fc14fc5294295ab4bec0c688d764d53a19c418f60c7e03408346c0d7c07a258e0a1939097c0b6e048b223680a38b19e4378237990d880d8b03650361c0db00702070701b440e180b5b18658b668493a312c13ee52dd0327235e91af6ac1343370337c18f60c7e06ad040151a4c07a245bb2128009e289e6423c012f8088c4d42422c822bc127ea595436c223ba94ac2499190c0b6e0f9621b100da052ce466f81a101a4c093644f321280088c2e94a5870680068d035ec122cb1c1464f22368144e04be063d8c6783d1434980d821b050278a2799582087a2425f0111818f608c658cf2116411dc965615568d3b434f234f91a7e866e066f819c40ce40679034a040151a1e06c1068d81af81aee2c1058e0ac4910c9c8634463d831f8097c09de06430312c0f4484a44f96223680d88c67a124cd282031a213f013ec0aab469da1a791a7c866e066f819c4200a8d260340813c513cc89bf433106ba46bb235dd19be06710339034980d0206be069f8193915568b6e027d0245d137e13c608028a9b42f1225b80a620b8b1cd92e6c40b0ac7e2460b015e4156c491724e20827864382e9c4094a04d0c9d040042f0b482d097004b9025d039181cfe074103ba03be80efc040403b5214241854052e18e0a1a311a348d1b4347219b819be067103390341c19de0d0f0693034f81abe0d7606bf053180b80064e464f2d739190c0c7b05a581698169c05a803bc23bb9124c8927454da327d9a228646024a012801dbe98af065b8a80c0cb80cbb063f017791dae844a031a21db90ba40a1b02522312c0a800a5f123f89ef411b435f7188a11e6d4ac6051c4368224fd0d8893ce080089266898a102410fe04400220811081c7e0730039d01cf0100c04060495824bc1c96be0e4284830a80a5c057c28f301700786231e644b30259c0e42843405c5944100c6cb1f4061f81cd149b4393a169605a605a7039ad0e68d1c6425802598154c0bba0390b3b7008028a9b42f122b6c171649040f9387fb13e168e4e460b015e409e0c91704bf0209d0e54a7bd453302ad93eb41005153685e242e00fba89db850a1056d8a808a34e072144b702e2c92081f270ff627c2d1c9c8c1602bc9245c104ea7bd455b02ae80a1849c413eb01ca11caeb0e30e550a9b42f0a1789a2c6516b433701a501a6c069c06ab035680d640b5a02f4a18000c88064e46bda35f919be0672067d81b040d1c517903942143008b4247f02f93460815568548423e071310b7485daa2ef0a77053f029ec1c9c872a444f093800c44099609f10c4e026909fe8238229ec18fc0aab4330269f018b609c7523b227f809100a2634d70cfa06bd0c2214b788c9e45b7031f808e14372153685e142f122f1817cc5133031f030e81c9ca5bb5d6fa286c9fb08d7b43388508d19be0d2b035c035d8182e060a067d81a881ad60634456b818a10bf484c203952fdc908e00478023e012311cae89bf052f827ed0a880a4e46f3a1bd10d880d8b036801b65019413000c3c13ca08008926686da1198119c08cf023481d381d5e075a0403820381d0cbe084284830a80a5c057c02e00f0c4a14250dc039f343e512ce0434288214420626c075245c582d5c15b631f25cd6a1698176e0ea742dcb241015cc7c2e1ab48d5b43370337e857c17851aec8671068d81af809c889c7464f219390bf00c0e3b7b0a9b58f322d2c0b4c0b4e0753a1d4912dc0401454da2b6c171631f264820ba550b0a857902bc1245c104ea7bd455b02ae80a1849c413eb01d190e92b0e31d1f0966122d476127afa2e1c14bc08b72865b43051d0e850906150c7997d9e3eea1df401698a06f344677ea0786461501424a046bbe82850819c41aec502f619b057c27e18c7997d9e3eea1e188efa091664edc05a581698169c30b22850942b6855419b819be06b906bd03599df0430a80f0a0f17a03d4d114493212500940503703c283c5c1e1ed0991e1d0cff4340a34190cdc0671067381ac81aed409208028a9b464fb40fda098506c4337035e8193c864e5df0231ec190c06460643835990f048cdf065b829fc173c065c063f034e8155685de431a21e050a9085d205b70312c14be5020048b2d7dc1dfe88da1d3f2286c0a80083e13de8c4504b60209e08008d5606ad01ac816b418af053f9418810d4ba767dd7040044932178511ee0422048b22dd9094406441f9605e98200340800a7c04ec0555ac96410d488f702110814416ec86460a9105e1435ca35d90cdc0671035901af80c9c86440c57817a514fefcb2a072336e0800848c4a860236c74ec881b433701ae6817c1001a046867106bb140a4a05e50220bdda3c6866da33990cdc0ce706bd035a9df0433fd1a0c866e067381ac81afeef820ce0985e10b454320b891dce9a22853e8d5d04004200a2499124e8a9b460f04485185406300d18a1ac91acc86b446b523c3d0cdc0cdf03390339c19fe0d5b03560339816b40adb27ec03bfd9fbe86fa46fb237dd760686c406c583638157c0ab606c381b601b7406d227f3a11181134044e0413a24fd107c094f1d3f0206d126c848c420b014f84f3c1005124e88c6422c822bc127e882742e819ad84932161915cc2fe0049b229fc173cfc1a15368a1b044f08fc57606247f13de89e38209086d146c58365c1bfe040142f122b6c0b0c857902bc0209d9c5017ca141c0a0f028482a7c6360878043c281e281e2e4fb8463344bd84932249d1536c6041bc323c39169605a6056d822781e1e845a1d81891fc4f7a24e00463a1b410da286c406c581b600dbc06ec038d0365c1bfe150227b201e090a924f8503c0aede49ef4855a27bc13e24127e894f049b211b8122c84781e6e23118173e2cbe124c8927449b812827b841005153685e242a013d8c0b0c857902bc0209d0be488ee5d313b7927bbaedc4342c2499124e8a9b67b6224dc0940054202e8024d986fc847a798309264493a24fd9a84894f023c024d908dc245a8bcd1ba20bc4c79102f92265923bc17008c084b2f445b93d511d0e8e7e4284830a862b60b8b0ea34c3342be13d410a5c80c6124c8a9b677793ba49ddcb1e658590fb3c7dd43be8245993b700ab00ab7055d82af812dc04b604b505409169605a6075da3b1c0ed20ecb4765291240db086d9436d236d948fe27bd03620362c1b1c06c80368036a81b8c0dda037a01bb80dd005c4056d9344509284f0b03b0219180c9c8d7a46bf219b80ce40679068f01a500d64068e26af83af908b431500463b2f35107c51ba9dfa8446044f022fc28dc875e44ed020f80a7c4edd277f03af9136c281a9d4f3a12080285e24463a1168115e08275db7921bd0a2088ee2439017c90af031a30b0d0c2a40634ee918f322d2c0b4c4ee8773b0509406330b21f678fba877d048b31018b342817160ec703b493b6876541300b48c1a499162349a9bc0ce01273b21118113c089a0227137380ebc8401449322a6d15b64d11424a014f89d48883e042793b081d7c850c18942c5184ed4249d0bc4c77d03b021208127e86d8436ca1b690d880d8b06c701be81c0c0e1f275393a1117cc04c0030f017c913cece224349217480cdc18af0bbd04d2032212f3432741005124e8a9b42f1251b9104e895e06c3a36290d92a7bd43620362c0d94050c037d038180e220ebe6711017c917cc4e844269031380c88064e46bd32f350cdc0576035b060882f0a17a5187e0b9e03592eec80948866e064f233e80d240c7e04f3a25fc46fc249d9cd48459045781710090acd1146d521280db5c1348189c14782bad0927446321b410da286d246d321b101b160d8e03640361c0da806d80371037380dd80ddb06f381c081c1c070e038d0365c0dc206f606ff838581bee06f8271d01d819bc2895e02f0a17890b880adb0487338880c8c083e02f92193917cc0d7a65e6a19b8134e50b2080289264493a17899c04093f44a782578120e0482049b22d6c104e8adb2711017c99c4a075e574c218880b5c2cbe09dc053e04ed4e21a64505e2854da17890bd44e17455b014301d7cc84d020f321ca5b6d2134153685e24328210795d900bfe02ff013300b0c8b664a78a14400b400b9f0282832d9150e09ba02b0a19a852541282688c249d1536865042a201558155e0559025702aad628c1048436821b451b4c86c406c581b200da806d8038d036e80dd406f8049fa11389bc28a9618b2032d90ebc85d1029e398e82da048684932249d1536cd864223022781134044e03af337389ba08544055782aad4a40053e76cd4d9026e60760822c822bca37536450d8806fa03850389c080285c4056d934450a7c4dbb0a372209d1b148d8b06df1367c4afc249d0bc2862c041f015e40b0ccda5030c22f989b44093f436ca362c0d9c042a44cf92f340c9c86440a24217a54b3075ce6346bcb35f630dea82f122fdc9b3c85d22b3d095f46df236fd1b1606c807078381c16b60b46459302d9911b40b9e09494bb7124f0a9b63be83af90a18142853de81b410d880646261d064e82002249915368adb2688a125009404d4e03b0219180c9c8d7a46bf219b80ce40679068f01a501aac0d5a035901a3816b44d5b26af83af90a181428422d091fc0da086c4037608f7562a005d204e3b2f35084416e28efa054502680275d89242a6d0a880556055782aad628c10484fbe014f80da0875e43620958d8b54249d1536cd4442a202abc0a940aab449fa14f84ac61d7a9a8488af9a51092742f1223190da086d1436921b101b160d8e036c01b781bce070e038d08f751bfe0df7049faf371173e0b2a4597a2cfc0c42058658d185f28493a116808b20ebe449fa96550db086d9436d210500d880d8b06c701b401b8c06f40377041218f36486f43af2144111dd2e22124c893642ea017799a168a8f7fb723b9193f0401454da2ae80abc0aae02ad02e2c1d8e076907652ec0c628c247f13de841210da086d1436921b101b160d8e06cd81b500db006de037101bb01bb60de703810386c0e340d970378037fc0e380deb264f0209d115e05792666130e808548c9e463d93351089c05e2456d817400b0c8b2f5e59928b8493a1789127ebcdc51ef02b6c0be48c170b0d04014493a213c997e889e022701d7913b4093f51f1012081d7cc77d0ec109264493a17640b880adb02c3332bd0904093f425001740126ccca205a5217610cccff6e124e85e2429a21444090c895e1e5d82d290be4cca245fd02fdc0b5c28de0bc485864597a1824945c10051536840e044d02b7898dacc6e452f814881d7ecc7f020f2249d0bc485c40242a116412bc4c8702f9215e00b0c8609169505e245fd017f817fc23de02c322cad0b407cb2124c8927446d017100b5c04854597a253c12bc0936453d131c890941d7a0bc48650462301889561417104875316598d408ee0a690a9b452f81440124e85e245af816b811d60b2a449fa116479b8895f51ef02cfc0be4cc440b0d0927454da1789083ccc42452f81440988e058642bc017c90bfc0bfe12552c66847bc05d01e6e093f82f12bb2028468c1703050a4f83b0214d10994075e44ed11df41d7c845a627f04014413a20f8115e057925e6a267d55ec249d1536c32a1dfa81d911f2c878647bf83e7812dc05090615014b863ccbecf1f750efa0169605a607cbb2e84980c8aba0557015680a62048e0824294800f5886d04368a1b101b160dba2603824fd3e02894f02e9019180bbc864e4cd78d7a82271f398200a2499124ecbc613de841214a400827436821b450da48da6445781b101b160d8e036401b780e340dba06d701be097c6091e447f823ec0f58893f4250011380ba024cf12d3024d978281e42124e891b05af023a80b5c08e607a3a24fd129e3cdc485da29e81556854425e8892a9113c4bac0f210a9b4328233280cc2158608008d7a46bf219b80ce40cdb0347142e854da2ad814364b4403c821eb1124ecbac25da21180089c2f47048f236ad0d8806d8036f01c6a4e2c10059752091e57a3a23fc0ba0082752d7894e846d023a892b43d1e08028dab46d721b101b1c0d8703690ba50413c1005124e8a9b42070105011344b3f05c5015c408e84b6245578143014364b4403cd21e410f58cb63425012e20127e8459023f0b880463417890db086d9436d21b101b160d8e06cb01b801b8c06f403770387c083c84be177412db5099805f24300051213ad6868c4347219b80ce406b2785305e24a3f214400bd40be604dd02929190c064e461fbbb28ae589268493a17890ca0862c0465a1b410da286d243620362c1b1c06d807070365c1b740e160717036b816b64b37020f224790f58847e049fa933c0ba024ab45b3217f97b342a6d0a180a1b03cd31df43c842a6d157405310465a1eb10da28d8b06cb819180c9c8d7a46bf219b80ce40cdb03472ef2a5920c799141c050918d823a1c1e1cb786460f0185047e21e1a08028a9b42f122d2c0b4c0b4f02d412b680f0a078a078b83a1c0f0c8ebb478723c3d12dc4af8420702b7811344af9455d02ab85e02a47f0824242850af005f2436821b4517f40bf603620362c29e28d9702d082cfc083c891a0238a3dd97b8af308200b1f7595da8528052b829680f04878157a3a23fc08e46c1a08028a9b456d924103e4c1f0b58d803bfd0af23eea0413a9ef5156c0aba1c0a3271062fe078257c607818200a249d153685e24284830a80a5c3ecf1f750efa0616447b3245992ac5159605660567817b00bdc0f8643e0a3dfd1d8ea5ab42c2a616512dc06fc5d81a1b100d900aba028601b601b5e324403cca24fd0922c77d023f0f578200a2a6d945e0f9f47cb23e9c1d94896e253c210381536847402b81260595164a93455d0e6c40924858546d5a1b5915de057803620362c28468e0e070b02d6de5b42a6d1196ca7c044b83d694892053117b2af1d836821b450da486c406c5836381c1c0e1606d7037dc1c542f20448fa16150b7c2d6e8f3808cb479b21132533c10051536ca4c174bb295d0a620f5a65330209d1b0e86c40368023298f380459079b2964c8efa1e460bc485790457823290da086d24362036381bf60df7058b816155e468adf030494238200a17892106082744578422128ce86c40304837ec162ebc8e08028a9b455782ae80a180a1b1cd883cd90f22ae9563be83d69947c85798ef3040142f12161515be1423460b818289462082746c3a98550d8808ea81b308af047f946b854da1789940a8abe04b7012d812d4150243b221da41d96a449036c21b6548fe27bd03620362c345486d006ff03818941e1f0b42b702b780be4a5954304822bc168e8592118f040142f1215e00af214234413a51b817ec14d842d088c78200210051536c98e07cf01d911f2ec9bf24f422ae80a620a6613de81eb11e8e8827441f019180c9c8d7a46bf219b80ce40cdb03470206d4a1884c104159f388200a249d93bc104853de894800da4882746c7036b8fa041005124e8a9b455b014301436079a43c831df40f58c9c40413a22bc11fe47c64248a1b101b5c86d8036f01c681b1c06d204632113879ba24fe1b0ec7c143620bd1d0db91dfa124e8a9b444d011d00ae249ad04632232d08b20aba23c8012491b5686c4036c03838127e8b5b64890a9b42f1219410da086d1436921b101b160d8e036c038381b2e0dba070b01c641b5c041e42492247d14cc499305ad816c90b628bfe066306428493a23f8783c093f4f9e0790a480b25181f5c0adb0200a2a6d92ec840e023a1260592fc058564812f01854dab2a51574c702153685e2460b0508d17f40bf6179ea2ae9785416d015369f2703c9325bc0b0ac9022f89040164ac21b101b0e0e0e03870209d16b6042824ae8247d0dac8daf46c581b201c2c06fc0715af60846d023a81e94897e029e48128200a2a6d0bc486d006d581be847fa8c1617a222ae80a6208ca57b903d6d109c259563be8116079bc1005124c8927454da17890b680adb0f93924100b0a9fec42bc015e4922e082746c3a1b191b1ea7bd4362036380d900aba0368036ac0e141859436d01c2409248bd705fb82d6c11b408ea0473016c1127e8b9a04a781164126c88c64223012910a7c0a7a1e350a9b42f12226808e8490a0a11a2fe85d90af3d46cba2ae81b1606d1209105e2431602f5c3bea861857648e16854daec0d1574e6c60ed20ecb4200a249d15368adb240891dcc90928aaf055b0143014360ebe43af31df40ec0c88c24562236891a486c406c381b600dbc0e0e038d0209d16b60579045787c2d1bec8df746c5836381b4e0e16036902319089c08ef449fa120879b88b9f032005b08200a2499124e85e2436801be80e14399542c2a15e00af218594413a2fdc0d8c8d8f46c701b200db4070905ad816c1173405d002ef224fd0ba80459049b223190a7cc90a1a1c8d0f43370337c0d6406ba06bdbbe08200b227d0d8806fa03850e6550b0a857802bc86165104ebcb6555f0d8f8200a361c0db0070207070209d16b605790f85a37d91bee8d8b06c7038580da405b15865a2e680ba4177a080285e242070226890d686c403710376c1bce0e0e03871218016b6486f4288223b890e405f242bc07c2d1bec8d8b06cb83858083c85180b6504cc03208c68020f417890a488a4b460d09ba82f121b400df40dfe04632e6550b0a85a102bc0536117ec508e124c86d4070701c38090a8b5b04a781164126c88c6429f01b450da48d8b06c7038581bee0e2a17b02236811dc0ebf44bf48128200a2499124e8a9b42f12ec0c48fe27bd08242b2a50b0a86d04368a15e00af206c406c5817c9104e86d4036c01bb00e340e3a06cb81ba817f40bf6044d01079495494f1446d0252c11dc0b9f02d081680167e093f475fac46847ba894f0487224d914f4481244bf01d793c0c84f8428321570148eb8ea18fcc93608028927454da17890ca08aba02af02ab80ab43b03123f89ef42090aca942c2a1b410da286d242bc015e40d880d8b06c7017c9104e871a071d0365c0e380deb05fd02fd817ee23de044d01079495494f1465b2252c11dc05a102d002cfc0cd88534429123dd8ee521164115e146e16639dd48200a2a6d0bc4c7c10413a15e4115e47c643620366c0e1c47cb455d0c2fd76063cb302c2a17f02f9412451b5e86c8037e11ef0587c2a6d0da00dab082422ae8248c2a6d1b0ea7bd436202ae8a18410050bc4858542fe02b780be48827460b822bca35c1005124e8a9b4209011a811ac046c075b839f90ea28ea644b70247d1b5686d646d7a1b101b1606c80387038580df80e2b5ec32f6815370a9b450db137858d02d380a120c2a12d92b9b8599417b664791f420bc50927454da2abc156c0aba1dfe076951b5686d646d721b101b160d8e036c036e80da42f7d049fa1138f9d4c38d8bb4508d104e8bfa5e7b082746c3a1b101b5604925c0d04918200a249d15369f0c437d237d91beebb0343620362c1b1c0abe055782ad81b0e06d806dd01b4985f41702300c1005124e89be22fca104808cc046a046b0235c08d80e3f03a081d301d3c075603ac03ad81d6e081e23a58efd43a8c15f08d2207454284017008c02472942940297814ae0a5a073f21d290e908a9b630202e2c1d4c9a57456d836ad0dac86c406c58379c0e1c0e1608af816c963d01fe9432082abc49cc292e7d9e3eea1df411a708e200e7e630202e2c1d4c9a57456d836ad0dac8daf43620362c0d90070e070b01bf022be240242c422e6816961782153688b70287118101d4cc6c503a431b9c8e0c39a663b5040042d311bb522428612031801ac91ace866e033881a240d240690053f02aad8de604ec04f32c76c278c2499193e8a8e1da3224d91974fc1a8dd0074a453f02aad0a891ac20c8cfb0a15368c1e08afab1210e1c8e1e470fa16980d880d8b06c701d510da00ddf06ed01bd01b9e09da053f02aad0a8846cc07472be2d61f68ab704e5851982a2015140e94852444e5828d918f6ed1a0a24053c1dbc82aad0a8846a8162431ac922be8c2e038721b100dc00dc704cf0273d8d5a074a426b46afa35681d298d580e8e461fbbcfa34989268d3ba13581b8e99ae0a4909264890ae6990c6006b2433701b0018fc066042ed02e7850eec28a124c8a9b4533814c80a600e7e43a421d2976f2313b13ba8936849322a6d09dc0a1a2334a14a015760a670299014c01cfc874843a522598170e3b79230203a9915b60b570a1521b410da486c406c701c381bee115f02c322b98389886460237031f875be8c9b4338835e90d0a066e89e5466302e0118048c080ea6456dc65c854da297814b40e7e43a422e2c0a807f5a8c7a8c1e0890a18488bfc06b246b3a1ad10e90866e0338819c80d120699035701a140d304648073f22e2cff4c227816ae30d3453d8169818cc0754573683a3918fc3b3f68df0a9b6302a2d2c0b4c0754444f1187922be870e470fa1b101b1c06d003748377c1b9e142a4463a2adc12dc045a0cb027fdc1cfc8e8e425f01d21141e3eea1df4029ee305c24998bfc2e6d15f5a1d211d1c8b8b0507839f97dd43be8053d82aad0a8a0a8e063f024d94b76846e76d709264555a2a3818fc09364237324d9bc325b985a70e7f46f0c808a0aa80aaa1df414c6854da262c0a8005194d3c09d6a0ee22838141e0508028502aa8153e0552055391319169605a605a702d3c18cc0632226ec5d2a0360e64cff64ede62efc1789098c04500274213e1135e7cce08008646023e0e9913898864e446f035e90cdc0cdb069b0206d084214861536c5cb03c821e501e56079160ba0792854da17898b180eeb073303e6c1f3c075007bf01e691f2c8f974cab81f38113c3b9c147009ef449c008c7436821b450da486c406c5836381b3606d806e701c081b2e0dba0715054088b300764619c916748b3c8aae02ad113915c6289ce03151ee4a2cd1a48820a013180ae2f99e0802bcd4104f04014493a2a6d14ce28195dff8933c104e91281e60024fd7976a802153685e24328313ac8ace0f3e079b23cdd89723be158cb0227876063b9c147009ef42854b14602af02ab80ab40a670d1521b410da289db03620362c0e340e3a0375027a913dca81a44c7031185d3c17ca153685e24328313c48a588c6e063b031dc0c780c7a03bf01f200b800fa747d72912c113c3b0313de81168118e86d04368a1b490d880d8b06c701b601bce06f0070b036b88a88076945339d89854db14ec473c07a85dbc914d40f6284d602a48a4a854da14c80a6007a843d8aede40c8c1c4c4327223681af68c7e05b32337c17346a721536c4b7225c8ef85632c2f080557014c80a602bfe45bf1142508b41428436821b450da486c406c5836381b0e070e06cb8372889c8a81a12f923e981d948f5a43d221f001ddc08da1dbc9c4c849321f581d968f5b47a5239ac1d4e07d403e103e7d1ede07781dbc871310c8c0adb0237019390b0c8d7a4573019b81a0e0d5a5cc144ed47d3a3eb97606ee8a89723196897d05e24328218640c340c3603e9254007d5c10050bc488275718a26b80c541b6309d1040142f12194115960ace078fa1e651f0c87c147bfa1168113c3ed84463a1b410da286c406c581b601bfe15020595a1991c195085089788562039801d380ee80f6607c544bd82e22bfe82e0437fa1bca15f00b81124215368abb64f50a9b4533825b887f2b26222552457d4c2285840388a272c0d94103c65ff203b0dada371d0dc886c406c58361c1b3606ec06cb8b9dd160e0b06224da131888f41005104e89ae0457010a9245084624d220468d11f6050234850400454da178588948ac6056381590159405e8072f83a6c0f640f8703e301f20080a040802f202f2c1e3c8798600b111e087f83b1a1536890f222f22aec0a64053003d123d5988be07c0523c82d5c28548adb12102ee700da085c4036201c380c8c047c13dd87621174c1f0a842ed3fa64f43256197e81f010f84994a5582835791abe8cdf0338833bc1a9e0ceb0340821a85478848c43170a008eead110d0ef411044357219b80d6411216f0d0400454db10dc882e8817075781d680e8887465bc32e78887f81cfa080089264205021fc0884073a040301018193eb786460f018480c6211214359219b80ce80cff0350835380d5c0d7a0435015b00bc08bbf458f8afad17160cba0390add0464dd0f900ca0c40c432c01df81ef407695bc32b87c183c402457fd0a9b61fa910051df40ecf5bc32299c183c402405c58e6b03e942a6d86fe8ed7476d21d7114ce096e05c58484422f01b5b48c81a73849322a6d193e8a6e053781dc41eec0496024c03cb91e3687614533825b869682611097284ea84932327d121e43c0453701dc41eec0f7a079722a6d6f0c8c1e0309044850d648d6646b5219b819be0ce7067f81a240d3206ae068b834dc19cc43c34299014c00f40b45c43242633993e0a4f430fa3dbe0800892661c690dfd1df4077e02020203c1dae8eda593d0c9581ddcc217197e81de13294ab050357235791abe866e066f819c40cf20d07069b0352c0d520d5606ad035b819de0cfb0687834980d3406a206a781b0419d6068103520aac510d40baa14fc21231187c093642cd2802854da14c086fe840042020203c1dbea44821c0a19b80ce8086a471d0d07069b1bf29ccdb7868493a2278285486d04ed986d184932249d1536be0e1f080f84c866a8abb02ad0299c0a644337218e10ce486800764477583e780f208f475dbc8d6310c240c5f0890a646953f086b246b3a1ad11734066e0338819c80d120699035701a140d301d780ca50ac0c1f2c8f975dfa0227822a2a5630368a362c1b74367a1cd5223680944094e76cd047847bb040042f0aefd50c2804b804bb0f7b03b741708170e1d921efc85c2864305c0219090cbd1eec0f7a213fc31da19390ca88650877e1dfa8f9e877d0efd47cdd09f618ed0c8d77ea8efa03bf431787cd83e7a18bc1ec81efca6bf213aa9fca18d21dc477ea3daa862e075c1dfa8764820021785193ec29042020203c179405e60775a3b5d1db48614217390c1c0bc0ab3b433506ae46af2357d0d60866e066f819c40ce406790683834d81a9606a906ab035681adc0cef067d8343c1a4c069a03510353c0d820ceb034081a900d7c0d77056d0aac55c0c193a124c8a9b464fa2c68842e064e464f2321818f642af0ca521ab91abc8d5f4358219b819be06710339019e41a0e0d3606a581aa41aac0d5a06b7033bc19f60d0f069301a680d440d4f0360833ac0d0206a406bb8aac5199c0b9b061f0659118fc062842cd01db91754059044c5815006628093642230128192945409341c994a4357235791abe86b043370337c0ce20672033c8341c0d520d5606ad035b819f60d0f03510353c0d820ceb034081a901aee2a3942e9032dc32c88c4b6bef3bf503c82de19183c11214c8d26838342606b246b3a19b80ce206ae0342865285606197c76b9090f0f09810010bc2c26c456302b1c1efca6bf057da351d0d488d4a4337019c40ce40d6e06bf0d52432741001153685e142f1225b8848642485dfaa18500970097602020203c1ddc8ed7476d222785032c252125781db913162e1a492f22fd8135ed7f6193eb5b646af2357d19be06710351033ac0d482f946fe10eeb03cd21e416f0c8c1e50330b1a210b908f1183c061403cd2a0643c84327918f604005bc321010101e0eeb476ba3b69329486ae46af2357d0cdc0cdf03388352c19de0cfb0687833ac10ce0b9b210d2128018fc0a9b43b72237c13160540198a01291088cc94a0890381f54161964835f219c41abe652a153685e1464fa2f38179e0c6e0637818e00c7406540655039dc0eb207c903ee02f1c0f3c8f2a42e00326d1af48d7b435f235fd0cdc0cdf03388339c19b60d07069b01a280d340d5f0683098cc0bc08bbf47a7a14c8131641e303e729f5c0ed0896e092f2267c09ac73b2124cb27a192b040f028500fa64dc107d69f5ca15f049740400454dac74882ec41c120e190729102c073c20dfa2d2c0b4c0b4e0735b002839a4100115369e1320b7a10300eb4417e77e50e46073fc16f839801d3a0b7c1001124c8a9b60c1a10240e7808060203024ac83328a6702e002a6d834a84b002aa0fb3c0a1c0b8b20ce039ad174c0bbb60d302e6c39a42d5e072c2a6d0a1c096e05c5906701cd69b76435724ba565d4ba5d16ac39416309072144b302e1c14bc39ee5f678f0c4183e06120890a2efd4ee406b24435019b873aa8cfa067f835e8122e847045b726cc854da784c82de875a1d09a14a014ce0532039f23a3d12cc0b871dbcb461839d03abe0b7cee7048ea28e013de8ec0e0024784c820a84b00258812c812cc096702a802a980aa814c64683a1a110d0a866e066f819c419dc0692035c819e81a540d6720a822d2c0b4c0b4e05dd100c46164412677d1411d2098b052c61644126334f0400454da17850ac40ac6056381590159405e803e301f20080a040802f202f2c1d8c87c045338143816ae2475192b0be591e3c8b7e183694bc854db04a10ac407c603e401f091d8c87c045ab3fbe98590f2b51536877403bf01d7146580ed747772299c0a1cc95a08008a9b42f0b03fc82104106425c812e80ee80efa03bf0203c0eb8a32c03bc23b5d11540a670287027ec65fa3b6a0f848b56806311213b534015207b303f581fcc0ff05ab0778861f1d6a85ab8eeea07c903ea0194e6952dcc2d583e1503c916ae31fe0f814098606a103c50ac405c081b105e142e0103610f8c07c802f202f2c804231fe03e0303943ff23b1a15368a67054da2e2c15b639b102c42457d4950b9410387225acb17c36ac2494669c4b72ab030c8c1121820022a6d0bc2881a025c012e80ee80efa03bf102d80eb88a6702e00c7f81ddcc0c0460f0932c7c9085513d5b0a9b4dbb2357919be0d26150183b5d14343993056dbb6985c38ac1430fa86ae46af2357d0cdc0cdf0338819e41a0e0d3606a581aa41aac0d5a06b7033bc19f60d0f069301a680d440d4f0360833ac0d0206a4035f02e99558c10010bc2c03a440d012e0097204ba04bb01dd01df4077e020202f280ef085c02024230788098404e03ae301701ddc8adb203e0ade90df486c4036c4051854da89f054060ed7450d101b10a64053003b723b7d14f60c7e0323011f0145491a90a41399302c3215e00af212660ca0227590c4406e45d43a362c08a00d9706ff82cbd0b5c107a17360c3e02f021ab91abc866e066f8352c0d440d4f058b191e854da14382a04ba5e15368a6780930528052f01d711717011e4045011a7362adea1ddcc04302e01ead854da14a014bc0a5a03ae21db9772688ea2012a4a882f0b00c90bc80bcb2018a2e1c14bc40213d5b39a5728f0a9b42b101f180f9007c247632299c171639b115bd292a17282096b63090c1f03090e7f5080085e142b102b18158e0564056501f180f900405020403079836c2a6d169605a605a7016a08000856203e301f200f8087c2523a81438760628e013de8ee70772a9a2a45338a5ed40d4c2c87f763fc40a65016d01536bff01ff3a299c1d968eca43b48a38077382475140d2f768200a1789159605660763a1f051f0c8b8b1d818585854da17890ca0bbd7463b018f00ed28fa747d72b87c12dc27bd5e77092642f0a327d0ba805de465d032fc0cbc0c9e4555a35e90d7c8a8e0254819b80ce20d5606ad035b81aec0b5a031a24a302dd42a6d0ee8077e03ae23bb90ef0a475053381439dcac2a6d121e0b87052f0fea50ee8077e077721de148ea050e1dcaaec0c773828e013de868a90b88a06a124c8c9f5f678fba877d03f69424a0a8087f02854e04ab812a4151c054602ef232e80cbc3adf4338819e01a4e06b806bb0c2800bc291211df0218d11af6bf7243142337c76f23b6b446f02f180d14069a048ba1125847c2499193e8aab465f832ec14f605de5d6fa12a80ce20d761fb90ef810d64866e6101040046bda35fd19be0ce7067d83418122ca7c0122f0926464fa24d90ca205e1465b82e7814fe05de5f830fcb00ba43f4f4936219b81aac0d5a035902d680bd28646023e0e9c416ec891642bb3a7682002178509400a7f0555afc187e4e866e066d819e41a3c0694034b034d80d3806b2050f815217e5805e95d3881910189c25bc46bdaeec919be0c3f06878275c7e5c081b5d3b3eec8a862bdd4d37c18f818743adf4330219c436142a6d193e8cff035c835e8193c864e463d831f80cb80c861deeafb140c688d6646258337c1a7405485de782db8299409165f73a23680f940f86478fa3d196bee054004c58c45028e410010c600c1f0890a1ac91acc86b446b5219b819be06720673833fc1a1c06c006a30356c0d580ce6033022d680c90248a447b8206d74fc048c441504a4869da34f97d9834fe0bc486505deba31e81f4e8fae43d421ec51e56a39e58968ee704f7a0ddf4eb7bbab8200a178915960ace03e0a3c7d113c2f5a4bd90b2a83572357d0d60866e0338819c80d6406be06bbbbe083640d9e854da14c80a603cfe4b788d7a46bfa19b819ce0696069b03418143ceea64974fabe0aa814c64683a1a150cdc0671035c835e81acefa6e7c1c3e101f098784c0b803e45064fafa650aa814c64683a1a150cdc0671035c835e81ace0c9e5f4da2d3cf0cc3bac1efcef82153686505f2b03bac1f360f9e07bf83df863480f9652dca2d2c0b4c05a807cba143851c0249013de8f9990a500abb05570299c0a640530082421d911e8e87ac436821b4514f606c406c5832dc767e06ec038d0365c32ae079a465b231585c628506420a015c4113409ca1ead841e9f2e0f9897c06890f79633e2653df834f91e8e8671063f1ea5852f0295c14b43cb103d62e9807a3c2d3c49963e520f22bbf5820021785103404b8025d01dd07c923e0c10113ded82a8880887bda8c3f235f0c1e135f88ef4224286b246b3a19b80ce20d3b035701b000d0a14c61dfa83e6c1f3c0f7f1869a2a6d169605a605a7018c01f2e8f9642870a380492027bd1f13214a1f0f46e8c406823eb13df81e690f2087ac57c60f47849322a6d0a64053007a3a1eb118fc0a7b033022aad173ce94e0ef40f871dfa87cc82002205df04410010814f82a3d400c3f36cf08161dfa8e6682002103077ea1d4253f8a4c90d493df6472f83a6c0f640f8707bf23b190b840b4f14fe229781a8ea3f40d493deb4723039fc0ee2077a03ae23bad170e0b4f3ff32e6c1daf0c7e495f3bf5054da19410f980e6607b503e6c1f3c0f7f03a801d915cf08b87052f02d2c0b4c0b4e02d403e5d1f2c850e13de892407b828abb0557014c80a6004e608a8a3d1d0f5886d04362032dc14f606ec038d032d9767e079a4cab9feb8200a2a6d7a7e840e020a015c411343d5b1ec82f6b90ab0096a0a8121b610db286c406c5836581b54f526124e85e24316045450da086d1436921b101b160d8e036a01b600e040d9706dd038580e320e2a176401079185e898f060b0182478ba8927449b8f09978b485bc090b0a9b42f1219410c583d6808a8a1b410da286d243620362c1b1c0dce03760376c1bce071a06cb838a85d90041e4617a272c098c098f0305018240f2089da07a3a14400a4c053c03d6232dc767e0cb643cd2655c0a981416153685580a8121b610db286c406c5836580da00e27037a0231d7aa6655e080088da04770f50d76fe8f4742100ede4246418b05d90041e4617a1318131e31a303c823d1d79f81eb208f004845ea1810791396098f4c1708da04770245976f23d1e08028a9b42f1218b0104e88af1e7da1560156e1502436c21b650db486c406c5836380da006e006ef81c281c340e270367037680de80e06037701c20118e889e03c82f41c185ebc36460b81828182c06091e59a273d0a0c0b4a45a3a1e690b240b261e86228bc149407ac453f3b3f9e84a2de816f616c60bb205c6290f05e245fd02fdc139e84d804d7014440f58879a428d03d1d0a78ecfe0802892742f1218b022a2a520036821b450da486c406c5836381b3606de06e701c080e340dba037081ba81bfe0e2a1e6a0f364127ebcbb0617a2fe8139e884f065b81941196cb11a3af505e242e8011384b4c1470786d0927454da17890c58089e1e60030bd182e3cb35e5d8273d08f0093f44c5817400a840f4744a72ede411b4245a0bc48bfa0d01a273d2514276e124e85e2460b0182478b6f2ce0bc48bf702fe05b282f12305de0041d91794a85540a632341d0d0a866e033881ae41af40d6702e03be08200a249d153686505e13a2df8171431a407cb296e5169605a607cba64440a1c096e124809ef422a286d04368a1b490d880d8b06c701b600dbc0dce0381038380e340d9706dd01b841c2c071906d7038a816b63c6d0413af1bd113c24cf049fa23ec5c3c091e42d7092a9188c0cb6588d02eb8ec3c1e4113b4f14e0802892742f1218b0081c047402b882268123c841e57640263c185e8c1603048f168127e895b04af0b4a8493a1941126e05d005b3292ad0cc4190a0802892742f12209d788a091e4427823ec139e893f45fd01740089c148a133d05e24475023981e8e8a5a1e1401e69786c8bfa04e7a13600f58854503230e4e8db9417890c580c2f44cf0305c4e7c19d119d686764337019c40ce406b206bb035f9df0426b98914f04dcdd41941113e05d00a450bb20129c8b67466386428493a120411fc07ac449fa1280113e05d0085da522862763d1e08028927454da2d2c0b4c0b4e07cba3e593222050e04b70420c22a286d0436921b101b1c06d806d71d8d860b042a8263011400ae249b61b0e86c64362036381b5606da0dbc1da585a7b94087cb216a87cbc15f074268b4b02d302d3874643bd742aa0531917740d074342a19b80ce206b906bd0359ddf04c659db14a2f522420c9e42f0a327d0c7c065c02f4a301c31a4ed8d22bea613070fa36380db4ee82155689f709e3092642f0a327d768c863e065d0e9c47764064e4322017a50d648d674337019c40d240d3b035701ae40d0a0aab42ef218d1151c0b6e04fb824d9122c84a113cd05e146bd21af90cdc06710359035d9880c1005728c2a6e0800847c1d32271313b4c05204210ba76856d81710f8642a6d0a1c1502632d0b8b1d970dc746e521b101b1c0d87036c01b49cd441005765e178a1716e6ca0bc4857802bc817c976da14760e1d3b824337035e8517a8d66435a2337c0ce40d37034c3b80834b034d8143c28fa0800881b466da19b80ce80cff389f0cff4683219b819ce06b206bf8448418fc96ee0ce20c7e75bf092744ad04858200aeda02f1435e9481a35ee1716162215bc056e24c527ff127f150c023d3a7e865bbb5b8200a178910f63b5c5d2b8ecbc3c8cecd43c942a6d74a48b87052f021ec76660f9f42870ecd40f248a7e1d9f03cdd767e0f5b52f085408768c8c7e07a52e9752ebceb7d75ac867105cf0176861068a8e75b93af63e5120404a8121b610db486c406c70371c0d8c0e1f37471a130d071982854daebb00a1c3a57765128e013de89240761a84ea456f015b89b9cec5c1eb487915d8b2ebd814fc0aab42a283cd94076045a0a14254090db0b3b1436201320d25c2b6dd86c1e911eb48791463f0ebd862763ad645cf01769d6e410050bc4a8e013de8924013acbb0302c3215e00af2645615368df75224a3638096c06d25ee506fa46fd21b100d940d87038701b993dfc17851a768d3e4337019c40d6406be1d6faa2f50c7c499e753e3ad05d71a371d1b9486c406c701b600da4eb4a1536850e147009ef51f5c359c0d7c11214b7709264c57a24d90cdc06854c7cb08896098b0414b7692e90d810a9b428720328200a2a6d0a1c3a5711fe0978452f615021d5f8ea390d8806d003700371c119689d6441b899e8200a249d0bc48adf02c3215e4754e09d6426482ff8104e8d8746c7a1b100d900d9f036801c280e1208cb45ad81149129404a616cd0dca5d43a36380da408cb44652225c08b266221536862c02870e95c50ec25d746e3a1b910d880d8b1d4721c481c5c0adf02640190418942ffe0bc486504387038980e3405f25d340cb68200a371d0dcc86c403650361c1bf4082742bc85868200224991ace8d6a43388339c0d0a0ce674e5040044932336c1a0e30f0103705e1467fa34190cdc0ce70359035fc0bd28644517b0578031481364191e183a472e847c0890a85f848bc97844bae950206e3a37290d880d8e06c381b497c94684c341c1952593d3a3482a30936843d82a6d57fc8b7e1d1aa2e2c1d96850e123f880d04f7a24900dd181d794f7e23eb075f229f81d7eba3703b0231f80a8a06460555a326d291034fa14b40a571e7f0b8b1d9508cb422c9987820022499153688ce0467811a00ea48ea7523c8143810f627bd1248080d051c009d6427528fac374627bf03a2212f8133e074943a323a3d0a7805450294814512352147a72b0398c1cfca170073fac3020bc28b9b061f065b40bc0a3d30dc001ab91abc866e066f8352c0d640d4f058b017a517d4163a224286b2433701ab8ca541001124cb9d044670233c0ea4b9d71cf00e7940b8039ed452f31da839f2c76914b40a571ce783a3d0e9294ca4ff305c01cd781cf914bc061273b105e145bf02e2c0e7c8a5e0e3cac76917ce0c1f432d08560d7522978170e048c58ed24ba467fce69dca3c1005153685e2455f06de10db086d9436d297845d1286c406c5836381b8e0dc603630387c374604ea42148306c26f4bc998fdc1be91bf486c403650361c0e1c06e637471fec437d27ca565e42a6d0a1ce6ae0b68c84e1536896e5f2d0516566c8a2e8a812f92843db99d85c3b99a8890a1ac91ace866e033881ab80d0a05c061a72bfe45bf0c378890c297822428d67433881a1555d43b293fd83b2e0df48dfa436201b281b0eb9d2129c84761d7f09264258012c40964096605530155010f6396b5cc09909861f1cb1820022499153688ce023401cf90a1c39781cb007528890a1ac90cdc069905c58adc824220ea74e75227590c4004be1ac80744854dae57d0e7c850e1cb001d490b800b8b15b903a9d187c72ca1716be5a124c89364683a19b80d720d7a16578636860f0457d4c26070e470fa1b101b1c0dab036d0e4f472928966039f0c6c448f23b2a728eb2030e7d05c04b73098b02a00273d09ac04d85a9d08e6495105c2030a3934930b07618dbc02e2c34c492a21a768d3e4337019c40d6406be517b040044932dfad0a500aa702aa02a7871f2887f022102018080c0a5e02970e490703ee42a72388d5f4358293050ce206720675833ddc85c327d0bc08bbf45d3830e8197406364db821af116d40b6e05b58339c70ea3803057fa19f063a2219e71fe85e1435ca1ae91aec866e066f819c40d6406a2035237f1831b2327d0cbc05e046afa487dbff41001124cb85f42330233c08d20499024d01c800e800e9703a703aac1d5e075a0403820381254092e1c720297839f4243c0a5c0e86421e0e21d0bc285b4186001d4971a225b8435ca1ae91aec866e066f819c40d64381c700f05e145e302f9870948a9b464fa1ae50d748d7646bba1af10cdc0cdf0338819c819ce0679068b0347819de06a4035f01ac00cf805e045dfa6db0173405d2065b832e80c98864617ee02968190c0b6b03a4a26ac0e8889d7166d23a3d15f68a1a04c582298115688ea02b40466d189620be1c440e23908a224cf506f236e91b7686c406c5836381b0e06d6037201b312e8c249d127ea4eb023f08f75233a247a41b097866180387504338e18d70d886ba46bb2930419be067105dfa1a880d4806be057fa16015f280b6b0c9906744675a19b80ce20d5a0359035b81abe0d7661a138271c31a2efd0d728d764337019c4700e86a44b6906364ed48327d0ca2e066124c8c9f5c280e12d0b9005c9088229da90d5c86b04337019c81ab40d7712dd0c6b9c25235dd0ce406b008820784d2dcc30e831b41005153685e244bb812f012f40e4a03a101df00ed88edb421e34098200a178912ee04bc04bd01df00ed88eef476da1de508b4c3aa0ca08f8b07c701f280f82879947c32e0455f168c560f8106d082f0a1ab91abe866e033881ac80d4810520bd30b9b061f064742f041a880d48defe11ccbd1e193e865e1c01830e86ffc17821536850e028607808200a2a6d0bc48566056701f051e3e879947c32285991fc17851ab406b208ae0b7686a3a1a910cdc067106bb37f48357235790d60866e066f819c80d6406a206bb8da3c635c35680d640d6e59a937ef0bd308670b0105e145e302b6815d42bee080089265bc30ded510fe044204030df480c9c8d7a46bda1af91afc866e066f819c40ce406b20351035d81a9406364635a30f81874da3e6f7a86b9435d235d90cdc0cdf033881ac80d440d4f035201af8193c85e1464fa19701974063e02c8017a515b4c94e0bc28c9f431b231ad180e065c061d0514464f4deb00c9c8c9e464fa78650d72866e03590814c2f0c2499193e8d7a46bda1af91afc866e066f819c40ce40d070359035b80d440d5f06bb035280c6c8c6b58ed2de55171e05c817770c9f465381001124c85e1461f053194b5818b60467811a4100e368f45e30814431442838141e050802848142815540a9f02a902a9c69f636d51baf8dd6d08cc0e3f03a601d580ea28e875a7eadb380cdc064e466d8341c0d7c8d7f43388339c1abe0d0602f022efd4fae1a161a9002e6c1cfc843c5c59087e039001cb80e70db466e3cb74b473703aa81dee0f8a079321e21220887cc5b6621ab90878066e03b32336dba54784dba0435791abe8cdf033881a880d0206a4035f0d49c64f42db848bcdcf41ccc07506d9d0c9f5b930db391c8e073007272392d6d8888561aed032791af486be46bf219b80ce2067206b70357c1aec0d4a02f02d67c5dfc1d000e9c0e8643a22db31087835da11c8b4618200a2a6d0bc4864e46bd21af91afc8d7f4337019c40ce40ce7066d8341c1adc0d5f06bb035281a0c110402f022efd6de836f144bb812f012f40e4703a003b980ef8077643b623b6d342c0b9b13eb81de51dde8eba422d025b987541cc00e9c0f6643351e131a66adb981ccc0f9a03a801e690f20b57d442b0a340c88cdb851c9cb6c451d1a2159242c1785193e865e0633adb5910ac043c0ee782bfd342c060468e736cc695d0a6a072d83a5c0f7434fd43370d5456bb43582193d1e131b620d7351a0c8ce706bf819396bb4327a080089264220011081cde073a039e02018080c0e6643942d9780c9c8d7a46bda1af91afc866e066f819c40ce40d16069b01ac81adc069a03510357c1aec0d4a02f022efd173405d21b3c8d9e86d1c05e1464fa32dc1736065e039a2319d113c0c4b1b47a2f1817cc34735b12a2cdc0bf22bee6cd61786153685e2464fa2adc2a0486d84cffa1b100dd20cb705cd819780e688c67444f0312c6bee860a1afea263923bc32e864fc2a6d193e8532029806c390e548e57465d01785193e8b9b032f0319d6cd005e9456d0181057dc1785178c347344d502cdc0a428aff457da12200bf228ba153685e1464fa32186bb40c9e46bd21af91afc866e0338819c80d5206b206b70357c1aec0d4a02f022efd173405d21a3fac904196e0b9b032f017a50e688c6745f30227818960b37057da15a00bf235f71b12a1578155c055a029907cb10e5486c41926a36580da006dc046d01189129c08ae022c09655098c107a1536b5f803952c93511b435fd44d78d829098c3614436201b400db804624457011602452965608028a9b43282361c0dd8071a0413a32d9115c054c0a0d09cf46e3a1b911b9486c406c5836381b0e06d806cb81b480e0c25075ee905e24316068790be4941f185f098b6be50a9b4328215800ab0208d2a0505e25af6226bc251485f2492192d78200a273d1b8e86e446e521b101b160d8e06c381b600dd80d97036901c185ee892285283a22b91efc1785193eb5ce435721ac10cdc06720359035dc0cb8063e130d8c679adb0c9f8200224991536b58e44670233c08d00eab0403820380ea087465a30a245814ce096e1ace2d6b8193c8c9f5adaa19b80d5c0cba0bc10d36063f03a3d1316125e44cf81358db4c327d1af486be46bf219b80ce2067206b70357c1aec067606a501781177e88671a3fa2bfd166ea7f60c9c8d7a46bda19b819be0d36034d028fc0e9284d6092f212f8131605141d1f358c43ed355682f0ad5600f980f9a03cd2d5f569fa866e03590d52d1af486be4337019c41adcd5260bc28c9f4327235e91af686be43370337c0ce20696069b035b80d14069a06af835d80bc08bbf4d0b02e6c1f2e8f9652480d5851974347345e30d1b9a37c2a6d143c0f4742990262c139e899f026b028f83d64d4806a8a34fd433701ac81adc354f032729b0435f417856a928671035f0327966f6814a1abe0d7602f026859a3fc2a6d171c0faf03ce244110d5c8d5e46afa19b819be0671066d81a880d4806be0327232796a4e076644b7019180f5c84d6092f2262c131c12a647a5a180018fe9daa0800a484172fa123149060580420d2f94820022a6d14ce053202980d3f50cdc0cdb0683834d81adc350b524201231122eb50d43d723d2d11ecd3f25064284f53f107660c87a3afd69fc86be43388357c1aec05e045dfa685868fe346e68e70c7e193d34f6193f08de10370c9f42be0d3cd0d64866e0357035e85672178263a4343f46bd235ed0d7c8d7e46bfa19b819be067103390339c19b60d16069b035b80d14069a06af835d80cec0d0602f022efd69ac34cf472381d001dcc866a10ac23c2443d0773c10f60f060725a8d09a6583c181c960e8643350926464fad1ec688434b34537029bc1cb4072e03a603d980f720f7607bd0125809300f1b47972c9f0696826110d09850a08b2c267ca0ecd2c10e60074e433534ad072701d110cd4d2a90e78075a433534a2423301c801d560eaf193d0c95817361d4a692832af05cd886691c7e0e6f039d325c8493a19410b980faa43e8a2d5815b6bd6a4334887e071f839bc0e74c9ea0ca0b48c432cb2798493a19414ffc327a4cc42661c0b980faa45ab82b6c1654845a0f3008c782f0a327d0cbc325468e70a9b4533814c80a6034611a248d17068ce866a193e8651032f018a0633c287d319c24990bc28c9f4c57a197809542cb018cf04004403010181cae872144352397820022499119c08cf048b073e8200224990bc28c9f4537039681d2c07a043d4a1d85147c8a3f447b0206d135488de05e3014513af01232193e8cce02f0a327d0cbc0c6746039dd985350396c1d2e866a124e8a9b42f0a19410c9c8c9e4643031ec68308539029d03b9c0f680f7703df03c1d1e5e878e443d8d09d0a64053003d0aacbc3d54178567ce07a1463f817a50c8a07aa426b029291bce86f443620362c1b8e0e1e64ab0401454da178967f68977025e025e81c94074203be01db11dac8edb443d8d004139e8dc7437221b101b16312243750150927cc2a6d0bc28532029803b79565e1dc208028927454da178567bc8412046b81d601d6e0e8743a2a644c67d48532029801d21565e1d2a0bc2b3e7197f074891cf2262c1bbe86f043620362c0e1c06e408af947a82f0acdd41e0c0e4b074301e140f140f17039301e241dfe878059e6a21584784a9f84603a052854da17850bc4864603c12152466f2337603c0acdec0bd28be619d183c3964980f0f45ab01168676215020a1421b410d8806ec0387017c9136e062a0a0d05e2436ca1b691b6c8d8b06c701b201c0c0e1f037f017c9162e057803150b478200a2b6c16ae089e19ca254090db086da4362036381b2c06d003630231d115cce0e080285e24a152bc200da086d143620362c1b0e06ec06f381c381b2e05f244db8293967020827447731e78200a1789115c04280283218242c341785180ec99a1536b376052f8781997f05e1854da178566948e6f039c83aac0f720f8b03ec03edc1e4e8f3a443d8cd8d0a64053003d32acbc7af4178566c032fe0f4d0a9b44c58150065ec8549026b0273d1b8e86e443620362c1bce06f005272147108f008da047503b39122c8cff53610681854da17890ca0b32d463d01cf01cf6075a07bd03cad1e7c887b063f01ea10a64098b02a0014691bbe86f043620362c0db006d10a81050a028540fae59260fa782f0acc110e60073203a703d981e3e87994c8d8cc8865fc3d1a1536853204c581500662833084a8121b610db486c406c70371c1bbe06ee661706d04368a1b490d880d8b06c70376c0de00dca028d2273d09ac14462850142a07c32c9303e0cca5c655e32c5196d021ed97bc1b257ba431fc8b0c50a14076903c46170185813964a9a3c26cba2080285e251e80273d36b68c1704d70457d2024070e4413a1b1011dc0ddf203532e047272c9580e68863e02f0a17a5180e65920bc2a05242f0a301c32c8325b64cd0401454da17890ca08619061b81e511e76887b19632262c0a80243604f5a1ba50dd486c406c58361c0dc8459a18fc3d3a1536853202980cacc657832b942f0a1e81565e1ea60bc2872a55978e57993321785180e05e9463f8191879fc17851d1eab2f0e9311630da104014493a2a6d110c08870222039d81c9e8729443d811890da086d143620362c0dd8070e03750457c34908aae02ad02819139427aa08028927454da1560156e0abb193ea21f8110e0444039001cb81cec0729443d8c9990bc28c4b0603814150bd28dda463f8362c47128e1e22bf327964d10f1b443d89ff8a81417890ca0861a061b81e511e76887b0a8121b610db299ff43620362c0dd20dda08162272c503c21ec64c4540a193e8cba032e065ac633c1b610db4a7fe0362036384fe81e3264ac1cd20e88b2560ea50400420b020a8278491e4d15c457cd3bc301c633c181857dc249d08c4845a022c050e0cf4c7cd464f46529560a06ae46afa19b80ce206b2035f2b5c8473017416c3c1118252418980ae82cee08b405aa1868b13799022243c63f832374edf2eea973ca10011536846603a003a5c0e9c0eab075781d68100e080e03a8225b8643a074458ffa286c16ac256318fea14a00a5c10830743245e17ba441d50c400d764dc0019c41d4e8ceb05ab010d0642405c05fb90aef190703a190a5cc82e1536850e1774ab72854da26f849f80e8f453308df95ee0c6ba63f68a5e63fb0856043d88f1474343a9d187c724a0b80c76a0e40bc9a0ec88722039f039f81d740ec717752f8a861f02e6cfbac11980e400740074b81d381d56075243a821cf949b41d120c8091e20994107a63c08c2a0890a392c0f100e8661bd31d218ed214b81c960e864b73082f09890c9f5733017813c3a0c9f4359032e8294880ba194c327e08008926443f8110045d41005092497e646d5a36bd15bc06c403640361c0df8082742bc8b0f8297242a85c58b2f0092497e64587a36ad0d880d870387010050bc48570056f8209d15ec17ca634e531a0a1005091dff075245a70188017162cbc174a87248753c341d0cdc06b9626d0b4e404505e2460b818285274147147c0366a153686d006ef88f8c8a8c2b7829b085a10b0d089a083d04014493a91d422be8f9f43872387d0e2286c406c701b280da006da036482329119688af022c92eb85c58b2f00924ab7a48b18dab93eb0f0e82f0a313809f809f702f4a130009e2942f09c505450268057590cdc0cdb034b034d8143c3120468da19c41a7c5726124e8a9b449fac469152e0c463b510a9b4328215080ac28549054b0276c196c8c46290d0b4f05bfacfe82f0a178962a004e2425f0130809f085e94311251782f0a1789133e09a70283217a50c540be60be506e00374a7f086e72373d0d880d8e036801b18387e412247c48505431509bb82bc97d882a31b72825530bd844d849dc465c16a8a14c2d38ed4cc4b587e416985e4c94c64683a1a150cdc0671599b09274374a93810d88045937330a9b42860c489254650a2138eaf7513f70927436c12d982002271d3ae6051e4f2c8108177ac249d15368650436c01c683e7a24fe124e8ddf4fbc86f08493a1b601bce2f67127f040044bf013893ad604e4440da20ac10542f9542782287d09a013b20bd28c4e0c690856043d09f8c3bb422784f5411691f143b6d08b423e2437621b100da02f8b423222158088cc3be11b624da12fc053c027221a312938346a124e889e11cfa1b4124ee86c4049b91a382a281340a57c170586c42a6d0a1cba4e0d648d674337019c40d5c068561a71497452d8a3711ad494492f77092651d5236397aa0b4785dfa2e9d66a4317d4fc45eed1de49f943cd41005124e85d0049fa1164118ca3dd444d02c98104e8428168d2cca32952f015ea72f7d60e90926585a212a4126c868553caa19c40910067049733077530d308382f12194117be05f0030c81868186c0c37039d039d80eb00efa07bb02f5817b616fb55890c2a0890a10010d648d66435a219b819be0672033a033fc1ab606ac048ba245916b4082b02dca1088435433781a3e0d2e0bdd813b0143e09e64c670c9f4357035e80bbc8cba4b770c9f469f0357d1dd4100119f40cff069d8245d122c8aab4415829ec2384327d1a7606ae4775093f422701740118c894e4457823ac413cbf7d12cc306542848142818be29f85362086a9827a14a0608e0926454da30a80f08853007ab2191808f80b7646ad2356d0cdc0cdf067f81ab80d08091642f02128849b416d0405e2f9b0615029780f08b0325822a8f0d36e8bf821536b03445d301f09315e8b9b033701f010ce808b70435014384f7a247f11c70924047d63d5a177e99af0d5d0a9b42f021ab91abc8d5f4358219b819be06710339019e41a2c0d1e034a01a701ab40d0f0360833ac0d020d1b067b8bf80200aafdc078f2c05514341a0e2a050a9b478f2275c14341a0e0d098bfbd174c0ba7053f82aad5f628a9b57f9a13e40a8a0f5653b32262c0a8025d746e3a1b910d880d8b06e701ba813b609eb44f521870088c0c6a44fd08ba84932b3790a9084a1389905b942dc211f0190e064804d5829fc1556866042a42316853d889fe443521171500c17517ce43b195fb22fdb5fb104ee46b90a9b42871b0f8d880a9b97dfa12c0096204b204b382aa8298c90054342219b819be0cee06a701aa8171624ac17cb01f090f809d6a4310031680890059c45db0b1e861501e11308c0b8b17db092b057fc87c2461f1b808507814200f309b5c1e3d057c4d7f06ae46af219b819be06a906778353c5f4807c04cb8a6801174c08a616750b9b02c722c7918b429124493a11182992112208f416e61a7686a043370339c0d62866a16ae5dca12fc14520bc28bef15b524660803040151fea2d5d7a5430fc14fc279a0a8a6dca0b54509e0af82f8617c2abc987674bc983b14bc980ed20ecf173c83b2916ae2f7616330ebb8200a249d126e045902eb08f754852231a48eaaffa5586100215368a1b5cef044e32fb2f6d15372ec75dc30a9b4227023980ba01dd4424922ad8cd641430a14411f82924198831242bbc5dfa1616168e85fc23490b57056d88ff50b64915f3e65059445fb0624854da286c2854889e0368a685c59544a8c381410053f9c17d9161f040148bc0457d1194871144579de5885784268becc343c252423fc08fc96561634bc96080284914bc7a10a01b148af746c586f9844d011d0829c100515b62cbc02c2a15e42f1e8827436b211d01b160e160b6505e2565e011d03fd885854249292a00af0105145fd1423973c8170042a4b81608028d8703811601823a015c03e6416ca080285e248f08420c104e847402b8012490b0a8dab436b215e00d880d8b02f9238381c2c0bf705ad85b2844d09190465c1be91bee86c406c70361c0db006d25cef0b57056f022685968232e124e86fa437e21b100d9006d806d7862f849fc10011036921808690400420a011d011340571040da1079097c75ae5d34b35a5d422a6e080086b946bb219b80ce20cdb068d9f7d8200a2a6d0bc4862c06d5a36b90d880d8e06c38366c1bf60702038c01b48104e8b170240022bc085495ff45a322329182e0bab48290d8b0e292ea00bc50b560577815c03bd48a9b42f1218b01574055a175321b101bf60702058b89165112e04710465a1b450da48d8b06c7036e81bee0e2a04a721615173405fc05df218610ba406090b450401436801be81196841c0b0b0a6749610bfa02fe041e865b22eac191c06290cd9085612d92156822625968200a2d5962142d595bd422bc463451e91b8e8dca46e5a1b101b1c06c8036c01b481b5e41f20db086da4d0701b101b1c06e006e381be80d8c0e1f04eb213a9161ca4ae056f815c04cf41701011417056674249d1196a4603293070e0373010050bc484ea521609d68d388cdb8d24238a973521c912dcc2a6d14362e5d172f25b9835721ac10cdc06720359035dd0174a7dc49b4921057fc7fe43ae41001153685e1464fa243c4b7284b8025c825d80ee40efa03bf03bb95c7c2e4044df08e8812dc089e0f0921ac10ce40d77031b21870197c065c12578b8683b741da90a5c138a153685280533813883b54249d1536865042ab01508150c093f465b22eb8336410051b0e06ec0413a26b828341005124e8a9b4235023581d4c874543aa23a3912dc0a1b11cfa774048f42e2c7cf4100516bc05711672091e854da17890a80098b04750a9d909f086e94375237590d880d8b06c70361c0dac06e403788273d4b8e0c1720350b6b15f704014493ab75c5b8488860222011141cd48e4f566f8b7dd10ac25b2021e0726854dab78514342c4856700295c1cac872c42a0023a8131609ea4375237591b160d8e036b01b900de2049044e7a291828cc2a6d0e4cacfe0733a2b6c12dc0a1b05abad90854da25b8813c1005124e846a046b0235c0e8aacdf16e2812410dac8d8b03780b72459643a1e1536ace003a421500ffbc21584b64043c1d0f2daf16d0a3c9d0fa2acdf16dca21584b64043c0f130a9b44b70286c113c2ce0167181e991f5488ea02d51dd296d20b37c5b562cb21e0f0a9b44b70b3800f4288ea024926bb1566421584b64043c1e0f0401454da17895b048acb056701f051e3ead85450d010f01536896e044f0b6410b542ce31f0d08cb4368a362c1bfe0b2b4595218701734196b0c6d0492526185b183c2ab3f84b563dfe080285e256aba25dc0978097a0777a1db15ab42cdf0493a2a6d12dc0a1b044f0b585139e8dc74372237291b9686c406c5836380d9006d8037501b481b5e1a0044f52124512b67b821dacacfe0fa5a1dd90a581dd444750ede842b096c808783b5a59c02d52442b096c85962855a1536ad0b4533853296a5c209d13b6045013d50a9b44b7048445a800791478d223a80924ace306d729dd83c9410051536ad2903e901e9111d4054004c581249139eac48452b836ad0dac8f5a43620362c20c204d606c3837380dd409db25cf089e168fa23a858908a57079fab38c1e9485aa167c25a48200a249d09248dab436b236b90d880d8b06c70361c0db00d9706dd01b48499e0462449fa1158104e84c649ff2cb2166f83bfd1e1cacf756822b2e8db642a6d12dc0a1b044f0b2f83df07bea193ea7fa466da19b80d5c06b93c6d04593b9504014493a2a6d1dfe8f0e4787a16a812dc0a1b08242958c210606d143692362c1b1c0dba06d70933d24d423ec413c327d59742b053c6d0a5a5891052858910400445d21179107e22ae59b010020a52287e1174a7731177085612d923c182f0a18d918d698b612d6081303144297962441ae41ace62da597e18da0d60867206bb9da98200a249d1196908303682209d0d880471373325ac18d72c66126d0eff837e25f8d65541ab90d60866e033901ac81aee62da0da490890b0b052e58910b7f403106050a4305c00bc08c9f82f0a13913dd25d2e455c124a0802892742f12afcc55a62c39163da158815960566039801d380ee80f6607c501f240f0a87c145872142416ae23f1037d237dd1e3e86c406c701b600da415020465a2329089c2449049fa3e1908b005a603cca5c24189e1b764a63265550d0a9dd8292f0a9b521001cd01f4c07c0077703c390f6c075203e80142458be2c6845a581698588caace425b091255bd4b1941854052e589304b004b3053191d94a4ac0cd38f9f854da14a015762c461625253191a0e86854337019c4346206b906b38669c32aa94c3031b2ab394b58079154108f368d18817004b7c9ea03231040145a581698559cab7a4fe701be91beea449436203639460c19c01aceab3e08028927454da119808d408d60236038fc0e820e9e0743a3a990a120adb11fea37d91bee86fc46c5836380d900e160369036bc480485b245cd031ec581e8528055d850a8123e0745473f2b04c18540b87193d0d7b466f81b0414fc88a208009a5744b30296c18540b87064f235e91afc8d7f4337019c819ce0cdb0347034182f7692da153689be02870afcc57d6840142f1225dc09780eef556684e88200a249d110c0887073522d5c47fa908a118f04014493a2a6d55a62b8c42090119808d4046c071f81d040e980e9e03ab03ad808200ea6456d88ff50df48df646fba1bf11bf486c406c5836380d9006ca037101c381c2c07190369036bc0dcc240242d922e68173e0c7b15d501d510b4c2bb5429402aec14ce142a073f21d1512cc0b8702842b2482f12275934ae8bfe04b302e1c14bc064255922262c0a101d16574e1a5745c3ab9d854da1789157605300299050a00c8485ea05ff013782744178913ac84ea4d2ba2ff8133e0a5e02f9226bc09b20e8e43a5219180a8a047c155fa469c290c10051536aaf5039a03e980f800eee03e081ed80ea407d015b783e7d16ac2b7a437d237dd518a9126080285e242c422c3d0ae00adf02bc015e493142a6d14ce096e495905a615972283c0a100aaa055383cd90f22ab5602e00ac140bc086ae46afa19b80ce206b2035f04484333e85e1464fa19700c7c118018cf2b1c064faad184ffc1b5b4a81044604a102b050dbb21ab91abe866e033881ac80d7c670e15368c9f4533814c00a64250807ad21e91560a2b380d0b219b81af40cba193d05e143572357d0cdc0671035901af8333ea8bd463f9267854da669c298c2b2342940299c1d94a50815922ac0cf5046468efb4ac60563805c002f0265ac0d5c921d316d11214359219b80d5c6dda562c85c0560705c01583a313c1e6cab0a46e3a1b100db01502090883b2914bc7a8234ee0f5a452b9ea09581831ad1aee948333c909264890a8d8d175462b6080286fa437e21b100d900d8706d7812450924884f286d0b57121028ff547e20562039801d380ee80f6607c501f241e3e86fa46fba14200d880d8e036c01b482a0408ca51ba2116408b00f8643cca1698189e0ba602e005de846c61b764890995582f1217c41d6e24201f4f1497558b24201f3f1ae847fb09274328214e00a74078e4ffb87a1845792668bdda5b292868650841f88aa82f9232d90c527cb214bc326e4b622d6e08028d8706cd9d6c8c8d244850d64a3634337034ec124c8c9f45cf1f47820022a6d0bc2881a025c012e812ec072403bf01010101e0bca02f30a8e454f4aaa002872a98854da14a00a600532076fa1db937e48a7a38970c9f43288a80c1daeaa8f42850317c53f0861410d50a5e045b818501dd6886a043d8a7e109189a0e0d09831682a04142a077722e6c54f68c4f058b0525150041122392418a254102a58464fa1945536c8e610dd286ea43620362c1b0e070e037208e812184327d14bc0c9e465d0197019760b5a0633a18d9141e050a03142249915ce05b9457fa2bed08f4291402440a88456d4249d15368c9f4775aa8f118960cb7150183b5d14bc064e464f2191818fc065c076fa18d90a600a0f028503b6910d404d6043d8123133e6a7fe0cdd047094fc231ad0a1421aa183c0926464fa1944542e8c3e10112659117360a0f028501548154e29ff43302a87915ce0aff457da2d680b72847a02440a450126c8b3a458d84a48493221a818fc048c42b60a455094211c21ddcaa0c5509891e4775c327d541e0636432e25bb8507818a115ce787a193e8c6b4633a2a9cbc0c2a6d141c0a1a031b230fc76bc1421020c194464fc122025244a984e7c18a1141e808a0cbc319e080085e1456302b1c57dc29794fac11e80ba82dde4fc228ba14680a42053de0f7e51c729ec44b783ba947d4a6c9183c0c6b4633a2838141e050902850a7650e48074103b901dd01dec0efa03bf0a43948f20c3e1ddd29cd147d215880e620e9e07b381f100f8c07c803c2291e432941f02080085e143572357d0cdc0671033c81aa40d020917548a0a3e90ac40ac702b201cc41d3c0f6703e201f180f90078443cc2984c1676115f548087c2820022a6d0bc2a97842b102b18158e0564039883a781ece07c403e301f2052f407844287021ec52220a9b43e12a64c0bc0a38e126203d5918ce8c6a45cd814c052f89af20d5c8d5e46afa19b819be067106838353c0d02048c448baa618471c3d5a124c8a9b4298011e8126c84a20237012840f448b1e124a87c082e223fe8284830a8635c2a6d52bc05e04c3e8a3e90ef0872403a081dc80ee80ef6077d01df8521c850e043d8a580471c24c4076fa319d18d48b9b1497a6bc854da14c143c41001153685e14357235791abe866e066f819c41a0e0d4b035481a881a9e068102462245d51f4872403a081dc80ee80ef6077d01df808080bca14872143810f6292e03bc22c5949e480eca14424991536a38e023d03b7d126c85300237012880942056c03b722c7850ec3bba124c8a9b51c7011e8174c0edf449b214c04bc2046e0251012842a04056c03b72975d1b948d8e03690a4540b140eee42cf22d5c114c232a187c16460800884650e507c245d3061f53e681672080085e1425c012e40ed4850909c3068c468da1a390cdc067103390341d41741c391c3e86c406c701b400db4150228511ff6423d023dc51d88400449321ab91abe866e03388336c1a0e06810b3b881b85dfa86690cdc0cff12d9a1a15498806710c7c0c67877587fd908f4a36a0e22a47f436501b251d04a2f1519c8d8e0bc2a8d211b184484517a8c67464f21910c23c2db83372a2f61af49ceb504f0509145e25df80d648d674337019c419fe06854b6704b60362036383f9c0d8703690209d112e232e2242193a0a1214974b650400544ea341d0d0a866e0338833fc0d420d470357019c009188917543781781177ea8a411d98160115fe841a0212081b82002178508080bca1449815f917362b6a080085e154190a1bc50d6840405e50a1f54ee8a89242db1ff68493215f9510a25b3424623579094204a2066f81a8815b48ba6061f1494834021a0519be067103510357c0bc085ce15b50bbf46af2337c0d44061450e9238e1dbf047a126d0a9b4287249582c02a1c0633c249909501152187c2b6a080085e1456302b1c2bf41785193ea3b302c022bfd18ce85f60beba10010d5c8d5e46afa19b819be0671066d81a880d02048c52418106856d4327d15fea851433402cdd420c775d16de193a0bc2a3b302c022bfd50908604059ba83c82f0a327d0b008aff43020a0f10cd0062846b7219b819fe06ae4b67040042f0a2efd46c61dd74357217a50848066e02b5146c8352235290ce2067206af81a093ec41629162c994a42cc8532c6afc1af91afe867106738357c1a0c9f6208028b560a1427d5d3f9c06d042b817d8856da7bb8200a80ec341c1b5b46e3a1b911b9486c406c5836381b0e0d9706dd01c18500608274457026b808c49a44092f213d08d1c1318ef1424990b9c04a10b21094f126d06da4d07236381c3e457e3cb29f8e410e25d752f08371d22448dea1b8e06c6070f8457cdd1c2a6d3bc8889e11cf8116413b625954a432150849f28622099d0a9b428624fa85a7830ad2d941ae51aec8d774337019c40ce40d07034081ac04b662efe490896ce0bc48adb05c5823a809248dab436b236bd0d880d8b03640361c0e1c06f0037e038ac345485854f990305828468bfa0a39082b08e104ea525709d686c3a91f436341005124e8a9b42f122aec155c053008a8a1b410da286d243620362c1b1c0d87036a01b600dbc06e206cb837fc1bee058642bc815e0104e890e02f9222680992041e4274216b811d604de4595224fd08b47d121a0e86854337019c419fe06700bdd848c8200a2a6d0bc49502425b01b610db48db6522481b101b1c06c8036801ba40d8c06e80463a22bc32c0882744cb82b780be485780b0d1aeb22a3046e38991481124d082a112d0400449321785102c087f0220017a53e9222ea0bc28f870882252342f4c1700124ca74d424a09d490f448a7a13a7219b80d2c0a1f0c578178118fc0d5e466f81a280d3406c11114263382f0a17a50d64866e035723c8849321785193ea73e03d1017a50d648d6751b1a19b80ce20d3b035701a143e8e17820800892642f0a9c544e54236305dfa44850d5c86b0456382b28080a04080337019c81ab41005467b881151e042499193e8a7b02ea024d91a0e868443370337c19ec0d3b035701ae41a7423c04555a17810cd20548432f027e8635424994e00270a049b229ec080085e15376a1750080a23630bd304004683a1a150cdc0671033a0359c224284050204086b84932217810ae26ee049b240150d0a866e033881a240d5c0d2f05dfa287c4d9689874277016d1180c29ec0800892642f0a175046c60bbf4890a1ab91abc86b04358a2b1c0ac8066e066f819c819ce06960354835b80d14069a06bb81a80143e0aab5310a2a3c12ac0a8e04c3a2ce80c505c6618fc326e124c85d4049b2341d0cdc0699053da621833a233ad0cdc067106afa19a830a0f7e83b5221ed1dec2a6d141e0508028482aa80aa40aa7063309a304d54872403b523b5d1db4861402a4813584d063bae1536a695134e09a844cb8887e0725a39394d2e1ca215368e7a079521e794d2e3c5a1536873103c221e611e3c8549026b2681934921e110c2885f20c28268e132e28f1c73341f3910f63c5a1536872003a321d111d0c861402a4813580ea0887b4d030b86476704014493a2a6d0ca0862c02ec8684c4bc21a774a810371d0dc88dca43620362c1b1c0d8706ed8379c372886ea06f7838f80a20052452fc01189109604580413a24fd098c0542027c215850cd4066119b504014493a2a6d0c2806120890a1ac91ace86b44337019c40ce40cff034481a640d5c0685034c04410143e2620131fa221c088807264394a69dd0a9204d63435263d13130f47854da98c94c4c079643c0a98a912dc1a774908a2df8ca5475d8200410014c5a8b870325075d875fc178117362626078d21e050f489a0e4b7f04005310a261d08320c7e14570c7e14550856130e885591e0c2e1c4b668d8e180e17a60cdc0671066d85eed25cc25992f8436293730363e22be926037230c2e08afa18580e1c92a60362116482f1218b00db086d9436d21b101b160d8e06e38389c0de806ee070f8273d0a20115f05fd029290c1430be0802892742260226c104e8482127f04c60226148585c3897ad14bc11214a509a8882f0a29783510933d469f234fd0ce20672035f035dc8d5c10050bc486d8436d21b101b1c0dc703630387c47cc275a0bc489d6427525d79099004d924c304014493a273d09b00827447382479083c847e044f893f8200a262c139e84d80413a239c3c148a46123d15023457202e4f50196b852f064e852f0c9e900085e19017818d9193e865e0c8c202e85b58aff91cd892682e024d8836407098265051c889106dc91cfa9364282c5ee02f0c10050bc48acb02b30969478fc11d8a454966c3e0c16a84ac61151484181b493b040d8e079fa36b924b42a6d1436087a48b11dda0d65057916950997083d0401482009278200a2a6d0bc4a55e42bc815e04aee84b60a81291240db086da46db21b101b1c06c8036801ba40d8c06e80413a11300ae008c742c42616517ac0bfa32c104014493a18b04a2c2563049fa226c119686d04368a1b101b160d8706cb8209d0ae008eb0faba1079132e18620db0a5204362011300da0232e08028a9b42f1218b04a8084b60a81291240db086d9436d236d90b0a8b0f43620362c1b1c06c8056f815c01c4e0e06036301bf80c30882745ed81824115e0b17168f2516129c816151beea44946c70226c91141005124e85e2431602b7c0ae02520049fa226c119686d0436921b101b1c0d8706fd81c081bee08274587a22bc0c30860905a3a2f6c58bc10050db086da4362036380da006c60465222bc413c18002f94249d1c4e8e2a4362036380db006d2049fa226c465c196920741391138e84c20260945085c38eca8200a18b00bb20462445701168104e85ac42b8841e848787d2cfe6425f849ec139208b4119215368a1b044d89ea868da19c41aec52f2080285e244cb013280be488274241013711ecc249d1536865042a502a58e20c17890ca0870e038d017c9191e32da0dd286ea43620362c0db006d1482b0adb3e4f11970da1040042f0a9349097004b9126589c6864fa9338194e933208a27cf22208852e2efd052e498d0c9f468da19c41abe0d763c6d177e0f5005e08beb8c9f836b2362c70b417851abe86b04338819c80d480d773fff0652193f040043408346c0918891742722271d083275ba0ba4257e3b3a457e14b44872080293750bc50b562ee5146e08a8a16a8f30c1005124e915f45c581c391c3e87114362036380d940dab036d01b2436f0093f4248a124911f650da3b8210060bc4a47f1248051e93fdc13aa1b8e8dca4362036380db006d232f30400448ba2dd94908042215dd1ffa122f12de08010400448ba1601084873a20e1c8e1f4362036380da006da32f30b5748eb0b9f16cf0bf609f10a5b09c50401454da143810f6115f43872387d0e2286c406c701b280da006da0364854081196909f48a106d04a7021b101bf6163208028a9b450d8232d1194844c022b08279209892785ab816150df48df74362036380db006d232fd089a104f0a9b444f050a9156e27aa15b63e9e08b224fe4850249e08008a9b42f0a12e012ec0404040781da90a64076e4237029e80a28869a466f833a80d000d5e47eb05700477013280898041e493c84f88200a178928f484ea44c7013189b9c30a827142268eb6c1be91bee86c406c701b600da4093f4a811f4c91fea2d5c0df48df74362036380db006d20a810232d11345f122a0477920a18315e0db00702049fa11640bac2d1a195c90260cdc0cdf034b01a691e4c178917be05f0073b01d611aec226811dc107a080289274235011b0ff8c2d591c5c2d5cc13c1be91bf486c403650361c0e1c06e647d7086a3165066e03388357cf2542d5c15b6089e02c4242852f621bea08028a9b42f12143828f484ea426c81360c8ac2ad828e42a6d0a18281a0d901bca11dc209e0c4267aa124e86d8036f0257c49fc249d153686d806f3824fd0a94293a0bc28c6a4300863686e3a1b910d880d8b06ed81bc00a228e7a143e28ae173c178210f6392e374812320e7c8a5b3b9f05d434a1087a0c888ebb82d408bb849321770c5841850775c12314770245e0bbc8cbf155704004a86011e8103688db217709264e4ba1ac91acea3634337019c40d5c068502f021750c56c3e1c0f9891044a469c978db10768821e072183b5210f03ae47138200c1168ef242a6d0a80098b0a3509174c59012a849b4227827c4191808f8064e448ba35fd19ce341a1a0c8c9e46738d7f82e0811f0ffb47254200c2bbc587c1168463c1005124e8a9b4443011100e4c8e564727a286813160540349b04914249223f809007616080289274248a124911ce04722f6704014493a2a6d0bc48acb02b301cc81d3e0f7f43e0a1e15161c850e05ab842850df4844e287106b246b3a19b80ce206ae0342996c8f8507d28200224990bc2a154460f030a80c240c1f030a08634460284b102590259812ce0aa602aa08c9c126c8d07434221a150cdc0cdf0338833b80d12069206a701b0019fc0d5b06b388cb00bd28ac70565010140810232f45db030fc0cc09a8c063f230982dca81290c8c23ea080085e1425c012e80808485a08008926440b81030119c08cf0234011a4100e080e0bbd044850d648d6643370337c19dc0689034901a640d800d4606ad88c1c0b748bbb4324028ac187e0b9b0262011244f3c2e98176c0aee05bb230fc0c90198208008926464fa89d444e0a2d5440b81030119c08cf0234011a4100e080e0bbd04485177e85e04dbb01ac91acc8ba703370337c0d120692034c834ec0d720d4606ad835bc187e0a7e065d02bb818d48b7643142192415568a2b04fb81311020c10010bc2a02f113e08ab00bc09b7605cd02e6c45902277425c012e9020c2a6d0ac40731074f03ba81ece07c403e403df90f0887c243e02299c17160adb0ff621be91bec86c406c581b601c1c0e160dbc02d6c0b628474047317fd8200224990bc286ae46af21ac50cdc0cdf0673819f81a0e0d5a06b701b040d402281456382b280810228945d301750174e09364c57814f8187e0660463521920192c062845bb22aad0a8a23ea124ca04a42dca19240c8c08fa453f012a4555c10010bc2a277425c012e902241a491a4c866e066f835790cd4249944d6178614bc21961131880bc0f08870a124c85e143ae03b180e7c05e94bbd0359d177e85e04338817500d0a62b60800892642f0a2978432c202f10e121588158e0aca02f401cc41d3c0eea07b381f100f8c07c80202810201efca21d4337019e41ab4219a46af2357d0d6086b1466f819c40ce40ce70345034980d820ceb0340833dc0d40222f42ea0889c200a886a029f030fc0918846e0250813104f3c16e50b70847a032404015315e053e061f866085d301750200a853e0447030fc155688ba4635227e8455c1005124c8a9b42f12327d0c580674067b033e819fe0699069d81ab81af40bbf42f026dd80ba405d405d382e680f848b9b065b830fc14fc0cba05cf01f0118d48aab464da24d915b605a9062581510190c064605b701a110d0a8f56448ba245919be06710298021a911b40470469d034bc0a240548450f827e8145488ba425f01118439804e944eb21360157e1f2c4362036581bfc070a038b01078165e882743122363d17f606c805b321c245adc10051b8e86e443620362c1b0e1b9446cb81360083c209e0800892642f0a327d4342866e0349034ec0d5c0d7a05dfa17810ba80ba7061f829f819740b9e063522aad19368936432301a110d0a8cdf0338834e81ace05484890a27dc09708106080085e1435904485097004ba102202efd0ba8865e09421232315e17820800892642f0a205c081808ce0467817a542fc245a0800892642f0a215842ae216950bd885f5102e040c04670233c0e7c85e9424526530359485e510f63dfa12cc087b0ec92177443d8eeb8493217850bd2977a03592359d177e866e0338864450ba80cff034282978ff7c24990bc28ebb474301da80f080966052f017a52ef41ff643592359d08f4066e0338833fc0d0a7fbe121e1911043d078690a888118405e52f20800840144932249d153685e142f12327d0ca08817020601198119c08cf023401c800e800e9703a703aac1d5e075a0403820382ef4205e429401550153c055102970295c14b40a5e05dfa178136ec0e8643a4a3a3d0e7c85d205cd03a9d11d407de465b830fc19740b9b031b21d490d7286ba46bb219b819be0671068b034780d2806b2069301a8819d606a4035f01931190c064405b5817a513560be6104081d4115fe8afb442b0219d0ad005f904f3a46bd088c045c0276214011896209b105ca82f841b020de43620361c1bce070e038d038e80be48cb6460b82a580cd88a4e42ae011f811fe093f4413a2539131e0dbb493c041e8493a36ac0db8091e4a45011f849fc2a6d0bc48650431601b610db286da46dba1b101b160d8e03650371c0e140e27037a01c201c6e0c2f45ad832d9182e0b66454b0273d0a30292a1536865042b001560411a6de21536a0871056a15800ab01b784f9621b690d880d8e06e381b18baf4249d1536891e423f082810d880d87036c05d79127e86e442a0866a84a74249d0db80dc70a45040fcbaf4249d15368650455f02afc155e1f2c4362036ac0db8091e4a45011f8127e86d946dba362c0d940e3b071b9a4f86d5a36bd0d8806c806c38372cbaf415f017160adb0d75016a415ae086b03f221f891f8e8fba43fe01f991fec0fce43fc81fa11fde07ea43fb03f5d1fd40fda47f383f790fe407f143f803f7c1fcc07ee03f021f850fd80a461f7d05e1461f818d90d728d764337019c40d6406be0327232790c88063e0bd30ba70643819390b749b731af50c0703020b76820021785158e0aca0b7114c3298d04a80b730d5e466f83498187e6316407608ca4465a1160115c51ba0da086d24362036381b0e070e06e51ba38d070684c2a04412217163aee17161c8a403e65ae0bc28c9f431b231ad0cbc0c3a032e017810bd28d5f4603819c5010430f832da18da0d7c19320d728d774337019c80d600bbf42ea18af90070178132d606ae46afa31ad0cdc0671035901a9100147830177e86ae46afa1ac10cdc0671033901ac80d480d770635a53308ad41810180e16e20b0085f60c6d0a9b444f025b8eea416d857fc327d14bc7ab213161466122e9dd7467fa1a050ba877860b628adb1d4d18b2126d04c8026c85f2856d9ddb862b050684ed89ea82f1210f834ae8dab436b236bd0d880d8b036401c381c2c0dcb037e016c913ac84ea458722ff8183617ca0a5c0a5a0743a1d21087c098b0d2ba6bb028cc15e4115e4232080285e244bb825e80e840ee6077503bbd1dee0efb05ed061183f74949746b3a19c43ec48685298d1fb84d3a14c68fb1a16603f4207764ed4a10010bc286b946bb219b80ce20cdb03590346c0d481e5904e3a7bc00bd284d406078206d0ad241c63ed08446020022499153685e1450d821e816ac089b061f018d90d7286ba46bb219b819be0671066d8341c1a3c069406a581ac81a9e0d1b04eb82c58163e859042e7024d93ee805e942fc82b583ad6206e124e86e9437521b101b1606d803689f4d8daf86368493a253c127e86d8436201b40119488a6022d03b6d189c0a8e13ff0a9b43160286c10f40b563ebf1b5d0ef314974359219b8dd6c232d0da28d8b0375038b813d4975845430c478493a1621214286fa46fba226c0d880d8e036c01b48127e845911950b1a06151f438359219b867b424d9197e095715570b3f12bf05c03db50609060b850682492124511cc460a153432da153685420473017404a7429ec18fc0c9a490d0a2e89e386a9831105f282f1218b00b0a8588460b02fdc30c419410e340e3a349f119436f105451557087a054da17890c580a1b04b70227816ae142a436821b450da486c406c5836381b0e06d80375036b81bee0e2a0bcb216150b10855a060b0797c30c42bbc0b5216160bc48650430c81868186c0c3705eb02f6cc7dc1b10d40c1005124e8d87036c01b78104e9d87127f0f474475049286d5a36b90d880d8e036c01b4808c488a633c506b946bb219b80ce20cdb068d81a90f7141785298c99554683a1814eeec17c90c4413e234d49edf138f0542127f040042f0a26180bf214bb10370c9f46530100115369e5d0f5223a781dd407b20202810201efc9ead4258012c4096409670802a19b81436089e043d02d5c28548674034601ae40da086d14369210d00c6c86c406c58363809c8861c06c381b600dd40dae06fb812f83b12855a09f10c9f4f500178132d60d5f431b219c40cb806be193d0c9f4653879f03d2a8926464fa1978197e063646bba66c50ce40d3f03580769c555c10010bc285e04cb581ab91abe977e431b231ad0cdc0671061d0336c1aac0d5a03590346c0bd28b5a03028301c0c081d73040da10805bb410010bc284b10caaa531933620d07434221a150c6c866e066f819c41874068c06ad819c01aae0d6702f4a2d680c0a0c07030202dd93ae61948138f0b2f4d0b86d1831102fe827c4327d3c8a1e350f199e588ebc8400864fa1781177e8ca704932327d3c96866e032f032fc315e863644ab92dc8f0c0c9f84932327d0bc08bbf4f0b98af820021785193e8ac6056381ec815f68d474352219b80ce20d0706af835d8298c17d70c6d177e42191e10865381785298c99554683a1a150cdc0671034601a841a8e06b903380359c34d4863645f7017a50c0a06040eb982b6857dc19b80d720d7a064f2197031b41ae4ef34255c19741daf4a440c9e86538c9f82f0278305dfc10010d5c977e43371de8864fa1750ef3c2a6d0a800a66026505198200a17890da086d143620362c1b0e0dce038701ba8104e89db02f921140132e06222eb1196b3be705e24ef60650864fa18d9316c86b24337019701af4327a18ec063c0b651da54bf205858217146c8cd88197831b44ddc413c16a8113c1192087248e20cdc06710c578357c2f0419b80d18271e0b5216220cdc1a32174c18a20ce2359e122e9c7a177f0448163f0b57043d0124911969aeb1b5d0400449322338119e04890e7d04014841823290da086d24362036380db00dae0248a50d411fe209e10f41d42080085e1435ca35d90cdc067103590346c0bd284b809c906c406c581b601b7452b2193e8d3e06bb02aad197c18da10f43dfa187c18da13b627ba12ae2efe0a8c28fe0802892742492124508e808e6047f0120082041005124e870e470fa1c450d880d8e0365036ac0db406c902492124511fc04800ec1893f82492124508e808e62f670adb2f2d1b9b177f08fb045b095f8200a50e8493c11c4413c249d0da086d24362036380db00dae0bb2093f85d7095f82171a668200210584c3c28a914568419130f040044e3a1058271429e8555c1b106e74211c40dc2418413c10a8413c520020047249096004b102590259812ce05500553015503a980636435ca19b81a0e1d5a473b9a8d8200275590814081639d51d52473f81dc40ef4531a08009cea474d81ec8080a0408200b0926464fa30783a728a6a0537029bc1cb4072e03a601dc41dcc07b207b301ee41eec07bc07bd0739c3b0c10010bc29d1d440d012e009740e46073f81de808080bca0a632341d0cdc0cee034901a841a9c06ae035c813c418d4844805cd816410b22859a0e650bbb82002744d1cbe0e9b020281020200a866e06a702e6cd46474451cee73aa153685e1464fa73a918de0638031d039e80eb20eb6077f03dec0f920fb603b4242fd36fe0d074342219b819be06b906bd034dc18d48c4f03cf2143018540f16421e073bd24228b7e193704ea4d3b8267c147c1ec20cdc341e193e8ca73997056910370a9b460f07338224286b246b3219b819be0cee034901a640d72067a0695034dc18d48c4f0797214300c280c2a07b523c1910f40b8b24270a9b4533830a878341700e64c2be82b647305124c85e1464fa2e3c0b9005ca0e190bbb8e59272d80c6c8b9b02f0a6a010d509a9a4339017d01b0c19820d748cdf06a782e6cd404729c124c89364683a1a1534e8866e033881ae40d800d67326f0400440382e6c392c86140890a18480d649a9a0d57019b8177686a1035c831a90b34647a343217862918724e08720436104f0ba617770400449326e0137581c70440b81030119c08cf0e3f215440b820b9b02f0a17811abc9aae4a462337c0be86a72173605c1048b2178129041a06170e0a5e048b233fd0d02866e033881ac81aec6f7a0800892642f0a70f11256049602e70712910340404040782f2834f48d5e46afa1ac119be0671033901a881a9e0ceb0340835dc0c6c8b87052f030a80c28056c02c8a1284111e086a0919043a04370827823e0916823705148e1d8178534f49b610d572523117d405f4053f9aa6849fa692865b4100510ec086f104f1c3a4dd8987d849321785193e9c2c45c7817280ef411044a4623579355c8cdf05f50353c2c741001124c85e14df5a12e0097204ba072301dc40808080f05e5069e90d5c8d5e46afa1ac10d62866e066f819c40ce40ce705cd8341c0d100cef067d834980d440d4f0360833ac0d020d1b06bb81a80126c98c5031b22ea837e20b87052f0185037f0066042a7011e8122e84ac4453886a84932327d19760c7e0555a11c0df642958dddc296c09c28c2b043301120d8cc12a448b42499193e9bdd4535814d814bc0aab4dd6a34fd0cdc06720359035dc224218da124c85e14de206d8434f486ae46af26ab92918866e066f82f1817d405f405cd8341c0d100d4f0d5326431126c858e42a706344166c662608008926443f8110830fa85e14d5722f18173664c60800892642f0a12e412ec077103bd024d90a8c04790a3d0d5e466f82e6c1a9e6a320d5c69ea0bc28c9f4637818e00ca80caa073b81d64dc74236c40dc1005153685e2450b8275909d489af04d71915835726dcc2dd41b6049fc362c0d9006f406ef1b9286ed8379c0a20292a08028877021c0827849322e1c14bc0c9b46bd21af90cdc067106838357c177e85e045d50173849b42e6cdb442a6d14ce0f164615014b80c6c94a3193509274bc88a9b85d3017005dfc1ab90cdc356a0a52053c155705c2030a018d92946193216fe5f16127e8d8b0db3051e0e931b5a42e1018500bc094840c6d098e0be5043c1e2d1b5e0d571a7a8d6e8590861305230d3d448442256649e080089264493a2a6d0bc29b12440d025bc097004ba072301c901cfe074103b881dc80ee8077a077b03be80efc0404040782f281dd6875c4d3d21ab91abc8d5f4358219b819be067103390341c19de0d2603510353c19d60cf706bb818d918d48c1e062783b69362a0c2a03b5221ac142e043e0d8ca1118318a0ed74d8c06838342609364250024fd096869ca0ad81646124c84940d3c8448854da299c18541daa35229ae536170a6706150784854da1c8514ce392e0bc28c9f4d7fa31bc0c706c1235cc124a12fc694631ac8d5f433881af80b80326e0c241aaf420021785158c0e5f074d81ec81f0e1a8c46a72353d0cdc0cdf06af01ae80bc08c6a43251a308bc106f086c706d2839f210f8743437e90d941b9a2fb036ae080085510d65a2018100e04050d6e01848d57c525435d41785193e8638031c8195019540c9702f0265ac0d5c8d5e4635219b819be0d5a06a786accd4241785193e9a9b466f81a881a9e06c10d4006a3035628638031c819501954075905e3815b00b1c993b433703568192e196b0635216680b3216e20bc299320c6b217850d5c86b04337019c80d640d7735271a9d0d751aa002c72353d19be0d5e08821a6482c4869951abc8cdf0360866086af18d682f0a35391a9e866e066f81ac80d7405e943130c6a831b235dd0ce406b031ad0759217f040042f0a2b180ac8163a124c8c9f4535814d8555c10010b1c84180b21071a196d04004493221fc08841642134e04d20a9105c0329508a711771a750dc90a9b450b9a5286c586f08d388d0788f0915f822c04628337030f8948410010840042104ff014802a44100109c884e24210810c840dc641c34648c5a34c308e6092504004890a1ac90cdc0d4e05cd863dd327618e4420c19248200a249d08d408d602480e7e826b04ea829e04f182e08bbf83360cb6843d877684eb25e004f54371c4eb438dd0d9436de0da499fb46c7026bcbb9c54081136118a08028927444d824fd0db086d9436d21b101b160d8e06e3837680d8c082744d7064a0274468b8890c30a878746388173663de0d64866e035c98c68d09942a8200a178920e605884587a17c915bc0af6104f062204c7027592f0027ae0bc485f24ca0267f4387462ec503430980c2017a61b1637fe177e85e045d518af8369267ed328e8d8e026d177382f121b610db499784362036381b8e0e1f04eb213a9131c45820bc4862205fd04f6844f1912836c265e10d8809ae236305e2436821b490d880d8e03870372833b817ca1536865042752371d0d8806ec038d014190a9832da173e332e0c5805d9036801c100b58232e177e8baa3363197c0a810660908c499a902e019db84c709d682f0a672d17540bbf43572357d0d60999c4337019c40ce40626035901af81aee19a00bd30c9f4ce101781337219b10c57a19b81af40cba333f09274357266710cdc0c4f068381e692176845829a706b246b3a19b80ce206ae034281781173c42ee0d72996b433718af83620de78475894e84a721b591b1636ea155414c64683a1a150cdc0671035c8359c224262da0c7c1121064f22a9cc5b4249d0d5c86b04337019c81a0e0d4b0354835dc0b14059e45d5042ed0940093f422c01e69141e18d518d7047a09591984124f0927444f0226c0fa20f6e127f0faa03dc03e7d1f2e950228550b5711970f9647cd03dac2a044546080286d8436d21b101b1c0dc70363191687b381f100f8491510f810b9b32d714c6177f06b946bba19b80ce40d070358053182f042e6c187c05e04a420c678493a2a6d0ca0845a05ab0232d156e09ea453b09db87cba11683cd42aa8298c994b18d70b4b05a70231d1194889e07b7150283370cff8a158d0785cd85e0844d893f8210081b8200a1b410da486c406c70361c1b94645a0bc4926602f92275923601c3a0d5c06b905df216686354178518d4862605cd817a50be819820bc286ae46af219b819be06b206a7817a51876164209e8281a13ac84ea44d792668890a18480d64866e0350835380ad8163a0b2094951abd087b1eff112145c381ac9278e1782299a209e104e84c90be5087b0ea3150208c5087b021e0764854da299c0a601d820d60867206bb98c6849b263e4342c17850c200c2602f4a1ac90cdc06ae035c8631918b463b613dc85560a0b0f9b45ab98ac83388359c890c2ef91754059a02c8235390d50866e03390341c1b0c63120bc28c2602f4a1ac90cdc0d4e05cd8178115f40bbe42cd058e84932341c17360bbe45d501668126c858e44a301aa10cc086721b0d0ba6177d0d4b035481ac80b1462fe124c85e145d501668126c868543388359c0bd28bea05cd858e861f0c6a853f04f18493224d9315e0a7f0c5e85e08c5d05e1847f0491862d01928330446c037642ced18d4860205f385e982f0a31ad0c6c86262f6f092642f021288246424991a0e0b9e126d0a9b4bac85ee9088c1853429402ae815760aae0c3e03b3d12cc188c044d054002f88146e4a70023291f5688a6022c03ced189e0adb0c44816150b108ae6060f031ad29401ae60802840e0c4222df8113c150003ca25f187d5c11382f8817fe4200a21382fe692a3119505c12f8b0401454da299c0a620a6603c523d7d1e9c8c2a0c2b02b6c1716185943620361c0dc406ec0c322103830ce17c40b0b0401442701138bf9c1005104e89bb02280281c0f288f3b429e0151409a014ba1557062c037d0389cbc4453191a0e889e2f2f17e20767a6115298c8d074342a22780cdc067103ca21ae41ace5dd217d617a612dc2a6e171617df4200a249d1536896e044d011382ffa183008418209d211086c4036c024fd213e88fb0369212451b1c36ba15368aaf02870143008c0078a479da6099183c0adb0b1114bc435ca1ae91aec8d7743370337c0ce20672034b034d81a4c0d1b069f85ffd0d880dab02492124508f0180b44bf014f00a5804e24278213e8555c2878300a147442a2813400a54147a107c08ff07afa151409a0052a28b317f3056d85858200a249d0df486fc436201b201b0e06d806d78460c413c1005124e85d906c381b600dbc0e1b0413a24fd0850057a02bc82ebc4afc1621092486fc43640daf84b305f582fbc089e0f2917da0bed85f2c3c54296cb8c45f2ca6a41be92244209e0cbc1782113c07944be581e292f768cdb4673219b819ce06b906b51703854da14382a000fab45c385de8174c2efe080286fa46fba1b101b1c0d87036c01b48213e209e284c10022f06978b2f610c4e061d05e98200210b010be206e2304209e1bfc91942a050adb0595a37f91bfe86c406c58361c0db006d1036b037d82f2c0ecf4a810232d08008a9b4a6501e2918540430042d0206d14360cdb4a6107948493a2a6d171605854bc7a12d012d624fe080284914249210a0a1b42a6d15740abb2f0f06180b1108cb4368a362c1bfe547e2ee2547e1b161b5a0cb8327a0dd48d8b0dc906ae433701ac8292e5d5e0d5c86b04337019c80d640d77089094bc86e504ea884d14d2854da37f91bfe86c406c581b600da215020465a286c0a1c07944bb1878a823904928615052f10d72866e029717178200a275909d4898f026c0827842b174a8a678a9b82f0a357d0d60867103390346c1aee09c74272218d918d6860505f705e98200a249910f4087b0437821d81d9e878a4413a259814b60d8746c521b190d880d8b06c701b800dd20dfe06ed038180db4170103ca25c242e040fab4a8fa1184117c146e44a785c61292e86b246b3a19b80ce20d3b035c81a14126c853e0555a15100a0a0f3b4627830fc63545308080085e1466d81ac829788d7643388346c09c889c744bf81300103684d40bd306ae4358219b80ce406b206bb8525ca5e45ae4493c2a6d113c0a1b027b227b90a80133a08028927454da2d2c0b4c0b4e05a7816a01f5687d247cda58302a0416df03ca22278143615004437821d829c0082742322361d08b206c4049fa1ba4a434100509dc16ad442b021e810f6086f043b03b3d0f14882744b30296c1b0e8d8a43620362c1bfc0e060b60218c02a3c949744bf81ac91ace866e033881a480d0a16352a3f09274aa4a25fc09c88d1b43388357c2d688459045f024fd0ba0165a0b488b4742e9016080b2885c105cd05de820022a6d0bc29500455d014300a1c0f3b43c525a41154c05540a632341d0d0a866e033881a300d240d670a4b857f912fe04e2427221348105405e9430f09e78200a2499124e962e0a70014b82cea15e7420a025fc104e8d8746c521b101b160dab06ff038182a9608c642d2251b9129e095e0aa61619849b2236c24641005124c8927462f018c02a3c949747e5a3f290828097f0359235991ace8fff0413a19b819be067107ff0361d0d240d3b069501a140d4c07fe036202c581ff606e007e323fe813360ff707dfa1fe80ff00fee07f581fd01fce07f203f803f6c1fae0fd603f4858d4118c88a6022c85429127e84e0025003ee9126c87e6454703f3c155689ff44ef8fbb84932111828dc89e744a7814f849b446742494249d115e057905a3a1c090d8806d006d581be8118c844e049fa253c0a5c161d460f02b6c2c3424992b3a897f0b0683b3d086004e4434621a390cdc0672068381a08126c88db02e0848c847d954c8200a1b610db286da43620362c1b1c0dfe070301b1829b008274457815e45a3c10010bc284b10259015400aa814c64818a341d0d0886854268819b819be06710346034a81ace09c74271220fc098011520a0104004493a14b82afe959d0a70056e508c00459049fa12802baa081b4818a336d151c066e069d95c984932134410b40ecf4ae4013892956068c43370341c126c8a8e053f0aab8200a12f812fc0f4e4239056ed0d880d870413a2b781656841e493c070086d582e2c24941005124e88c6444d051b9104e894f06c3a36290d880d8b06d5838180b4885d204af0569d10b455360800881b4818a336d0cdc06740357010d10b820b9e0bbd040044932249d107c08af02bc8206d168e8cdb433821c090cdc0671036201a481a7606b9034281b40118c84460227024fd129e0936429f02aad187e063444fb89e6820021005124e85e14aa50206d107c04d10a700271d0d188d1a4347219b819be0672068381a500d640cef069301a082ab60827444d0231908b2150a449fa316c298004a002f4a112409800a7e13cf092746c3a36290d880d8b06d5837f81c0c154b02d22231928dc895e0a8603b3d1716124608c0547e2a5c178608028a9b442b021e810f6086f043b03b3d0f14882744b30296c1b148d8b06e3037682a640f3b4286011680a08850542a489bb8200217852a48081b466da33990cdc0ce70346035a809c889c74260013482f4c1344138e868e433901a08a8642b6c595c100129ac1500442b021e810f60ecf43c52259814b614974359235a90cdc0ce7067f83398103688f702e0891784932249d114c04590280224fd151c04a0126d09274a798a9b8493a2a6d29e288af02bc82d1d0e048e0643620362c0da006d90824225a8096c24fe08028927454da53802090896a025b051b8127e86d8436d21b101b1c0dfe036302cad15bc209e080286d04368a1b101b160d8706ff8209d15bc089a16570a9b4287030a83c54128049fc1005210610af104f09ef455b04f6826309d685758aff890f8aff82870a9b8250024fd08b2118a124c84b1025909368683a19b80d7252f2189c0626079da11687d5c30fc31b42128838c17851a768d3f4a55a19b80ce404c00359035dc0bd28c4e18d7053c04bf052ac555c253849fc34ed1a7c866e033881ac81a36149709c50c9e4a440d7683370d3b890e8d3b83370352c0d52058a1677066e066f834781a4c04ec09e105e143089437866f8d4f8357235790cdc0cdf06a58353c162c1642278e1aca0d5c93c60d610a9b42a0894e833886be85ad85b18a3d8a9b82b8041e86bba19c8358419c46afc175049b413890842139215368a1b0287099a82a109ee854da14384eb419b80d2814020b1086c40df504014493a3d3928763d7e17ec05fc165f040148210927866d881b8248a10a91b5686c41b37040142f124221119486c4036921c381b1c05f246d7037dc0bf80491421405858200214791a6c8d3743370337c0d180cde285d121e1af5040042f0a269c134c05e9440da35a919ce339a080085e1440da336d19cc866e0673819d00d180d6a021a017a50980139208fc04720473904088ca093f861385e9823a08278493a12450924847e0238893f86d5849189478d1a84e3a509027141ac82f4c19b835cc2d5c113c232e16ac045a1195085a0218081b820b081b82f1218b00be48618438721b10713c10050bc4932a09f2a272c182e115f481e01c390e229139036201b280d9213ed0a01a283c0a100f2e478da26b8104e844c0231211600a024ace26888b5705ab016100f6c8f6f49f8230ec0c6c86b946bba19b80ce40694069f8464c155691e104b3076189cc84cf423c21d86154e0a5e052b84d110ec287a942c2013608f0c4cb4278493d0052d01e8127b809d64972829783b0c12f827aa84c8036201b40227213b5270505e246c381c38279c05f2426c8295c3d4c1005099204c80413a1e8109b005290f53066e0d5d066e033901ac81aee460626ac84be09b881d8526ec113909d1a4ee01e36861e235f098b03d021700910c17890be48711436501b2426888b5705ab01ed91ede8c3b031b246bc0d728f1b4337049990d28464e271e1399093303c6d235e862003db22d5c26888b8b210705e144d70450c1e5c88ca48ce02d580bd28f6f49470d668200217850c0009af026c817a51e5c87a946b32337c0cf40d2a069b930b82f12262c09900f1b48d7a18800f6c91c405ab817c924c04d120d941b26171645e20990098f02f921368413c178512cc0b870555a34ed0d3c8d3e43370337c0ce206940359034980d7c0c9e432724d680bd2926b060381ea509fc04d61e5d05e1491082fac261a1e82207809d6489c8371d0d880d8709a222d5c0f6c92e503b0a2598267a8aab461d834fd0c6c86721aef040144652232d084c0827422604a4c78dc178512cc0b870555a34ed1a7c8d3f4337019c40ce406b2035f035dc0bd2864e46038c6b8200a249d264a2a6e08028927454da307826208a0f028403cb91e3689ae04d784998207809d646e3a1b910d880d8b06c381b600dd4082742260118908b0050124df12f3079721848983c13c413163c6e22f409fb428f2211845544b910cdc06920890a359919be067a0695034dc22f409fb47b7a229816ac08ca4368240f10d8804be038711f3826b01ea514ae112146b32337c1a6e0646147d0827444b893f833701ac8890c209d089827aa171648460bc286940359017a50c020c0609fd085b0218881b86bba2aad0ce434fe127e845823470927454da17890c5805d902312232d08b40458028084acd0d8806d806fd81c38127e858c02f92150813d486ea46eb2375d1b160d8e036501b900e0a06cc0380827590b588bf602fe0107912962cba124e8a9b42f12371c0dd209d6427b227a917ec054202f9224fd207a387e0bc485f2492192a2836206d08493a2a6d0bc485f24933238791c3e88ae06c58363808c48dda036d0226c09e8467e088c089a0924117f835c8636866f8d26866f834a88c9c301c31442fd82f9410050bc4862c04d7026bc104e8d87436201b401b8e06e907138118913ac8c2f428082fd827b437591b1c1b32124e8a9b436821b450d880d8b036c01ba8127e854213d50474083d0d7a23c505e1469b01ac8147c86450bd3040142f121318131c082742f921b250d941c4608028927431601764139e8dc74372237290d880d8b06c70361c1b3606d803760365c1b7406d20383048e0104e88ae248307b6435d2188019be0d2613cd06d04362070e8231223292450889b044f024fd0b5888fb059f042a8200a249d1536862c02ec81130223c84624465a20ec08b4045802d6224fd164e0542129d0927454da11890a0c889b054b893f836908cb852d031fc90e419c4352417a50cdc1aca193c8a2a46bda337c34d4336d0cdc19d209e084f1431004498908013a9232c4756133e120a441f026b8232608aa2255040042f12475423c209d6425f047cc1e5c89af026b017c90f52898e026403c6d0f4085080278213c50a520620028a220b8224c10010bc48a0f08bd027ed09fc88aa462d0211809e20f1b44c70262c0be487a0426c847143d4c191832741005124e870e470fa1c450d880d8e036501b401b5606da036491c98200a249d1b8e8dca46e5a1b101b1c06c806c381b600da40daf0413a124509248836234b05290a3d040042f0a1800135e05e9479721ac91acc866e066f833b80d24067a0695013c113f6917a0224a10084554371c27541b106e3c13c50c6c8d26466f86ba831b22fac64f434d90cdc1a661a6c866e1af50471220d06090be50927454da1b600dd8093f454b8a0683620dab8627031ad09fc86b943370694836206ec86e3a41bd0d881b62133e09ae08bd0f2e8493a26b8115c04ea42312457d1136070e470fa1b101b1c0dab036d0124511f624fe226817860c4c17a60898089a078da1ed90a1041d6141e0c4f09fd0401436821b49207886c406c70361c0e1c0dae06e50457c092284924275220e8109e209e215e109a104f115b104f0ba61edf0dc7139f06c40387115f832205e9826d05f282f1230b80c2c17ca15d417a6135c273e080085e142c022bfd22a00604040da15a82f4c31382f4c16a88244178519b68ce643370339c1a8e06b906b502bfd18d686364302017d82f4c22b8115e113a479723dbd0d288c4f033701ae4635c229889842d2c0b4c0b4e07b7a41203db431ad0c6c8626061d85e98457022bc1e5c8f6f462789ff84d704ea87972283c4fdc100508b409ae02312209d0da086c41b0f05e1460f818482f4c249d0898041e4231211c408b024fe0802892746e3a37291b9686c406c701b201b0e06d80369036bc20de049142492209d08e2044c049fa256c23142499193e8b8f02e40bbe8200217850878087a0811a1424217010dc040da336d0ce08ce64337019c419ce068903460351c0d72068506b5042ed217e0b4f0615831ad0c6c90e242fb02dfc2c0417850bd2860504e32271d0a58262a080085e1421e021e8204690b8040da336d0ce08ce64337019c419ce06a106a381ae40d0a0d6a085da2d3c18560c6b431b241d40c3c10bf02f4a181015b441c6124c8c9f432a032a849b424990f980f6a126d040042f0a2b18158e07b207bf2401520e2866e1a8f04014852012491b5c8daf46c701b200da406fc0465a10702c441005106c083b0465a42282c44249d119688ca42270115849fc1005211e049146d7236bd1b1c06c8036901bf01194884e161f04014425810a011948b0f4369236386fbc10050da00dab04652212c248c361d0d8c86c406c701b401b5606da0248a1249124e88cb44652252812b624fe169c06200c6d0b5702b7058885a7830ac57f41005124e8dca46e5a36380d9006d206d7812450924884b047d81189129424fe11fe04d80248a273d1b5e86c81b97040146c3837380dd8082744ed026d8115c281a20a2124a15d42bfe0bc48dab436b21b101b16070e06cb817c90ae4107a0802892744652232d115e0459044d01138104e893f43632363836d417890da086d24362036380e1c0dca04eb2273d182e0c2e0be50400449323dd80f8c0faf203d05e2432821864186e09eb0f2904014493a2218110e118a08008926478301e100f10081b449b219c10ce21a160bc4851c428ca2fdc0a2285f246ef21b20388417891b0e8d8f4364a1b100d9006ca06ef837780e22051102f922fdc28d41001124c8cdb06838206d1f0e24da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20631 24726 == neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20631 24726 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 2 1 (by decide))⟩, ⟨(sz.scIncC 3 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 4 2 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩, ⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩, ⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 14 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 106, 113, 121, 125, 128, 145, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b60 b62 b64 b72 b106 b124
