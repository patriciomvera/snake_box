import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 9060786307)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180))) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198828687) (.fork (leaf 120295719893919480815894662) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114910844559503)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 18143619768329) (.fork (leaf 48930482233367) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280490633))) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698373275)) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 117111478853765) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (leaf 98531217785703672605851654)) (.fork (leaf 113812943986823) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629)))) (.fork (.fork (leaf 51132727140365) (leaf 59928820162573)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (leaf 52232238784587) (.fork (leaf 61028331806795) (leaf 44535523139599))) (.fork (leaf 61028331806735) (.fork (leaf 61028197556239) (leaf 61028197523471)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 1712209))) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327135158293)) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 65427317907539) (.fork (leaf 65426781003799) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 1794139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 123710025179345) (.fork (leaf 123709890961617) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))))) (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 149916247450678124873580752)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 151125025727869210456785108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8255332459) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4268551)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4309287) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 4292929)))) (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409)))))) (.fork (.fork (.fork (.fork (leaf 4260177) (leaf 4292945)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4342099)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4325725) (.fork (leaf 4211043) (leaf 4243811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4555175) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473273)))) (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4538823) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4407759) (.fork (leaf 4407763) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4522461)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4489723) (.fork (leaf 4440573) (leaf 4407807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))))) (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854))) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 11677884462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 116562057658446)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2da904de82af4143a17cb0fe5820ac185608d3066982b4c2da60833056582ccc12963ba913d0834a43b4226698418827c274d30c010b1a857ac19360b5b0fcc8216418523c810be085dac13221f6b0f6c8dd226f531f991e408216277531db1049485e3415e21e310afa4b6a670921da10f6a496a617fe0945105482dd443531651059f4faa62c4609231b54c5b8c143a17ab1554c2b4c105532a98bb6876ac2f5608d30569828ac10560a1d0bfe8797241530bff1df885b243d122d2904d8859c43ade23298f4282c8c76912d2991e4832f415aa0d0b05858e12411a60cd305b285994126617cb0ed5831ac4f42176d0fd182ffc2b221651052882cfc2f9e1e75058185c0c143a16e3045685b0c7e9123c98600858d46592156b0af58206c14360c9b060485fc410b20bc104c887b3416d21eb09964c25ac45930c010fc885904178217c10bf882164123608eb0f4d4fd2617fa1f1297a4c2a842c81374985fd8e40414293b4986268ad262eda0acb1d248334c137a0abd0fe58287272930bff1f24826e43b72098e9f24c2ffc3ffe1fa70adc8589a74930ccb05658234c19a616ab05d58b0242ca61da29c24c5db43f460d0b0f858234c2da617cb0ed5826ac58120a63108448e262e5a16e29ec4c568c2da609aa9ac4c75cc4b130cd30f554e6263b860a1c94c4c7f642d3208f3046985eca5d130ab5056a8262c19a60b0a9544c7b6c6513156b1144c2aec46813c898ee682f54691317db1244c7dac3d7623409444c7db418fa097d0ece4fc263f821d949784c7db47de208629384c5db4177a1785056a8342c3e1608d30b6985f2c3b5609ab1604884262ca61da305d18248c4c1316c3050e4e8262c262a0986018767264131613042982852781338f10fb64b0262eda1fa3100485b8c5013094306a18568a40130a530b118768a5fe308d306654dfc616d6157b0ac14efc62eda0b8b0bc58234c19a60d0b0fe582b5473e30abd14f8c26f4143931f1844987d743c053ef1997887674127a0c830bd18224c2c2532f18fb68218c3eba0c030bd185e4c2c2538f18b3e87ef43b3930f18bea883c61a7a16a10faa4bdc618021f6d052185f541a7a16a10b2087d5467621d6a9ab8c91c4199525718b1c8e5c64842157294b8c2b6c42e131718b5087f5242e30c010fb6858d43f820b951d38c237416ba16429938c20d43faa08dd069e8767268e31f6b0bed491c611a615729c38c218c2c6a1f3b055d855b43ada0cc905498eec63d9a1eac95d8c57d4171933b185b58276a47630c430521825743c0535b1954082734106939b184318a9044dc131b194d0825ac3ad6176b0ab582dac3ed60b5b0f9d855ec17f623309658cb60467022ac11b6089f047f8227a10edc8c444562232a112888e60416ea34309198c7db410c6156d0eb687b3417e232310b0982a4c3d261643062182854147a1da50ac14c8c610c616350f7187a243d5934318b0487e8c7a220c2d04d685a242ada1d6d046283314158a16c5060f8258c149a1ecd0ef787e54472232d094e8c7db410c616350f5687b8c152616430621828f4572132d18431856443c222fe10fb682ffc2c860c43065e828f412060ad5068582c2c11a60cd304798262c3e562241152889b842ad61dbb15c88767413060b9d06678200c74a31739051c4a94610c61ee30f498ae442ad60b5b1c28491463c8216409c28c30a414a20a15066782914128a1e390ed7827a42c1d2b9184bd829442b0523918431858d416f61f7b05b5823ac117608db066487ab43d260c29052882854199e0885052287914128a1daf05178583c16460bc305de827a42b460bf91388c5aac762308d306054ac462c120a1f0fdf85a227a231f9517084b4463eda39110431494463b9a23409c88c27f42bfa0c429888c5824170e0d470b444b8462c121fa30431828a42ada1d6d0596829343d9a2ce1139085a24118a16c505c38cb845fc31dfd054989b842ad6096b06008784444821d8b0fc8829443da61641066787dcc3e22178f0b9c833624dc316350f9d833243d5932e18b218fc84197a3dc09670c30042c121fa30431858d43af60b7b0fbd855ac16d608eb04b5822ec11b616110ac88784419921ead061487e4414a21e930b20828543e220a4504a28c1842d120cc50b628583c199e178f0ed782ef47b4130618b0487e8c145a162d129085cd24f43160905ff8247c14fe168891d0c2ab463813da1845c82b5413d21fd912108342a53430c010fd0825842c813ea185b68590c148626a1854987e4c2c252aa18481887026543160911a087b343b9a3981064a877bc117e16889850c7f2c19a6178a9f90c310c120615910f3a49c862c121fa30416828b42c5a2521059a877f470412521840087a2c131608d3066987f4c17160ccb0585831d42f1a0b8d0b6a8288416460c709a10c7dac2d3524218469823ca704316430621832f4120623c09fe0c58242b6e1d770b4449f062c1208ef0bcf85a2267830bc3051748f0610ea3dc1856a8b706171608d3068549706152616129ce0c218c3bf631c186368584a43831dfd06214fb066a822a8116604db062c120be7044b85a22558316090fff85c9c134e16889660c30043ffe1d7b0bbd855ac3ed6096b0bed820d415c216610fb087f1c140e164091a0c28a43ad93d41854a8215450813541843187734550208350eb682db42c860a430eed87e4c15262a418ab5877ec2c2522418ab6875b4165a1dcd055a82dd4730128418b0485db44f0216890bdf879fc143927818bb68307c163e0a1c99c0c58243f9a0bef0b444b6062c12171f04bf85a22730316090f6f85bbc2d1121818b04827bc147e16889b40c58243ede1d9f0b444aa063eda1e7d043e876727903248106004b2061802096b1240ca2042f8216409440c2a8418013081860087db412320d190b208767476030ceb057587eea66030c0105ad855ac12d608511280c7c442c813901843182ffc2ffe22010bbf87dfc19fe081f05df8794c1aa616129100c218c17fe095305a987d4c3bfe0d1f0b3f85bfc2c25) (ReplayFast.packedGroup 6 0x2bf58ebd8590c145238709efac77343ada16bb0f5d826ec16d61f6b047585b6c2fb61f7b10b8820d275eb1f55069e8290a65eb08010b048d99441ea30f50b4485b442ba2090c987ac7cb449a920f585a585d2c11a60cd30ed587aac78c92b75840085db43ffe27b50b5487aa42b5216770efb8309c738a1e3714e285e14177a08b7180282f0c148a0ab705918568c2d561eab04698334c18160bf305fc85e942cf127b58bb687e8c4aca28d519aa832f4137a0abd139a82214148a1e4504a28283c181e158f0b078223c121e168f0f8782c8c17860a1d0be5820ac11a60ad30b5585eac134637358529898624e6b1fff119a8589c3b1e3004919ac7ffc526a0c6711648e9a4726b156b04b54a4d62eda1fff1e1c85f1c2e4e08a704d382e9c10ce0c070f5382874192a17cb04158234c15a61e8b05a582ccc180216090fff8c2542d4e0b750b64828a4185216890f968aa942ad6096b126a8349c5eca1641055087e641222169b055a87dac3bfa177b0b214935617860b3106864a35610c61ec504e28227c3c1e0945050a8ed5616b625190fad4cd563ffe2a550b078223c121e168f0b138763c3e1e0c9518028221470922ff90b2885c3a54ab1f6d043187ffc128a299504618330c2e3e1f5f04bf87bfc18ce15bf064a859443e7e2ff91c2487a142ede30150614855ac14b60d0494cac7ffc738a17c70b938229c134e0ba7060387a9c192a26151c248bfe4612a16a6924ac5dec68421f98944ac23943b453095998a855ac16b61f3b055d8ec524e2b28891ac24ec561852086d1e524cc563b761dfb1444830a410da358505bd87dec16d608eb045d8236c13763ca4930ac7ffc3aca16650f4287614164e0d2717b28ef9440ca156b180ac2d6c3e760abb1bf24bf9651122ee89bf2c269414523ca49df2c58243ffe16a717fc8342c161608d30669824cc196616c90b4487cb412220d3105a449b961802164104b5875ac19d6156b05b582bac19361feb0fdd85d4451120a190fcc4bd96196208e90bf88286c1236156b0475876ec3d362889042c4959611320bbd0bc285a547e4a3e050f208a1926ccb09330f998234c3da616ab0fd58f196614a2c089632c81942ad60b5b1c32c30a4142928658b1a8b294152120659c52830027f4b176d1ad285aac3d5608d3066985f2c2ba60a1d0f3487b026b4b176d0fd188024614a16e3154285eac3d820ad30f34820ac14392aa585ad87cec15763ca591fc82852594b0c010af5855ac714b096b06a885902614b16530f6182e8a7e4b1e1119924bc96178622c505d18594c550a36849992cb094538a252504cf8ff143c5d252593128ff143bde08bf0b5f8e1245ff21651061f49896145e1f2f05578e1245ff2165105974b0962e3e1f5f04bf87bfc7092302597fc859443e7d3fc58b288c014148a33c50bd782c8c758933c59d6282c8c3b5e166f0ab78c71418dd39c584a28f0e2538b1e4518024c71670922ff890e2c234c2f953ec58469824ca5d8b0a730f698222a4d8b38491ffc4eb16192a0bc30ad188b163d560cd30ae98da12698b17ff0fff8309c2e4e08a704d38769c174e0b2706938589c3d9a1dcd0f5382a9c192a0bc305de82c8c709215a30f558334c2ba6174b05d08da142e6215d51122c24d41a193c458bff8253c179e096f0be2822e410d21f2504f485a642f661fb304698334c11e61d730b1c8aa842db135858fb68218c2c860a43054187a0c74113e858bac8e5c43fb1368585d0859a42e621ec09542c274c2ba608d30669876ac3d562c089242c295412460c3d0ad1882163c563f05846985aaa5e0b1f6d04318a2242c860a4305418767418060cdd0b09821643bf629058ab58326a620b258905f94841619a61fb29f02c7ffc184e1727045382a9c134e0ba7043387a9c2d4e27790b13490167812164317848290a600b1e890be48e7e27ff30c9517fcc2dd43f2a0ad493fcc7db410c616431c9c8290a47f308630b1a875b465b2156c92fcc7a4c3d5939f985ff85ffc66f215ff0f7b8247c1abe0a7f057f87dfc131e1651059f88a642ad61dfb1c808e864149a1ecd0ee687afc2fbe27798fca8325416ea270899bcc218c2c6a20790fa988a6474321ecd0ab5825ac76b20a290600859443f221641113c82f042fe122798b0d8786c16d61f6b045d87aec2ef6307994e8855b240f30c010bff858d416fe177f047f85ddc3fde085f0edf82a3c4a72156b0af58206c14360b5b0eed85fc4181216510fc8830a417820a4d0f1f859041322176b067587dac15d60bfb0fdd8e404142a1e250f5887c346b6215df05ba87e542d2a2708929cc25ac647139398b498584c164a0c830501876725c7308630b1487e4c142a16930b094c8e6180222398fc88914278730bff0bff822642d921e89156c85dfc3efe17c90fc888f642ad6096b0edd8a224459123d986008286c74d217f1144482f043f7616410575833aa7db31dfb05fd855ac3ed621191d344ab662f9222d8996cc7a4c776122d98431858d44532156b0edd877ec72023a19052687b343b9a215918ac8ed662bc62d1105bd87dec14520b6b0475822ec137629598f56855b262b3288911e4485663f460bff0aff85b1c172e1ef7048f8357c14fe0aff0f5f85f7c2ca223c9064a82cfc197a1f9505ba8a06415aa15ad068582c2c3e16384904698334c2da60b650499876ac2e9609ab13d085b8c3e5a1ec30b06826343d4522998600858d42bd6081b050d82d6c2fe20c090fc8830a417821ecd04c8859043d62176b0f1287dac6e912d198f6687ac26a330ca11228494662ad61f6b0edd85a6c683121198bdd8a2227c330c0106508c8626c333849056a498662ca616e29d0cc302449121e1a990cc5c442c8122198fc88590278331e71048c82c12683328890fcc8b20410b1281985ff85ffc2bfe16c70f6382e5c2f2e09f7048f82d7c14fe1f7f04c785a5469d125e99c248275273d3156b0fb5825ac3b76169b1774c30043eda1f99042c8346412321d9d05748590259d31fb111944d3a62eda0bff12d4830dc3f0a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2913850d8786c2ad61f6b0efd87aec2ef63ea10eb64a84e18020863046a8cf8c3d8a09c50bf388c0c142a0b5b0fad855ac3ed6096b0f0d8a6846a320c0899f1cf18c6e460c010fb68218c3ba217d1044b8765c18ae098118b182ab46ec6156b0efd8584c5ec61d6d0b5d826ec16d608eb0b6d824ec19f61f7b11b14bd8e174239629bb1c7db415b61e3b0ebd823ec46c72d631c9187a325ac71f6d0b1a8e9c43b2939638fd68f7f41a2d31638fb6858d416da16bb05b585b6c1276168d054682b743b293c6386008218c6e461dd105e88225c3b2e0c570b8b82f0c3e9a0c951c5e82cb42e5a0b6d055d85aec3d7609bb0ab582dac3ed608eb0edd877ec3ff617fb0f0d87dec101216e504f28bc8c5cda08e71afe8584c54461fad18e28345a5e4729230fd14dc8e14521d6d1d91c2aec2ad6096b14d08eb727a4708291d364b48e3f4223fc9a91c2624790623409c91c86f4104529238bd9831cc11a616d30ed5826ac4c4716e31d11c294c17452a238bb687db43f4615930b71876ac2f5608d3056985aac105615a306118348c18a60a1d064182e743b3923c38fff82cb43e9216ad0f5382f0c16461e4d1b328e92451863743156087aec2ad608710fb5876ec189a17db154085e543fa928c39ba1855ac3b763ec1044a8c2f26e871635050d82b6c3bb61ff104d882c8c74920c4d0bca87f5417aa1e7d0f2082e527c870c010b3087d842c8126439e418de0a74870cd305d54a90e17fe1fff0f7b8247c1abe0a7f0fd3875bc5b0617df0570877344f063783866482db24f070abb0f5d855ac3ed6096b0f0d8820a5b070ba105ff88a0c149a1ecd0f5f82c8c709238bd05e1832542b4615d5049a88b1245072f031e41c2aec3d76156b0fb5825ac3c3629a11041cf8642e921ff09781c2ffc16da0b2d0b5687afc66071f4d1c5e48c0e17fe17ff0fff8b6f413420bf11dfe857fc3dee091f06af829fc15fe1f7f0fd38263c3ade1eaf05708a6842fbe096b05de855ac15761d6d04368f7f4167d27fd85ba8dbf277fb217d060087c8447fb1f511ebe4f7f616ea0d4d1b7e4d7f63eda160304c98310c2c860d5d051e876725dfb1f9512f44dbf669fa165304e182e8c135616d30f858b3f62d2a15d49a7ec5db43f46302d0f118348c2dc61dab0bd58234c15a60d0b041585754152a0a1c9ebec300452fa156b04b5827042c81297d8b75879042bc1217d86008218c2ffe1fff0570859843ec21f270ed385e9c18ce164104b585dac19d6156b0fb582bac15761d7b05fd87eec3ada0b6d1540831b44dd92dbd8bc48fcf26b7b0c010fb68aaf43f821e8d10dec7d741aba1642975ec7db4140616430bae82f62557b0c010b1a8208c7e121e8c965ec55ac697b096b125ec9144180138bd85e183254617b20f50b98834327e7b086305ff85ffc2c6a363d0b7f8578c2efe2d1105bd87dec14520b6b0475822ec13761d6d1dd8855b26c7b0bff0bff87ffc47ba1f7f0fd38263c3ade1eaf1d6e829343b9a1ecd0bef87afc177a0c95059182f0c2b461e11116248f762ffe1fff126e877dc2e3e1f5f04bf87bfc19fe0c670ec78ab743b9a3add8be48c8b255bb083f05de859443e7e2cdd86a68d37670922ccc926ec5ffc3ffe3d6d061385c9c114e09a70ed382e9c180e162706938d574154e0bbd1d764d5763b9a2f9d1b2e8aa043b76215d8ab582aec10521d6c9b2ec7db414e208290eb682aec3d7609bb0ab587dac11d61edb0edd877ec2fb61f7b16b64be7618022e1d0ab5825ac3b76097b154089a743ada1ebb0fb58786c2fb61ff10fea820d41842369d8b50859024d3b0c011ce0821b418da331d05bd85dec3ef62cc105b587dac11d60c1b0f0d826ec3fe20b6d061082ab43d61331d8fb68218c148616431f5682a4c2b060b6d069e87aec68e21fd4970ec300410c6081b050d8776c3e760abb0ebd87fc43ada0b6d0436831b453da2a81043e82eec2f760b6b0fb58276c17f61613055687ac43d020c210faa82f5253db08630b1a8590c106a0a93044687ab24ddb25c10b214ebb62f921fff06a68e124698a2ccd0b5387ffc2d92086d0eb682aec3d76156b0fb58786c3fe2206505588c4b43d4d3d6d8be48e9b25adb1fd505218d6145319396d85ba835342d2a0ba11c24857525cdb08b9043482e842b313a6d8bff8fcb4149a322d05bf823fc2eee085f0547825bc195e224d0bff835342bbe20cd0ab5825ac3c9a3aad055f4f6b62c1216691e1682e8412221e9918d6c5a247d8a17b29f56c7db4148616430b418a822755b0c010ac887e4414a21641055887fc43c361f6b0bbd878443e223c449f96c20042eda17ff1ae685aa43d5209a90bbb878dc156e3e2d05de8c8b43b9a1fb69896c2f0c192a32f49f16c564414a217370f9c87c9453112a2d8ab58afd2645b0a291c46488b655021fd49e16c59a42d2a0ba10f4c8f8343d81282d86698574a605b2fcd1016c5a54174215d497e6c7e8c1a161f0b046985b4c3b5609ab0b718b73614a61da29ae6c5ffc631a0b7f047f87fbc10be1dbf0547825bc195e34cd05de8e124599a3ccd8b28878fa599b169517fc4d3362ffe15df11268c332519b1f6b0bdd4c3366fea20cd860087db410c61d7b0ac887e4414a21e111e2287c442c82176b067587dac15d60bfb0fdd8aa04148616431326c580c14061613064187672449b0c010bb6832f42b7a16bd050e87f2c19a60cf313c6855ac12d6223893c6c5ffc3af60a430ac88294412060bcf0f9c8963613d21f250b1c4a6361a7a1f5498c6cfa34197a2ff49f46cbfd4561a2f0d06978291c3dbe16ef0eef8b232791b0c5112284b2361452288d0f668e2363f222a0c9446c5b7c178616c904ca8cbd25e1b1dcd15408ca243b753b0d8ab582aea561b08d517064cc3619a60a0a9186c5a5417422ff913fa8273c2cd21f391886c7b042b323e0d90828574a5c1b1f9105148a8343d9a2b749506c30043ada0abb0f5d855ac3ed6096b0f0d8590417821ff09006c2ab473813ff5849985a225feb2bf51bfac55ac4a7127f58f178c714165d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2afb9bbd8bdec11fa0cf7050f8597c3f7e39c5041b87e142ca231ab069f4bdee14a22fba9bbdc2ffc2cfe38eb0fa9876ec761a329a9ebdc76ec2f76156b0fb582aec17f6390111a0485ee2eda1fa31404858242eda1fa30bff82874152a1e5d0b618570c196a16e3065682a9414a6164906724beee18021f6d0bc487e2455761d9d0edd82eec2ad60b6b064d87c6c3b320aa10f8c8790461012ebb84918768a6d770d5705278eaee3f0a31aa955dc7db410c60a3d0b1e878f43b320c9b0b4d855ac3ed61dfb0ffd87d6c3d7639010614828a4142a156d06298b6ca5a770c010b0485db43f460863104d8e26c59362d5b0edd85eec3f76156b0fb582bac19360b5b055d82fec19d61d991c80878442b220aa11ea98ca6c2c8223410f888294418520a2918ad828542ada0cc50bd287e9410ca0a650f4989b842c260acd0ac987edc3bbe0c9f0f6f87f7c189e359b0b6c855cc3ae608d3066985f2c3b561eab050e85b8c7ab716c305d14b56e3eda0bff0ece8a22414fa17de98adc218c17fe16350edd88d042ad60c9b05ad829ec3af61d990614828a43dd20a150ab682f143d2626e10f0182b342fbe0c4f0f678310c2e7216d90481895c26b370c010fb687b743b3a1dbb0fdd855ac15d60c9b06758766415422450994dc218c3c5a092d0ab64b26e17fe16ff05be82f7a71370bff04fa85bd42fbd209b85ff85ffc3efe0b7d0aef49c6e14a60b929d8dc55cc2d5616d90ab28768a7a3717cb04ca8d7aa6a3716090fd1820b42c5a1dd7045a8b06c13152e1b8b0487e8c118a16c50bc78235c15b23c1b8eb98b06e19a60b0b12d54906e1002176d0f0a824541a2a0ad516e0831d26fd71d8b0f6987dca77d7163915f5c5b8c74860cf291f5c7a2c2b962deb865682ad26bd7176d050e8d3ac2b86344a98f5c9dac2ad6096b17b54bbae3c461da114d58575275d70bff0bff85dfc51121f7e9e75c30dc59d71f851dd54d3ae2eda346b050e4e3ae17fe0c7f1444859fa41d70ad30bd54fdae155a0b2497b5c30042f82221893b5c57ac16b61e891335895aa46d70bff0ec28b5ae4756356b9dd5830da4ad70c010be08e1941802390105fd87dac2ed622189335c30042c6a17c10f6c8264244d715a50b094f1ae1746165310354d1ae614a15c310354e1ae2f96286b84698342c4b55206b8fd18caa44c452fab84d585b4c3e1625aa9dd5ce1244b552bab94d5896aa67571d790bf848eae17fe1ecd136287afa6b572fcd12d5c768459f939ab8ed08275253573acb0fd14c6ae3f2a169516d44faae2ce22f649755c2ba45e9136ab9f95827642ad61d7b04214caae11a63ff49155c7e8c10661e33046987b4c2f961dab0ad58932a41570b6b0f8d4fcae13b2176904218925476570c010fb6825ac3b761641058c876726a571e2505b48c4ac1429292b910c8300262570b5b0fad855ac3ed6096b0b4d8a82c10b12a2b85b48285410b234210fad4b0ae115a0b110b4a82ad2705717650b6c4a0ae2f96082b046982b4c2ae61e7306888ef2e2db20ad90b9c83162479708b90534856625b9708d304194d72e2c1217a110e585a242b62360a90e5c34a44cd13ecb8afa821325d970a09060482ac44e953acb868587c2c11a616d30be5876ac135624cb986585b8a719708b91465c31a42b3130cb8bb68594c3b460ba30691898224e970a710b204ed2e3e7209e904cc4cd2e1a460a1c91a5c59a42d2a1ec096a5c594c13860ba292a5c575413aa0a95042a82872429717e51b294f92e154a16e29725c288c2dc5364b8575833ac4a013a4b845c821a42b31324b8494876c43de13c4b8f9c877a41331344b8f2e87aac19a6162a9425c5f1410d216d89025c56642eda17b30fd98234c19a617cb0b15828743b860a950f2e4d62e10c63ead1cc5c260c2c25298b993887db263170c010ebe8351478160a430b2185c442c820aa10fcc8326c3d36156b0475876ec3bf615fb17844822e3f4617c5045c821a42b3217b30fd98234c19a60af30ed582fcc2f7216e304e1859e2621709c106004842e18020c6105b0859026c1709290f784982e18660cd305f94a82e1802086106b0859027817096b0bb5833ac2ad61f6b057587bec17f61fbb12024bfce15a60a6a9bf9c8fcc476615970b0f821fc576523f38431832f461e60c490f62827142fce1e1f0ac48c8cc65e60ce105708783c177a1eee9979c300451aa089914798285416b625530fad4a3ce148a2dbc9879c218c77661e2d0496834b4192e0c7f0ec48778c16da3233055d85aec3d7609bb14e9855ac16d61f6b047582794128a0b4504b58566c3b761deb0bcd85b6c12760cfb0bed87dec191e0bbd14d08277c54a63df49dd9c2e245767323310594cece5226086291d9cb4cc171235b296d9c7a4c2c2535b386008218c64663f33105987b14138a0baf05228285416b61f5b0ab587dac12d61e1b14d08282418120bc10f388590241671f5115994fcce10c61e2d0f3782db4148a29d29599ce7144c862ad305228fcf25a6709f91f198305c19de0b9f0b2f8c8cc73253e3391a982e24646608af0b57858bc732532338431858d43c8a29d30eb682db4125a2ad30ac482f8c7aa60b5b0bad87d6c2ad60b6b0fb5825ac11761e1b14d087ab42d620a0894e9c300415761ebb0ab587dac12d61e1b14d08854a55a73b230eb682db469a629a11b294d34e10c6096b0bb5855ac3ed60b5b0ebd82fec5a220c6d0b148584c66a71e93050a48d4e18f226529ea9c218c3d8a09c5050a4954e2ad61f6b04b58786c42a70a09060482f04472536539ce28c0124ca70ca30fc48f64a54a70c0112298aa046b621fd51a29c7f046d3924538600858d467260bc10b208b58c132208510646829645d7a082299c9cd6f462c523938650859027b272e930ab3826dc19ee399392498e7144c863b231e91875b25d27209305c488a4c3c3e1e0f1949c338451a9229393218ec8c3ada28931249c338415c22d229449ce7143d1e3d229049c300410c608991a918a84c6e461dd105e8821243c2e1d9705708bc343fe2) (ReplayFast.packedGroup 6 0xbff1e75823446ca5211f85ff82ce472920cb9197785f3c186e341f0542875bc2ce233ee9a0fc2ffc4fde156b050d830242ce21d6f04f48fc3c599927ef8600825ac55de33ef86048786c19a21f6b1b574d7be7ede086292f7c2ffc181216710eb787a146aed3eef847485da4164936ef8add82bac19b53aef8fa98fcba55df0a7112284cbbe2c1217a105c2896ac1a161f0b046985b4c1266163313574fdbe3eb61ebb050a87a4c12d93b6f846d823ac3ef5336f8518827c246df2eab06004f5be18021f6d0431831b42c5239c1050a85a4c10860b3d0ece8560c15d216190b204c9be180208630b1a8302414121fc905388590415620821042c82a6c2d360b6b0fb5822ec3eb61ebb050a897e412d935af9f47859c4181139af8b428872a535f0abb1cf487aea435f176d1e2587ce4479d36af8f5d875b24d5f21cb0b444eabe3afa3ed91d34855ac3b7634190b4d87a6c3ed608eb0bbd857ec48093f2f8b0487e8c3ffe2bcf0416830b42c5a090904d3827d43b7236530eeb896ac1a160b0b04698334c12660b8b0be58262c5f9d322f846087d042b322c2f8bb2827c2685f0801062a831d412421e2104cc8ff3e2eca1ef097e7c56443c220c751ea085cd2579f248f1ae78d5da479f15990f34828725b9f1e25050a4d73e16ca1fa50fff85e143d0a1f851ca48993c769e0b270b138209c7d1e1671060485fc43d9a228f0fe887a9c16160c950b9687b0c6e9f0cd30ba583432769f0c0104fa8a13c3eae095704d28ed54142a1f9110a7855ac709d214f8af58e9a44cd6097d18934993e609e09f514278255c3f2234bd0ab58e9a412fa20c69c27c25ac48a1284f956c8c012609f1fa30fff82c9c2c4e08270b388fa3c451e0d0b04698e1dc3b56166b049385b8c2c4615ad0b8182e4a7d1f0a1b048d855ac11d6096b0edd87a6c5fc9228f8fff830243d9a3ff90f534923e3bfa0c291ef38ec3c461e3e489f87c222c3da60ba1053982662761f1fff1e878589c461f17851abb4f43e3ffe22f711fb8d5dc3aca16650f4287e14164e08270b38830243d9a1ea7064a8ef92441f176d0fd182ffc4b560d0b058587c2c11a60cd30b69876ac3e5609ab0b718200c14ba3a2291fbc286c1236156b0475876ec3d362889042c87e642ed22ef78fb48ecaa6def2af71ad585a545dd52af78fd18318c575522f78fff8789c3ffa17fd11cb8aedc70ee3576987bc342c11a617cb0ed58ddde5c960a1c93bbc286c3c36156b0fb5876ec2ef6288904214d5de3f2a38490b4a82b5252ef0863050c87e641936169b0ab587dac3f360a5b0efd87d6c120a1613050a834943f7138778fff876143d0a1f85069382c9c104e3eab04a889b92576f1fff141b825f451120b830edd82eec2f761fbb0ab582dac3ed60aeb050d8346c19360b5b040382fec19d60a15199b876143d0a1f85069382c9c104e16711f5585fc461020b790ecc4ccde3c820c010fff85904772e3e37053683024709225ab04134f8de180208630fff82a843b3216e9069282de42c2617f106298209c184635aa941bc30043ffe36d70ab585fac14b6097b0be485d4415421f990b4d87dac2ef6084318eb85c144d2d31d78fb68218c2f26093d0ac14db5e18021f6d0fff8206c14360c9b04ad82d6c3af608590fcc8285410860b3d1c2b8955c164e3c570f4287a844cae08270bf88302416f22d1892abc300410c63081048c833a42c820b2513cb875aa4caf176d0fff82c9c70d6334b1ad54f15e180216410f8c882ac3ad538578fb68218c15d208e90ece82c94177627978f718dfc2772f1fff05388c6ac104d23978fff8b45c552e156b04b5876ec511216430bbd87dac2d362ee9134bc2c9c3d0a34dc954bc7e8c3ffe1d7b06218590c51120c7d05dd82dac2af615830ac9831b42dc62aa50ed58209c11a60d0b15238ed9a5a2f0c010fb6828a412a2241714448590c3af6177b0ab587dac12d6169b0b20821643f320ae90f0c87672482f08630edd85eec2ad61f6b05ad82aec3af60bfb050a855b418861e931cc54f79e13ea1db918f34d79e18d225ab17628566253cf26e706004c79e180220e711738590c65ce26e7944487eec3f22364a9973cc01471cd22e78600875ec2ad6096b1273c7e444a0138e796758255c2f0a34dc9073c58d44a72156b1bb3c57ac3c8209909db3c5db43f4636bb0ffe85ff46d512d678fd185bbc3dbe1fdf0f6b8313c3d9e1f850ffe85ff42e7216e313a3876ac11a60cab0b558d19e2f860ba29233c218c17fe17ff0f7b8247c1a3e0d5f053f859fc2dfe1f7f0b2882cfc494e389b16ad85f7c7af61dbb0bdd82b342ad61f6b05ad82aec17f639010614828a4142a156d0f4989b82494f08d505ba8d09c3eda0ca31813855ac3b761dfb0ffd87674147a163d0f1e876642d361f6b0fad87aec6a0d3127840085db417fe17ff1e8385aa4418e0d1f0b3f85bfc3efe08d119e34d09e720217530efd855ac604f1f6d064d821ec3b321e3d0bbe49f1e10c616131ce08314a678f1f6d0431858d43d122abb0ece876ec2f763d7b0ab587dac16b61f3b055d821ec17f639010614828a4142a156d0f4987ab42d9a0acd0bbe4831e18023347164d8811c5ab527478fd1829942ca63bea99a3c30045a8e0b751d234b51e3f1236471d7587eec15d60ceb191c4851e10c616350b498780a6c8f09f51ce28891a748f324718234a91e14aa39aa9923c59441a7d22479423823f4143e165f0fdf8b3ac106d284786008c11e511220478fdd82bac3f220ceb122849e1e10020c010b0485ffc3fc20c11050882d1c118e09f50fa98a22414a216510edd87eec2d0e16470ab582bac3f220c29051482dd416b60abb067585904142a156d0f8882f14165a0a87045a85ce46fd60cd89e83cb4ec11a22a069a83c218c17fe0c2905148285418a61613069287a4c3d5e236b04b64a81e3c222afb060085ffc177e3aeb1ce2876ec2f761fbb0528859442fae156b0fb582bac179e1e3f05ad82fec19d60b750fc8830a472021641050a87c44178a094f0b9c8f06c2db1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x156d059687a4c3f0a7c1115059a0442ed60ceb05218590c3ed60aeb0efe82fec3f76161313fc8320c3c4a1d9d052782e742d2a0d1116d482954143a17cb04158234c15a61e8b0545830d419697c118f2087782b8231fbb1ac25b04610c6163505ad87cec3af60a150f5685a4c2c85681195058ec045111701185ff87ffcc02321a90fd3500462f960a1cbff0c582416ea25ab068587c2c11a616d30499858cc2d120d290fc2899a2e7c3096b0ab5875ec5a223c0abef0c31142c8a0c2eb6f0c7e8c8bc2220f0b298344c174545e18bb687e8c2ffa1ffd12d58c3dc5f9951e1843182ffc3ffe1635227087efc2dfe15e30bd387d4c13ea1db916888c91c16f61f7b051482dac11d608bb04dd875b42ada1ead0f668eaec106d44e18fff9b084110a1de50bf29f1843aea4a6120b096d84e9424661062291d8413ea71a1059351d8617fe71a10eb756d8617fe1fff3eb091984128a0c3704fa8209afac30bff3cb0827d4186e0a450f22875bcc2c21eaebcb0c7ffc104e0a450f2282c9c1a4e616185d08dbf282c30bff0fff9d9843f4e1f750b535d98617fe09f5047a82cfa8cc30bff0fff8589c13ea098ea530c2ffc3ffe0a7f04fa8269a84c331ab2e505f1862c121fa32a5094684185a0a2d0b1682d8c147e0b7527d082514188a1dd70b3787e543f62178d14358332a9f43088f33d09cc843bad67a185ff87ffc2f4225ab068587c2c111608d30b6987b4c17a60b8b0be5822ac2c660a7310d78d0bc17220c750b3a82154110571a185ba8dbdaa3433849335093a84dd4209452b505ba86e6420956a750c2264e64256a19a6e8275acd431fff18d585a9cb942170f0bd09fc8418de084505979c80454fd5ca186229a48418dd4ca1861882bc2e9430b751977552863ffe165104d39348411326b210bd09c2863ffe3849239082c9cfe435321059187ec43de208e527108d72ace433f05049951c863ffe084535008349ad6431fff04139cc863c8a28f2a990c78cc45561ed305298788c2b561da2a690c7ffc134e162704a283114104e0b273490c582416461fb10ed095884735e1ef10b44823949c4309331f828768aac431e33115587b4c2b562008ad10c5a541a22163104b485bc4c4431ec11416830caf8430abb3740826ead8430bff0fff8a4fcf00209a70fd385a9c3ea6086d0fba9ef042f0a39490b139bf04612a0826b7e0c7ffc2d0a158505938349c134a6180bde0c7ffce2820b390af28e52415721eb904938789c9c8275c0b6e0c584c3d0627c6bae0c286c10b61f3b055d875b42ada17c905d087ffc2c6a6ac1041387b342fe21ead0f5387f443c260c9515428344418d21ec0b560c7ffc517e79410f5382c342e1a384922608802418d209ab0acc85b4c18e544c18b0487e8c3ffe208b069387be43f5215990bd987ecc10e60c7304698334c15a616d304998322c2f961dab04c58772c2c561e0b04d59f9042d120c350b718344414aa0c250ffe885eaf2830c950f188344418d2310cb8a0c7ffcac82082720a0c30a4dc817e4185d085a543da96e419552939062ad61e4110325590612e20c290fff858d4910261810b1385e848882156b0af582d6c142a1e250f48531063eda0a43062182574428d444186008218c3ffe16350f6d830ec14761dbb0efd87fec146a0b5104938c2fc164e20650f409ae041a4a6980b5c0c218c142a1f5b046d8336c3ed608eb057582cec13f61f7b0add890143ada156d1c5f9a6062c261e831bdf85d542ae96181a3408285416b608db3740c55ac11d61dbb0efd87dec4e294681869287894d902156b053d875ecdc021e8305218310c12fa2146b640c76ec3bf628891ac285dec3ed620650b4d823a410b14881843187ffc1a4e46010b13914042ad61dbb0efd8a2246b0a0b7b0bbd87dec16d61f6b04758356c2d3608db04dd87e6410b20a150ab687a4caa030b251f778bbda8a03086304ad82d6c15761d7b050a855b43d260b25370087a0ccc016e0184318584c5e0a5601946682feacc031dd90621518063ffe17a11c249a806e4020b5104935c8063e7225ab0b18859a47b5a15990ef487ecc40960cd3069a8574c46957801959f8e4fc3ea609f50edc8d94c1452165104eb828fc72fe170f1f6c8ed5418521f91050a893fc6bff21ff13bf855ac15763bbf0ab6487fe2c6a0d2510df855ac3b763419054d85a6c16d61f6b045d87aec52b124ff97df8e3fe4efe156b04ad82aec74d2156d14f38fdaa4eff1dbb1a0c8a2241536169b05b587dac1ab6177b13fc4e5fe2f42367f0ed282694139e30bf06374d9fe7f7e0b2f193f8a9fe14a209ce993fc5f643e723c7f9c24896ac2c62230d0b348f6b41a6a1de910254fefe3f222fbf8f208eafa6f7f1f23064189f1a777f086305ad8cd4c4dc123bf8fb685c6c3f360a5b0fdc824141a0a1f3d0b8c486fe16b60abb050a855b41a4a26e09d5fc30042c6a164104b5855ac2bd60b5b16e782642717f0aad0be64a2fe2f4230bf9da585ecc18e608d30b69824cc2c6635ca959fc5e143f0a39491c9f827d4509e165104eb4e4fe17fe21a8949fc2ffc3ffe16b505ba8ebbc14fe1fa710ef8205472021dfb05fd855ac3ed60a1b064d85dac2f762bdf1def8d67c3f0a25ef061b4ef7e17fe23de95efc2ffc6bbe23df96ef8d5aa7bbf08e914954b77e475625ee9aefc2ffc2f0a1e8504c78bba43add21df8b0487e8c10c60bff168f8ce7c473e17851ca48263c3d0a1d850fc2875bc3d5e0c3704d28817c3d9a352b0f5f82d3c68be0c95050a8bfe41a4a0d0b05858584c11a60cd30ac9824cc3b56098b0b7185a243ffa2c2a992fc21643f320ce904748c20268bf0b5b1895855ac11d2305f84b58a4aa40bf1dfb05fd855ac3ed60c9b0bb585eec5dd1339f9acf88e7e17fe2d6a9ecfc28545b3f156b05ad4d67e2eda1fa305ff82d943f4a17851ca48263c4a3e0b9d0fc2830dc3d9a1ebf064a8bfe41a161f0b046985b4c2f961dab0b35826ac143a09230f5187b0c2dc6231f8681856b417252d1f85148847c723d251f98f58919a723f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16090fd1834cc3ae6098b046c85a542d8a0ab5041685a22ee530a3f05ba8d46ace53176d3e94826f4143a17cb14158234c12ca63298419878c413e17d299c358d7aaba531f6d0f1e82cf41485752985b58316aaa5315ad0b71594a6100216090bff85a24125209f10560878c43e6a17350ffe832b2bc5316330b69831cc51957629860087db410c61fff0b1a8325c18fe1d890ef18569c13be329b055d85aec3d7609bb0ab582dac3ed608eb04b587b6c3b761deb0b3d85f6c3ef6210b154094cc42c8609910f0187a043f82161d3de4c5f5412ea1f54b5e4c20042c12176d294485ad48d920a810b4085b443da217090f8487a5c3f2e16f10419858cc3c6608d30b6987b4c2f960c730f85856ac133223cb050e87f74b01146c98400858242eda7f890f0a824541a2a0c1d0fb78767c14be175f0b8085bb43bda1ed5068582c2c2e161f0b04458234c19a60ad30b6987b4c126615b30479822ac3b561d7304c582aac3c16163304d5829cc133215991d25915243cb20959065a8c92c2d120d293284515262c120bff2b249a12416220d590b44824a4f8921ef10f8187b242b6209c92c24559262c121fa30ffe82d642dc67c490b44834a413e20a310be18e88af89316090fd1824a42d4a1ef10672856c43d921d932c24c28e4183168498b048336412ca0c250f78901263b621688bfc4c20042c12176d2b44996242d5209a90f5b825dc2b3217b30fd9831cc11a60cd30b69824cc3ae6163327b882c44184a1758b2c4c5db43f466e890688831a42b321fb30669875cc11b20cfd300457a262f7e6008b744c5db43f461efd300455a262eda1fa304a18350cd5115a898f2887f3ad5130c690acc8f62418e55289a144974c42e7d4289bf049c224f1120a730f698222c89120b7510165122618ee5108bc44c20042eda09990f549c422e11308010b0485db43c2a0915068a87dbc3b3e169f0f6a82dd41a160b0b0f858234c19a616d3049982e2c13161633228485a2416220d290b9a99426129209f0a284c582412521ef10f648572418e97109b3589442613de093f051f961c2fc1308010b0485db4150216810b6887b443d2e09170b7882dd410661633046985b4c2f960c730f8582664479609d5041e82872c81308010b0098022f0131f9504ea56026e3e21da30ed58594c11a66af0b004d51c4fee271710b4a82e841a220c690f6a856642f661fb304698334c191615d304c58772c2c566df10f60577c62fba71f0b6f8c58242eda1fa324f8820b42c5a0cb50bfe82954143949f1861a987c2e3e31fa31b9a8768ac3e316090bb687e8c2ffe0a5533b8828742ffa1e5d065a82524b5e30b1306565abc62eda17b3065585aac749623cb04cc82874107a1fdd0f6a8568c192a17c2a278c2ffc3ffe1ea71bf987afa91e348d128f05c3c617fe1fff0b3f8dfcc2b4d7f71844587b4c14e64170a7b8cc92c2d1177718494834a42d1167718bb682e841a220c690f6a8566414aa17b30fd98287411a60cd30bfe8322c2ba6098b0b1587974186a1ec10506832d292e37e7138b8c5f2c11a617b320b8c2e8451957e718bb685a5417420d11063487b542b320a550bd987ecc18e60a1d04698334c2da617fd0ed5875cc135616d905128b022a8e30ba13358591c68f62587122688293ab0e30bff0bff87ffc117266b10f1f85a9c167e0ca90edc87d4ccb6177b1b3189b6c2af6371b10fd159ec63fba0a1ca3d8c5ffce76208b93358905843c7d73b185ff85ffc3ffe094f0f13827d4169d6db1bf18912c29b6316c90f449c8c4f00165b1860085844936259b19a6e8293ad3630b1305d1526c6117261b0b8d8c822c18c66d30b0d8d7ac4dd6234dd0f4f57ac669ba0a76b758c7ffcb66246b10b5399ac616ea7b30a358c2ffc2ffe6b311a6e87cfc3c7e0b3f04e79f4c4cc627e312c58912c413ad74b1913582852a96316c90f449478289631609192589abab16335b30f66830fc70920c950f6a8295418d215990bd9831cc11a616d30be5826ac69d57b31a9188b3f2b6630a5125985acc669ba0d16a598c7ffc69ba16a6a998cb4443eda163511d85f4c69fa238caae98c2dd46bcd6d318bb68e92c411617b306398bc8c14a608d30b698770c2f9609ab050e8288c3b457e31849982ccc11a60ad30bd9820ac435d66318419858cc11a616d30be5831cc435d7231a4689e742a463088b063487b4c14e61598ae18c7db410c6163518f85d0c6c7a24031051487ffc3d0a178505938589c134a6fd11c9a8aa92806379d1043690502bfa34fd11da55bf46f9a20c00a7e8c7e8c2f660c73046985b4c2f961dab04d58c32c2dc61e2316e658f4618526cd0a1e8c2ffc3ffe39010fa982fec3f4e0c370fb585dac534179d1843182ffc2c6a64d12968858a4e5a229a104b5855ac3e760abb0ebd875b42ada1ecd0f568578c636223ab059f5cb463ffe42d0a968c7ffcd9a242d1a26885a9af9a30a610bb085902d9a329a104b5855ac14522aa4b268c275c89a30b75177e5e346148a1e4504a288c0a91a31fff04b89ff84faa24d51044294d44eea216a6a7a8c334c1865775185288273cf6a242610b875ed46517e1f3906378211478fe0b2ea9a8c5944e1424d20a1a8c55ac2dd57d5185ff87ffc3ea66010a6a8dc04414521fff342887b942bca39490edc82ae42b720b850b538249c517e0b2706008218c2c6a1f210be482f842dd61eeb04f5855ac16d61f6b103288efc18b608bb0f5d857043b821ef90eb6855b419260b0d0f565a1463ffe0c2930288c91c2f4d605186008218c3ffe1f210be49fc442ca20b510493906442c4e0be105c28a2fc2dd61eeb04f582c9c2ad60b6b0fb5877ec477e167b0fad87aec2ef60a150ab687a4c3c4a16130f419310283237c210ab693a442ad66090a748c30043eda08630b1a87b6c18760a3b0edd877ec40ca0a351444877046b0a177b0fbd87dac11d6169b046d82e64142a1e930b0987a0c2aea08bd0baa582462dd61e4104f05fc462eda1f6d043187ffc2d4e34bd0ab585bac12b60b5b055d875ec142a) (ReplayFast.packedGroup 6 0xad333c2820cc16660911068887d042f1e7ca8ad22c2ffc2ffe1fff322287fbc123e17270bc7827d43b720d113742962a42c1d64458400858248f0a08991ca49ba14cf0a25ab068587c2c11a616d30499858cc43961f413e5459e161a221e4ea3c2c58243f466a693238830b42c5a0b0905b199e84147d7d858400858242eda16d10f6887a5c3f2e09170b7882dd410661633046985b4c2f961f0b12a597a1673e2176cb742df2142e9e178f06a78793c149e0b750b4a8c6ac2eda09bd055e82874f7b217cabe42c5db43f464139067e877f43ffa17fd28fc82ffc2ffe1fff39828771c18ae0bf7046f857fc11fe08670b9f87d4c13ea0b753fbc832f4eef2164504b4826bae60b0bff0bff87ffc8ff27e0505c382f9c2b6e08ef0ff78247c2e4e1f530f20825a4145e16450f44830a43f223abebf02c7ffc2d2a096937fc968144b560abd2a028269c9d515a058b0487e8c16161f0b066985b4c1316163310e59c5a4105a162d0b9a5501617fe17ff065e82af49d520d47044b875dc2f3e1dbf053f929843ea67778b7fcc5914fbc21f2f1b7b82af49d5147f985ff85ffc3ffe1d7505ba8791c3e7e1e3f0af7858fc1a2e0d3f04f7828fc2d4e0a770f4f82cfc3ea674f90b22825a4165d51f985ff85ffc3ffe7ab939bc875d416ea1e350f2387cfc3c7e15ef0b1f8345c1a7e173f051f85a9c14ee1e9f059f87d4cc9f274f9bbbc832f49b6164f986228591418de0b2f21d4968842c6215b10f60995e443017f798bb687e8c12860d433e745dde62c861d7b0bbd855ac3ed6096b0b4d8a82c6f5173798b4a90ea48af163798ebd85decfaf3156b0fb5825ac3b76169b15058d062caf33ec504e9515e62c12176d0fd1919e4c772082d0b1685cd43d16098b04698334c2f960b0b050e82af44b5546798bb687e8c17fe17ff0fff8790c12860d430ba18771c18ae0bf7046f827fc2bfe08ff04339f3a43ea609f5065e8590c3af6177b0ab587dac12d61dbb0b4d8a82c6832164504d785f142c6216790f6087fcc2da61dd2b1dcc5db43f4679b9046985f2c3b560a1d0b7182af4144635aabcdcc58242eda08330685896ac157a0a1d3174820aafd730bff0fff8281c13ea1ec6bb5cc30043eda1da905d482e62f57316090bb687e8c17fe17ff0fff823142d8a0b8705f3856dc11de1fef050f8247c163e171f0b93827bc13ea1f5305ba85a549a720cbd055e8590c143a1d7b0bbd85f2c2ad61f6b0469825ac3b76169b04e98a82c3d8234190b1885914145d4d398aea8beac16160cd30ae9875cc15561ec10bac878c42c621f651a33504e62c12176d0fd198a64f87208c50b628307c163e09ef056c82dd42ae62e1b0469826f4157a4010be1cc5db43f465e9935ec85bf43dfa0ce3049f82dd4cfb215730eb985dcc3ee608d3066985b4c3da60933061982f2c3b166528b3ecc2b643cca08d8bdecc234c1a167718b5ecc58242eda1fa30b4a98964cbb2082d0b16879fcee520cb504de92fa2cbb31fa3226c9536414c6173f05ba96b64c5b208330619878cc11a60cd30f69859cc3ae615ab1de585594a3315ad98494823942eca519912c49a2a2c5b3160904f8878c4e9b208d3049993dc2e9b317ff11f5553662eda29f135ac513662c1217ff0be5820ac11a60ad304e9855cc3d1615cb0599879cc15161ec10b448ef2c3c624e5905128b7aad6b371590469820cc2ae60d0b0b5587b542baa0b752aac82594705555598f788c92c43021f330f6987eac3b1a71f0b8acc58241266167306458f46c2d1263a9272cc5ffc16ea324b061a830cc19a61d7304c58772c77965b99065a589662c12176d0bff857b4157a772932cc8234c126616730645876ac2d126b9905ba830d464960c3306698574c3ae6098b0ee587b0477960cb50f1896e66144a0cacb5ccc7e8c4b562fab05859c7c419a60a230eb985b8c144a3bcabaccc7dac2ed62a0ab2ccc5db41a1616ab0f6a85f7476361f650ed1546662eda1fa304a18350c13455e998bb687e8c184a4a990b6c82b642e721efd062c95c642ce54a998eb98334c186621cab14cc58242eda1fa3228c8782412126719384c85bf4127e0b750b4a8872cc0321f34b84cd3aa42e7e0b750b4a8872c2c6616d30f859dc663f2a16d4ab8cc234cca3167198bb6827b42bda0abd328c8234c3b56169510e5858cc3c6616d30f6987c2c2b565df10f6a59466106621caa28cd73a4100216090fd195864118a16c50660875a44f0217cb0469820cc2ae64968ab0cc5db43f4617ff200c85bf419c61663049f82dd4a83208d30f458572c3e6a08b5064a832b2a83308010b04824cc2d1216950660824a43e6a09f1300cd3d44131540198b0485db43f4653e90416858b43cfe0a3f3b9482dd4137a08b525f4c2874438a1e8aa9f4c20042c12176d0fd185ffc9d52094306a182d0c14c6173f05ba9eba411a609330b4485a541982092904f8830cc19a6098b0ba58772c156a090d06565eba6100208330b558268c11ca52e98660827c2c5d30ad3059993dc2f9d32fab0ad1573a61002176d04f6857b496d209ef051f9c5a4157a1695066087b542fba7b690469824cc3b56218138f8824a42b5609f10f69878caf6d308330b558a25413e14b698400858243f460b7530b4823142d8a0abd12d582c2c3e160cc1066985b4c3ae6163324b4cb0bc19b171698400939a42c116169840085824157a772912d5939a61a161f0b06608234c2da609330b199f2a2d4d31fa30b878223c3fee160f05b385a3c2b1e0b75068885a549f520abd042a8beac4b5645e117448342c11a61dab38f88288c2dc6091334d853ea62c12176d275490ea4c75217fd050e820ac15a60b3329d4c5b242d1163a9b394976a28753083131108872abb53176d0bff986a4143a09bd17d5896ac78d60b0b0b618334c13161dcb16f5586a62ffe17cb14158234c144a23eaa754c20042c12176d0660875a4143a17cb04158234c15a6083305998872cf95309f1049485a22d95309d705ab8255c1aae0bbd0b9c85e14a8e158a9845c9af22d153))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x160f0b2287844c38a0ad90bc7517d62eda08e50bb297bd4143a17cb0469820cc3c6216f0bf7ac7a94a2695ef58bb685e7418ba1f9d327a8234c11e64cf50517856f42c1e164531bc8290c120615912e7ac28e4d9eb0a510667533d612621679130585bc2c9eb15730ef985aac3eb216790bc7828bc10c609a30ade82c8c2c1e7de10ed785b846a567779102f856942c061612b5bad66d4e56a6374b9bac292c936a1e4ab1badfad486eb160936ba9ead2baeb62750bb65b5d62eda08e504b29a49412660d33059985ccc3e6608d3066982b4c2da61ed3041987a2c3f1615cb0b55821ac15961e4b0b4587eac2de215f53e3a82874c4eb15dd0eee82132f8eb176d043185ffc10ba179d0fce90ed4165a0cad0f0996ed4159a15bd04d182c8c3e1e0a6f0b7083114c6f2205f14d78290c2c261f930ab656ed616da0abb0ab5825ac3b76210b313250ed610021fa33a1a87c4c2dc615ad0bc687d04156a1eb5065a566d62f96082b24dac234c15a6083305999a4943de17eb58400858242eda16a90f5487bb417da77953d5ac7bc4106608d3049994ea2e56b08010bb682ffca66a4b350b5487aa42b521eed05f69de543de208330619858cc11a60cd30b698302c17e60c73059585ef4153208650f32877e4156e0845045b824c414f14b358bb69f4d4952953358bb69e5548aaa7d35beea823b410ba179d0fce984d43de216f1349287fd4126608d305a593f52a26b3301050a584d62c1208330619828cc11a60cd30569824cc3d66090b06458332c3b56166b04c585d2c189669250b4499f54f06a443527ea5d0d617fe17ff0fff9df52886b67150fd15e0d610021fa3062693f542e5a16e30b5282f241a420d550fda89c6a9fab1e3106865df562eea0c35059a59f563f460bff0bff87ffc3b5a0bad0bba830d42dc6172d059a5f7562c12176d0fd182ffc2ffe1fff266a85fd4181a080d0b78820cc18660a3304698334c15a6093306458332c2f961dab04c58312c2d120a1d0aee87774189a1dad05d685dd4186a16e3068982cd299ab176d2faa87bc411ca6925049982ccc11a60ad30b55820ac143a15dd04d15fd563ffa1f12afaac58242eda1fa30419830cc11a60cd304998332c2f961dab0ba585a24143a15dd0eee83134175a16e30b96878c4132a0d0ca2aac2404100179558400858242eda1fa305ff92a542d521ea90ad482c043dda0bed3bca87bc4106616330f198234c2da61ed304998302c12160ccb0ed5831cc165615ab0b4485ef415321f650432877e4156e6f95055187b0c109a1f8d0b7185eb41aa96f95b9ca8588c1345779585ff85d94d24a0933046985ecc12560a990bde5ce563f460bff0419830cc2c6608d3066985b4c3b56174b0635831cc165616e30bde85cb415321e0d045c879943e720931069b87c4c2e6e08b70f12877f43d4a16431db782852952b176d3d8a85774a92a0833046985f2c143a085d0fce92492a92b176d0fd187bc4d24a0933059987ccc11a60ad30f6982d2c10561fab050e821743f3a160d338ac5cb42c4616e2bd8ac5db4d22a1ef104729a49412660d3305998234c19a60ad30b5582b2c1056084d0eee828743f3a09a2b48ac58242eda1fa30419830cc11a60cd304998332c2f961dab0ba585a24109a1f8d0eee82eb4143a16e3042e87e742e5a160cbe0ac58242eda1fa305ff85ffc3ffe081d0f218250c1a860b430ba187d8c11c609c70ee38315c17ee1f1f046f855fc13fe0aed0af68358c2bfe08ff043387d4c19521db904fa9ac943fbe4f250fc29ef14bb4a6a650566826fce9ca5ce52f3290b943de208330f198234c3da6093304798242c199608ab0ad585a24109a51990ed6877243eca706506aa50b962c121db127325739614621f2d31b2827c2e9cb0bff3072875c4b2ca1f2d0f0685d2c19a60d2b0ad085ef2c1cb080125b297594caca6f658400858241266090b066585a24109a1dad0b108355296cb0a310f9682bc4c6cb1e0d06199f59619a6174aaeb2c2004bcca59650fc68332ccacb08d304198350415e159658b04876c43ae2168904998234c169609950486579962c1266652732c5a24126608d331945999664961db104198bfc43f196a65b3d28842ce4cb3d7b11a09899618021f6d055d87aec137616510ab587dac11d61edb0bed87dec445a20f105215c19610020bff0bd88213412aa0d210b9085cfc3e0616392d4459e9612d6176b0ab587dac16b60abb0ebd82fec3ada1643171c8290abb4b0bff2b52820cc2c661e33046985b4c3da60c0b0595856ac2f7a51990ad082994e78a09af042282dbc3f6217f8ab52c2ffca14a158f0bde85914188a092b069582cac135e0b6f04698334c2da60933060582fcc13564d2528cc829942aca17f90eb8879e2a14b15a10f789cf14135e08450fd882dba9e4b0a370ee690c94646630f30ac782614135d6b25846a9f494146e432505de8563a864b0ce11ce25f49612e21f8539125b49617f65c10a692c5824d24a09f10f78830c42b621688ac92cfb14d24b77710b04524963c62090d0ba58334c186621cb0b04878c413e2090d04948caac1695462586a298de4e7c22a0b18c58eabae44b0c0105de8563c978a09af0b2298de4eef20a430f2087684e04a1641062898714918948259aff82852e04b176b067587dac15d60bfb0fdd8d614e58a08631a958580c10a61612bde2c582412520d2934e252f163b4273c58b189971418661e33066987b4c17e615ab0f3c85594134565c58b04827c44396092934e2c23942d12672128cc5471618621688b0e2c30a46a5541c5b1bc9dde414861dfd048185644156a1e750596826b42ada0abb128c87aeae58b0bff0bff87ffcfb0a48c5057f82dfc174e0d4f04fa876e41a226e850b479a316177a58a8a462c2ffc3ffe67450aff8219c2e7e174f0edc82dd49a8a7f78aba2c5a54ee31674585ff87ffcca8a1d7505ba8293c2d4e0b3f0edc935141a226e852c549a9a29a8b0bbd353483444f9096545840085824b48a0bbd2f428e524d4d217cb04159ba1411a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d04ee82f742b221638b09ec5db43f461fed0bb19f052dc7b16090fd1940f4105a0a2d0ecf85efc111e1da10f6f95c74847a623db8ce87cba847b176d049882f0cf1ba1e0d04698232c199617cb0f69975d410160a1d062e825e2a07b69dd05b8875c4cfba4fdd0ed09b7729fbb1da1230e9c572afbb0d01040059f763b426ddd3deec200416820bc325eec25e43be617f3046982b4c12660ab332ee5b77610020c810fa395c74148d65dd8ed8858242d120d113a4e5a776d2ba09310ed096574c3bb176d05ff97374178678dd0469824cc15e669250578830cc19a60bf328ce825e42f720c5d3bae82f742f795cdd849582cac11a616d30499858ccd24a0af0bc6ec5db417fe08330ef9824ac2d560af104bc8239418ba09a30aee85ef2eebb176d05ff820cc186616330f198234c19a616d30f698302c17e60b2b0ad582f0c12f20c5d0bde85774100a0a6504d1565762c020800b4aed49743b42715d869782c3c2c8a3b553bbc98de43bfa0a430f0885644d65a09030492828542e4a0d3925e687b3aa4bb0801046a83404d0ba545d0b478221cc33a705caa2ed43b42c8a7de1055787a1cc339685d86a08200290bb1739061c5c1761002176d0fd1825041682799d0469824cc2f961dab0b359a49415e2581d06198334c3ae6528d0bac85e743ffa1f650432828742dc615dd04ee82eb41725799d8419855cc15e217650bac5c6762c8a50eca8cec2f0c3cf1619d8400858243f46549d0578820cc18661e3304698334c3da6093305798302c3b560cb30ad582504e93a168904528dcd4be39749d8f9682d22a93b08e506329a49412660d3305998234c19a60ad30b558282c3de65f1d85918268c2ff20bc305dc55c7616e21d7122aa9b474e63a7d1d0fd89e872e63b088f0f279c4b43f6246acbe8ec7ec43b62581cb68ed5474111e0887230e55476d23a1db10fd891ab4f43a581cb48eddde4ce5a63790efe85c9414861e110ac88240c1a724bcd0ee785a1c8c3b1db127b65e876100216090ff082044110e0987062299cb4c6f2692d3bbc85c943d4a0a430efe85a1c12064bccac0ec20042c12176d0fd182ffc9eda60ed0efe90bb411a60933047982bcc19161dab0b4485ee42e82091105a087cb416920cb3055985acc19a60ad30b698212c1a5617f30fa58562c14f268ed0686832d4e86a0ab5060787fdc141e1f9d0ada876d4108a1e250bde9fbd417ba1ec3040785b8c154a1e38a176c20043be60b41347687fdc141e22e73c7682694e55978ed84229c3b4181d68eda8769f784e1db0bc304bc543b61852672cb076c590c45ce0b8f0ffb83114eef14f6d8400830042eda1f6d05ff859641a225c6d0efe85e742c861d7b05bd85dec2ad60b6b0fb5825ac3b761deb0b4d85f6c94da08d30ab9824ac2f7a1e4105a087b742c8217590ece82a842d4208510b9c85f54101e16dd0bcc529b62c121635049985a243c820a4904c8571b61002160928368234c1266168905a087cb415b20b490bb985b4c2d65506d8400855cc8519406d8bb682bc410660c3304698334cf35a0bf3062e87e7412f15bad8bb682ffcb35a179d3cd68234c1066092b05789b6b62f7a0c65349282f741a6645ad998682012f35b6ead0bb6566b6a35a0af10bb29b4b4d24951ad8bb6820cc821a08d30fce9bab614960ccb0be5828742bea5d74a356c223c188a166ead56c2c441a520a3129965cab63e221dd9050a82d6c2eb61f5b0ab582dac3ed620650b6d85f6cf15b217117b8562b610c60b7b0fbd82dac11d608bb046d826ec142a0a290ab68c8c43d2639b0b396c5b8476aa0a1504649acb67db20a29061492092a65b1f2d04f882d2418665d2d8669832cada5b0933123883362ea5b0af30f798234c15a608330599958b2d25b088705439c4b6eef23b553096c776470c9412d8479833cc11a60cd30419834ccac5b692504f8598b62c121fa3043182314198a0ac50b628561c3d6e0d0904b1877bc3f0a6a4d0bd887ec43b5e674d31e68583c2dc20c45102f98de4eef23b550521877f412060a510f0885644199e4bcd0bc78580c3bb274b0a5e6c5ce474a23971066c58f3617fe50cd0ade85af44f0217cb0fe58234c19a609d30419855cc3d160b4b0b9585aac2fa60cf30f188265413e208e50bb29233417860a2f35668200ce5996acd8634834442eb172cdb46685e3c3c4a7ef50667878443ffe1ec1064c87f64107217910bda82ed43e6968cd868883362919b09a30ac682432a19b0845051782f0c12621e790ade85af43be621c513c059d363ae25b4d062291632b69b15a10b0798de4eef20a430efe8294412061e110ac88333cca9a0bc32226595362eda4e4d05ee878e411e60cf304698334c3be61e79051794a34c38a178ea726d11343cf21df30469856cc11e608190f1c5a936f91a4d8d3dc6856842c1e63793bbc8290c3bfa09030f0885644c09a444d8517987142f1e528d0669833cc74a26cf4b026c24c43cf21df305f98234c19a608f3061982bc42eca5cf4bdc6c56842c1e16450622828bc3b5e093121c6c2c8cfb1b1e790bfc9b63676221df2a6c6c5db43f3a798d2c46916362b42160ebcc6c2f0c145e15a10bb682ffc2c1e63793bbc8290c3bfa09030f08987142b22178f29468334c19e60d2b0bde82f74f619528d8400875cc851b0b41056c5f2362eda6ff50aee8277417ba430d344696234e819788d8fc98e6c2b11b164519e05a2362d7a0bc30b07828bceef21dfd0f08987142b22178f2d86820cc11a608f33d86c78e4d9e95b0d8f7885bc42eca0c0d066c8d5c4bae9430db50685af42c1e77790efe878448c1a0a2f30e285e3c821a1ef1047285d9413463589066c5043618661e33066987b4c3ae615ab066c87d941345460d849885bc44c161e78b506c5af42c1e16450622828bc3b5e09310bfc85bc45b960c0aba06c5af42c1d540d843182b34b76a0aad39328842c12d6176b0ab587dac15760bfb18e0875b2dfeb176d22fa87bc410660c3304698334c2f961d7313c085e7418ba1f9d267a828bc2b7a) (ReplayFast.packedGroup 6 0x1def04df85afce1c543138b0487e8c9fc60cc5056287dbc183e0b1f2c46998b43f620b230ad189c442ff151138400858243fc20811060882a1c3d0e09870b4385f143e4a4bccbd09c20042c1216d10f68827443ece0ce70b738279c3e4a0b230be282f0cfb1954138b0487e8c105a0c2d051698af48d5a093105e187ec416461e0d0fc68bfc416954fe38bb682ffc87c61fb12ef1984f4e1c60ced04f682abc2f7a09312e6e50f8e2ade0b6f38715778e3f620b2322f182abc135e566334115178e12620bc32c718568c87fa0af0b8f1c20042eda1ea90ad4859dc2e6e0d37045b82adc3f6209310be287c943bf26d8d28ce52b8ec27a09bf3de2826bc16de7023049887ec415e14ce3840094c84b1c609f1057882d0497b958e384729a494ce420ba2b871d598c96c6099f0b2785cbc14de4f430be287ec4f6c6532123b1c58c42de17b63a1ba834a41862406ca5b1dd58c185e0b8f049882f0c2f8a752d3ae185ee43cf175638fd882c8ca93a1ef10419878cc11a61ed305798302c3b5615ab223e8268cbe3a0bc30f928233aacc757dd0400858241a82094105a085d04df4644631b32883d4e04669250578876c43f621689187a830ba88c7164f0b97829bc2b9e17390be285b643f6256210ab99649415e16fa3b9d18593c2e5e0a6f0ae785ce42f8a41bd0fd89a49480d973a3bed1830bc171e17c5343e5f68e3f62549d30ce82bc42aca17a50419878cc11a61ed305798302c2b565f1ca8d1c7db44c9a0862a0d1c30043eda0abb0b5d87aec1376156b05b587dac11d61edb0edd85b6c2fb61f7b0b218290c53160acd10b88c3c299471f6d0fcc82164ba520cdd0ece5e28e110a1fff30519428c3f0a0826a851d5034a1d960a38ee68ceccfa457f23be109cf0ce8465e2333915dc8e3b9a33b3319159c8e92460b7b0bbd82dac3ed616db0b4d85f6cba45632384a287734fa47365d06045748e18021f6d0b1a879042c820b550bea82e542dba0aa10bcc5248ebbfa156b0f20830042c820b5535115788e159a61c2b711c234c19a60833069993492cc471fff062292cd43f620b26b511c7db42c6a0adb0eed875ec2faa1fd50b2182374159a0b94ba11c300411c21e610b205108e159a782385b6880343ad968239b32912c4e04708330f198234c3da61dab0ad58f192df871fff0553937f4f90557c38667856443c224bccbde1da3142c1d5bc38fdb878dcd18a0d36b9e1c25ac2ed60ceb0ab587dac15d61d7b36925370ebd0a7c82bae1c77cc17e608d30669824cc1866562cb4e1c5db42d7a15bd050e5470e184a5aacb0e1c21b43ad941c3ada18568c2d5615ab046987b4c12661e3325e2826bc2c8a08450ac78d72c16dd52c38ab5875eac58716c90f44923c2f98708b932045730e17fe17ff0fff87dfc3b721da6b261c2ffc3ffe09f70edc8289ad1870bff0fff8281c3b721ec6b061df784be8540c385d894c843de15f43850782114181d4f438be5820ac11a60ad3041982ccc89615b438bb687e8cb286094306a187d8cba860cbd3e0a5750e2b4616ab0ad58234c3da609330f19912c2f2870bbd3e415650e2c121fa30fff9480cb506082d0b168798c134e16512f7e5390eac8666313d415590e10020bff3c2185f2c70d608d30bd98342c3d16172b0b559f90419aa544304018c8bc196954438f349260c2eca1598bc21c5db48d0608d30ad98332c2d2a47833f2082e34111609230f698287414e61e69274151e0e1002176d052a828743cd24e830fd9831cc19a616d304c5826ac930608e50ed182e8c3b1a0a5d0b7887d0419694983840085db413e21ef10fa087634196a0a5d0ad153a0e435e1e990acc90a0c18314683bf7e9ea0e3ca21dcead41d380cf9056a8395a482132950708d30b69824cc2c6644b0a141c7ec47f9d7c838bb685a545b520a5520418234c126617cb0ed58287488fa44b10f1987b4c2b566302a041c58242eda08330b558872c64961689059987ccc15a61ed3041587eac143a447d3181cf56c581143038b049240c4396324b0b44824cc1a667e3104698334c2f661db337015240e1066163333188234c2da615b306399b80e18321e98a701c5824bd0a17cb0415966d411a60ad30ed8820cc166626aea901c5844180162038bb687af43b7a0a1cae01c2aecfaf21ebaa601c23943de17403840087e8c2ffe0b7517d59b7844b560d0b058587c2c2d2a08d3066985b4c12661dab04c58772c2c666925223e827c443960ba30f1887d04b5e20ab4a1fec78cc3da615aaaefec76ec3bf63584a6fec7ffc177a1626aafec7db410c6164305218580c14061e830541947f62c2656010ece507f6b1521e4ebf7ec5ecc435d5efd851f82dd4ce8a16590b4a9f3f4197a0bbd2f428223c2f9677790469877f43d160b34be7ec20042eda0bff17d5896ac16161f0b066985b4c13161f2b0b1985cd4166a1f410401827c414ba08e505d153df62c821de121a8825aacefb0c290514828546dde1d6cb5bec5b541a160b0b04698334c1716098b20e2575f63f465e8505e185f2c105608d3056985aac10d617ab223e8268c2c4616e30b969fd52fcfb080104a082d048cfa09570607879146ca5467da19285d5cbd0a16450be5820aceef208d30569877f42ae61e731de5531f6121e4325056b551f6110e43250f03511f66e6a1fa2bc3ec223c864a1dd6b43ec20042c12176d0fd19b8f418221efd3b9e9caf43ae21e4104a082d04877a0c590b39825cc11a616d3045985ccccbb943bd8b9c906f4f37a16430efe85b642ee616d30b5999772f37b16090b1a82dec16d61deb04c882924809141bd8499834cc16661f3304698334c15a61ed30ab9833cc10561fab2f9e85b62e57b080106a09f2f2c57b088f311e87b7af97b08013b9e82bc410660c3304698334c2ce608f30be5876ac3ae60c590b9c97cf41282453cbf9ec280410015f3d8fd187ff47c96793cbb9ec31942eca69250499834cc1666173304698334c15a616d30ab9833cc10560973062c9e4f4aa7b08010688914f6168216d8bc9ec5db42f3a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ab066982b4c15961e4b0afa87e32cf571fb123d5c2f0c126265caadd5c5ca43ffe7f232395826843dc274230b70825ac3ad6176b067585f1c184e172704538269c174e086706038209c2ad60b6b0fb582bac16b60abb053d875ec2af60bfb0fdd8590c1486358b37459468c3d4e1e270fc282334a38674aaa655c2a4c3d5974ab8fb68218cd04666233f95858742b061f930429855b4142a0ac936085fcae10c616350f018851c15260a150b14855b28e571fff3c519068cee46502b31e585c9c134e0867041387a9c129a1fa305ff87ffcfb9663cb0be38309c114e0ba7060385a9c3d4e4b4b38158570c3d8649330f1897374b8560af13492834cc3e663665066987b4c2f7a0acb0fd5960aab8571fa305ff820cce04608d30bde8332c3b56582b8f2a85b8c2b5a0c4cb815c78c4cf95502b85669108c2ad61ddb0ebd8590c1486298b2b009ba2acf971fff32e59932c3d4e0b2305938311440be6e8ab1e5d428c188a55cabee5c7ffc104e4cb32851827e4ab9716452be95972e2eda1fa32e6e9932c124616233d658234c126617cb0ed59a494143a16e3057887a542e5a374f06195eb2e2eda1fa305ff820cc16960af134929638c3e6617bd0f69821743f56238906865932e91960af104729a494ce4209a2a465c20cc3c6608d30f69876ac2b566b4aafa5c5824f0961689362587ccc11a61ed30b5587eacd697447d04d152d2e3ffe09b125799b52ca066164528519ff4ada9708010b0487ffcc186643326599428c164e0d27102f876c4dd161ea72dc59a42ccf16784b22259b12c11a60833045985aac134608e5223e827c43f5609410f699d2743e661688b625c58241266168904ca87cb41a19444b8ac69be2af097160905a587d2c11a60ad3049982acc2d12692504889d272df17090d0f0687a542e5a4932b3c5c570c3d86493336c556e2e2ae21d71051890b92e717176d0fd185f2c3b560a1d0b6185b8adb17176d0fd187ffccd1608d30be5876ac2cd6447d374587a9c2b861ec3050e85b8c1a064d0ab745c218c159a0b6d11d0875b2cd1708010b0487ffc106608b3049585aac891616893492827c41282749d05a487a9c165a0acd05b65122e2eda1fa305ff87ffc1a660b330f998334c15a61ed30565879ac3c961fab223e9c7c43f3a17bd0f2a827749a1616e30f61857d43d4e0b8d0566826b43ad94d0b8fff8564c2b5a0b930b9282a9452ee0926b485c58242eda1fa305ff82f1412ca15650bd29e02c2e26740b0b44824cc1a661f3304698334c3da6092b0b55879ac3f562c090b7182a8c3f3a4872ba05c7ffc184a1e2704d28a8aaf01708010b0487ffc87e609a30b5587aac2b5608d3066987b4c1266174b0f1985a2413e20d490ba083434134a1ea7050a8b67c884543f38b0487e8c124616232cf98234c12661dab0b44858942dc559f3840082ffc3ffe083305a5824ac2d5609f105d185d042f7a1e41246682e7461021ea70fcc8a41488454af3863c940ccc8664cb32179c58243f461db10b18965cc1246162330799fdcc3f8a08250b4485b8c3e661ed30fd5583ce3b8609c324995fdce2c12176d0fd1935cc11a60933057985f2c3b5616890bdc8287488fa16e30f3c82ff4115a17f317f987c4a9ae708010ef9879e412f217b905a09d4b2b2e756733b3982f0cc0e61df30b55879e4134617b9223e883ac3de57673b6599c1caace716090fd182ffc2aca17a50fe2820942d120933069987ccc11a60cd30f69824ac2d561e6b0fd58268ce3e216e30ee1921ce463e17bcb839d0eccaf666073846982bcc3b5617b9223e879e4620a09a2abd9c5db43be616ab04bc879e4134615a3062e85ee42ca67b32a1d9c200417fe17ff0ee18270cf6666f330bdc8234c10661df30f458572c1256172b053c8200c118216c105a0912c4439674d93db4834cc16660cad0bde8334c15a60cb50f2a82b2c3c9609b515d85b2ce2f8a64b2a659c7ffc104e58330fab592ce1a224c3328998770c138649333d9985ee4de6608d30ef9825a414f16f338bb687e8c14960ccb0be5876acca657b338bb687e8c2de61ef304f9857cc19a60ad30b6987b4c159617ab06158352cca6716e3050e857d42b5a1e5505c6524ce2eda3ea90fd1544ce17fe76d30469859cc15e61dab0bdc911f412d21e7905f985fcc19a60ad3069587aac16e609a305d18ef2c124617fd0bde530ce1786683304699db4ac8671fff0b53831bcb0670c4528515a0ce1266692504b492f72a0671fff04fc97f4cffa71fb1041357f4e864a57d3285153f4e2c86298b052155f4e2c12540d26a98299c3fae1e070eeb828dc11ae17570aeb87d5c17861e4d05919cd4c1aae17c52b69821c42e6276d30469824cc3b561689223e82654134630f53eb287aaaeda71df3286955b4e3c2216093a698319414ca08a504d185aac3d5608d30669824cc1966168905989d272e9a7173130698234c3b56447d04d187aac19a60bf32869c25a412f160d38bb682ffc3be6092b0b55825e42b4609a30ab4911f42f7a0bab05ee916b296a70a0b04025cd4e45ce164305219aa4c2ad61dbb0efd9468a9aa761930f0888d0445ce0a4d05289054ce3c6595d3d8991c4cbb266a52a0a9c58243f4608c5066282b143bde0a2f0ed79623412621fb121c65a94e95c60801242985ebc185e0a6f05c785f1496c6093105e19a1f4e04658e30578876c42e8232f4a429c7ec4eb26099f0b2785cbc2b9e0b230be285ce42c626b932b1082bc411ca4e2134925ae4e80da5bad06949a494d6ea41bd04ac9fc4abb27176d0fd1833f4ee257593840092d8c1a827da2a2c9c5db4181617cb050e85c8c8125719385998aaa41439619384318590c14861dfd04819aa4c2ad66893052682db43ada0a933c465aa4e18021f6d064d8776c52e217d517b885f042d420d3d0bcc87d5412721f190aed82bac113568938edd877ec6b1651a328899dc4a812717e904025fc4ed24a09330469855ccaa797713b8f19ec4cb6264713bd0982c5af6275413045f56c4ee6264fe32189876bae627) (ReplayFast.packedGroup 6 0x37f30ee6829343dbe0bbd27bd9b51ebd0e1e4ea6a3d451c169a1edf2a0682534117d7947855d826ec2ad608eb0fbd91deaa28f4f7b33235851e16ea67a1310185f2c11a60d0b2ba25d91e12d652c32f835991e3c9e08b936239691ec5f6540d1085825ac2ad61f3b055d875ecf20e1642b623c7b7c177a5e88ba23de61c3af61f7b0ab5823ac12d609bb2dc385944ff0e2340b023d3d0cd3866822bfc3c29343ea24f7b317d9ee1c189e08b90ad095beaf70f17a12bbd56e1e870e4f7b317d88d04149a6e8732c350e1e134229a1108587b5c2ca2234105269fc1acb0f0d57045c94c1af30f1643052193a1c6fe61ecd37439cc1c5341418785de966c4bd0f08b930045ba1e3d12597aa743d0c1c2ca2528727bd98bec1aae1ed7045c83534e50f0bbd320454a1e13424887344388d041576156b04b5876ec3bf6210b1ac587b5c1a9a6ca8b443cca248ef54887852691c1cbe0e210b0f6b9fc1e177a64d0af83c5dac19d61f6b057582fec3f76457aa383c355c11725307108582b34e60f550704b554c1e3dae0bbd300450c1ea3f609a124838842c12d6540d2a83c55ac3e760abb3c83c218c2c6a1e893eed5241e2e9a4e06b883c5f2c105608d30569820cc1666692506785381e840e677b31615581e9e8669c2b303c218c2c6a0b6d0eb682a4c3d5a39c12903c55ac3e75620799b785a22840f1f6d04319dbec189e1603050193d0cd38670070f9c87b3c1306168328fe5c01e2eda63fb2258820cc2c661e33046985b4c3da61dab0639856ac88fa099938f88802417461fdd39c558fee2eda09330f998234c3da617b30b5587eac133271f11604911f43fba260905d15c7ee1452156ca8fdd3dec2ca262fb0ad085d34aef60c4f3b7dc22e4adf74f4334e1978a464965afb8b04978a418d221cb18d685662c5f70c01334d87a04fe755cfb85ff85ffc3ffe0b7f0bbf87dfc11fe0b470ba382a5c2d2e17770ff78217c3b7e1da705949adec96f54f7b8f8898e6aeef70b4d2d4155deec8e2677ba7a19880a8ef71dbb0efd915eab6f74f7d06005adee2e22439aa5bdc5ffccaf60a8f219285f5c3f0a757b0666935ee3b425a82babdc5ffc8a3615deb2bdc2264d2f5457b8b219468c1485597bbc688d94ad2f717850bff969ec2fae78d11b298268453420ae139e18577c3c7e667b86a682dd4177a2efcad3dc5ffc98f616c90b28878fc2b4217ff245d8577c3c8275daa63dc5ffc134216510f1f85b242ffe7abb245d8577c4216096b0eb585dac19d6156b05b587dac15d61d7b0b2d82fec3f76164305218d62c3bfa51a3048182f3c129e1f390ac8830a42f92174d0b0485ffc1a220c692f4c85a2412660d3304698334c2f661573067982a645096258d0f74982ec195d7abb8bff878fc917615df1085825ac3ad6176b0675855ac16d61f6b0575875ec2af60bfb0fdd8290c6b1631d6a45dc2d349e8662033a50582ee12de08450b825fcee3eda703b369d8590c14860d3d0bc4950343d1208630b1a825d414521f550f6d855ac3e760abb2eed5b4ee18021f6d0431858d43af60b7b0bbd87dec2ad60b6b0fb5823ac3f360a5b0f6d8316c11761e5b0bed826ec2e221fc105e085f04106a1dcd0ae682b342f12165105149d46c185217c90ab6822f42e7a58ad0f569d26c13ca0c93364d5c0ee18027fdb0b2197f6c2ef57fdbb6ed9df6abfb71f6b0bed87f042fa977db86008218c2c6a17110fe085f5417b617db05b587dac11761ebb3eedc28a4bbb74cab0ab65b76e159a34890fea5d76e180208630bff90e6c3d8a09c50ae287714136e0cef040f8587c3e3e15890bf18783c9cb66cdb0566903ac2c825cdb0fea85f6c3ed6177b052185644120640daae6dc5a8418016cdbb0ad8290c12060c010ac89036c2c82096b0ab58776c52e26a2304ba8bdc281b70c010bb685a8418a20851065082a84d4460acf0ab587ce414b6097b0ac18c75c3dba1f0505d782a1413d21f250b1c823cc19e608d3066985ecc3f960a1d0f349a70c2d31615b8600875ecd0b6156b04b58da729cb70c010fb6858d42c861d7b05bd85dec2ad60b6b0fb5825ac3bd6179b0b6d85f6c2c8216a104c887f542faa0bd9056685b741729685b8fb6858d416f67b9b0bbd5816e3af6156b182f5fe6e3eda08632e188224c3eba1e7b0fe187dac15f57b9b85b587dac2db617db0bea823741729639b91739566a873716352acd82dec16d61deb117395a6aab371643052187e44180216350b20825ac2ed60ceb0ab587dac15d615eb05fd87eeca346569b8f4482642cd370c010fb687e442c82096b0eb59cf0c2ad60b6b0ebd9a88c13b63af4b64dc211410f216f8ba4dc5d143f721f04b24dc30043eda17ff0b1a8765c3c3a0b1d0bbf8b44419521d7b05bd85dec3ef616510ab582dac3ed608eb04b587b6c2db617db04dd88d04159a751b0b2082e542d4217d4ba8dc30043d021fc13f355146e18021f6d043187ffc11320b7d360d85a7413fa1d97058e85e9c5a2216e10ebd85deceef2156b0fb58311412d6171b0b4d8bdac2f320aa12e0dc29443e316c1bba0d85e24efd5741b860085ffc3ffe0c9705bb82efc2b4e0ca90b708ca6cec520abb0ab5825ac83460c5112805dfae2ffe1fff2f3582dfc11fe0b47054b85a5c2eee1f770ff78217c3b7e1da70b7082ca42ffe43250beb87e14ced60c450b22825bc195e174d2375587ae2f8a4ce330ee856c4d0665f4b0469857e43be6519ca375c2ffc2ffe0a5105e787c943f620b230b189932cb9ba1dc322c98234c106616ab057882394d24a1da3069985ef419a617e925a9583aed24a4ca0a075c25ac19d6156b05758776c3af61fbb27e959daeeef2165131bc8ed5414861e8906008218c74d23ed9061487e442ad60a1504b587b6c3b7634190b4985904133616130fe082bac1906083b3f35c7d542fa95e6b860087db43ffe606b0ed482ea41702089d0513832a42dc21799064d82a6c2d36099b0ab582dac3ed60aeb0f6d877ec2db61ebb0bbd820ecdd160a4310b89ef22c0d70b892dd5501ae1756)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e090484912c2e9ef2b1116c09c19ac9ef16090fd199edc15120cc50562878241a12096305a69fcf42d2a4f76b7bbc22e4fee14f7784009d1dc11a609330ad98302c191617cb233b979dcfc821f0b044585b4c3da6163304d5829cc435e717704f8833042b324e830fb28baeae2ef08e50bb28768c13320923060c579de3f2a0a55061a8a1043cd249032d3b519de3f620b230bfc569de2ffe4e8323c187ecc18e60cd30b698772c13560cad0ae193edae8ef0801041985ecc1a1616ab0f6a901dc2b320cc13db4876342de140778bb287d943de21d8d0ed153ede2b460ba30ec69300acf6f16090fd1966dc105a0c2d0516858b416121e6305b182d3483fa1659040082804c28e4e43051f516de199a7942bcdbc3144b6f559b785a69f20ad36f0bff0aff82e5c123e0d5f053f82bfcfe6e0b4d33bd9b2dcd66e08d304198342c1002176d0b4a833043cd21ed504f8820f4e3266924b65bc20042eda0bff050085a54c58e2ff90f6a82cfc107a430305ff827a49a6d40b7848890ea2fe6f753705a69acdc11a608330bd999dec100209990bb294ba2d66f09330be59880c17fe62c722588b334cc620b3f269bc79442f9d753785a693d0cc4064fa70f4c5e4de1002176d0fff96f5ceeae16a90f548341c2e0e1e670ab38309c19525a470fdb85e14946e0a4d05a6980da946f50373e1b900dc2cad6237b4928c92cc40d7c37a7bd859443d9a0d37063b859dc11720b750fca82ef4192a1699176282b52a06f4037301bd2c9c2cad40378bd08594418ee0b7505de87a6414e61ed30fca8222c13a95bd7840085db43ffe1e15048a834542f0e08470ff38305c3ede1d9f052f8229c19525a47064f85e14177a41d727ab83334a5ad41d7852694b5c15ae16510f6685a7c133e2ff9068587c2c11a616d30ed5826ac78c952d78b0485e842ca21ed50b4f8342c16161f0b05ba8234c19a616d3049982e2c1316163334929142413e216890f24825242e694f579bf982b5aeeaf16090fff9c55c2fc2088906038581c3e8e09c706549691c148e55570bc29d55c169a5956baabcdfcc3c0d5557852685e14b2ad455785ba9dc62f2af7cc305435655e9ef60a87045c9ca1ae2af1fa30fff9e15c2ec61f6304718771c3f2e0c570433832a4b48e1fdf212b82934c27a17850b288d3742e7d4257a22b82e142f420b4d309e859442e7e0b7525635115e964e0a36bc2bc7ffce0ce17c70fe385c9c134e0ba7050385e143ffe45170f139d91cf28e17290fff9a65c149a6397056687734cfce1ea6b1cbc7ffc154e75970fff87b34b32e0826bacbcf814abfa1e410ebd855ac40c959978bd09e50ad32f1fff19d982db43ada0b2d344b8209c2e9a1f6d0fff9125c8fce1ea726739ba2cd8ce1643052182fec13420a030fb593d0c2f7669c33803876743e72168304935125e3ffe0aa70bd09bf0ad12f1fff04b89945cce2e6e170b5682a9cf1a208290604937f413427430b38bc7ffc3d4e6c170553830049bfa4d172a5882684e8621f4904048228448a14d178fff8791466060d26b28bc7ffc822d45178fff822e4a02e1e29290b829349c2e0827208bdc85c3ffe7ce7370bc85f4d8cd4e17b492823c42ee21f7104999c41c11a669c30bd98a32ae42f1e4d0f535485eb02e1fff2bf39305c104e6c1790be9bb9a982f6925059982b4c105615a134e195e9ab02f1fff2bf39bf9c159a1ea6a80bc7ffcf5ce1ea73df382934dfcf1fff2bf387734cfcd57e78fff9479acfcf082723f3c5684c08d7be78b949079c3c9a1fff30238209c93ce59e70fff829143c8a0b2706939f4c410d217c53c739a70ab3cf1fff30519479a93cf1fff10be9479e154e4dfd2f335079e134266e70ad09bb9e3ffe0827305195b9e3d1278d0b373c7ffc17420aa6bd73dbd9c149a17290fff98b9cd8ce7ce6b173c7ffcb9ce7ce786a682a9ab9cf1fff0ba690d9a99cf1d7b0fbd855ac11d609bb22115e39e2f96082b046982b4c2f6615730f3982a6413d20c5935665bd9e3ffe7d6726fe9a70c154e0acd25b3826842e526c66a5b3c5ca43ffe6c6727a190d9e42fa0826beb3c7ffc8cce5e293e9882c9caf620d2704229b99cbcce172933d29b19c7c8608270f78876c4b5f55e678fff9719adccf1fff056687b34154e7c8304135199e3ffe09a1313382b343d9a0aa70bd08209ac4cf1fff0b949b19cb8cf640905535b19ea0564c67855d87aec1376156b0fb5823ac3b7617db0fbd93f4ae0cf0ca9290182e24c14d40678588822b416915fa7b4e185d349e854fa78bd992a0c18e557a78bb6823942eca69252c71824cc166608d3056985ecc2d56082b0acc826643b46165d33d85569e2eda1fa30419878cc11a61ed30be5876ac2b56447d16a59c7c4174616e305118e622ed4f174d0fd893d0cd386700729908ff3ad54f0ccb371182b2ae54f08630b1a8590c14860a93245387ab4a40e1dfaba53d3d0cc58e1f95310182752f14f0bc3179285cc4448948a7843182db44d421d6cb053d691cbc4e0a4d3b9382e14169a4cc6bb93c5824b64e170905339ec9e2f0a37f2ad93d2c9c2f0a7026a593c58249ef61651191985e1461e637f31599878241a1209ef0bc7828bc134229a11d25825ac2f66156b046982aec12662cb0af13c5db43f4643c7201385e14998e702727bd85944904e0cfd0b7e82b8c127e0d4f1bf982dd43d9a16bf05de832545ff20b0b06698262c1a221f34a413d131cb68d7027846b87f5c3bae7446a013c58242e121f090b0b87a5c14ce1651048b82dd42f0a37f30f6682c5c177a0c950fca8d862878f08010b0485db4170a4cc70bd085944ed8e16d10f6887a5c122e16f105ba820cc2c6608d30b6985f2c3e16620312a55db1e3f467cc7067182b8c127e0b7505de92b1e3f2a62c704ea54b1e3d1608b4b163c342c95061f0abe63d6d1c9ef67bc30bc75331e2dde16170f6f8777ce88d44c7846b93dec2f1e08b90b28827bcfe8e16ef057098beafe8f574718798c8cccd6209a1159955d1e3d9a0bbd0ef79fdc47ff15b47ba239351c3bae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbd371f85e84a8de0a46b71fd88fc13ca0ae5231f96f7c148d463f9540876ec7af6156b056682aec777e71fab11fd9f7c149a7fdf0543900fc55021dbb0ab582d6c14a20c290b4382854bfa209872bd8821143d0d403fbcab8291affbf38493bef92f7c148d4fdf8f889e6daefbf0c012d178939acfbf5bdf05239ef7e7af62a80adefc333470924bdfbb7b859442c8d53df8bff87ffce5be0b7f047f82a5c2eee1fef042f876fc3b4e15a12b6f5677e18021dfb05fd855ac3ed61ddb0bb585eec42162a8111168d14c106956df8ba685ffc9e8669c3380387ce414a20bceb96fc300417fe1fff3b2f87f343e2e0c970abb82ddc17de0b9f0fcf821fc18fe167f0abf875fc2b4e1f5304fa876e465360abb0b5d87aec1376156b05b587dac11d6096b0edd85b6c2fb61f7b34af826842f4209df3b1487c445502515f0b2082b3418a278acb4afd057ca2be777b04ef5457e42162a8126335057e149a5a8304ef82b34c08e0cbebb2fc30043eda0bff0fff93a7c2c2a17150f8a8205c176e08ef057785e7c3cbe095f05af8237c19be0ca70fa9827d43b7215a12fcf82934eef60a9f05669811c2b3d5f9fbdcf82a7c169a5bef31639dbdc2ca21e9ebdcfde67c197a7a6f0acf85d34ed4e66ef27a187ebc125e70070422822e43e72084f298f85b3af33f1dd50eed85f6c2ad61f6b0efd87aec2ef60b6d374587a24e54d4e9f8bc482ffc3ffe551f05548259c2b6e17b70ebb82bdc2dee09f705fb85fdc144e64c30fa9827d42b42709eb24fc58d43e760abb0f5682db2d13f164324538290ae13f76a70ba691f9c2d6e4f4326e1879dcd386087733779c01c196e08b90f9c82114166e1f37298fc78943d4a0a1505ad8336c2ad60aeb0add9108aaa3f0bff0fff9607c15a2156705f38305c112e15970ecb85e5c18ae0a570fe387d4c13ea1db93c9b832f42e9a15a13e419da9ccdde4f430f0b8579c3dce70073e178211411721f390edd8239ca3de0ae6ac0fc2ffc3ffe7aef0be38309c2e4e08a704d382e9c2f4e1fa704338319c3ea615a12fd39afbab7df0b4d33bd5afbe3ffe66ef069397bbc83de1fff3b5385d34164e4f4304229c01c167208b90f9c9f0bc3c4e09270edd947be3c4a1ea51ecf507be3ffe59b7055357bbe3ffe1d75057a90584c9de0aa6b377c5d34982e79cebd77c2ffc89de1d751c4d9298482c209f50bd0857fc172e1ef7048f8357c15fe64ef85a69d29a89df0bff2d378e4043ea61dfb05fd857fc172e1ef7048f8357c14fe0aff0ab587dac3bb6176b36b782934a6de0acd23f387afaa6df0bff0bef85e84177a740310d45b5be17fe656f0bef85e848b6d656f86008842cccde616f0fea820d42d4215950b20585be17fe0cbd0ba6856849e867007052887ce42f9d666f85ff87afcf4df08cd23f3569bec09e726f0ba69b1bae4df086305ff833dc3dee1df7263787edad8df15a139d7531be3b724baf2a37c21f4f85e1dbb05dd8f5ec2ca2156b05b582b34bf5d606f8652876c43b220bc8afd7c2aec3af6157b0514829442ada26e10f7182a4c2b060c42a5d7c76e4955d73af85ff932bc197a4daf0edc857fc172e45aea6d7c2ffc855e613d3357916be123e0d5f053f82bfcac0d49afb7578590418021ebb0fb585f6c3f820834b757c30043d761f6b0bed8c5c2cd5f4aaf0b8f87d7c12fe1eff2b0352abef26e0bdf324d968bc421542af85ff8265c172e08573c9b532be100216093967876e4ae5e16d10f6885c243e1216170f4b8265c10ae16f13e178f5ec159a7023058b55cbe2c124d2f0fb78767c14be165f0faf8327cf85e3d7b05668267ce0463665311b534be3f46412f0f2185d8c3ec608e304ff87f7cf85e3d7b05669a08c137d412fa31785bbc3dbe1ddf2b17829443d9d562f8f9c93d0ce00d462fae178c8e4b45f096b0675855ac15d61d7b0fdd8b444f85f2a813c9b570be3eda086304618330c2e3e097f0f7f85c74cf9e57a7040095f3c3e72663104f8833042b3217b30469824cc896157cf8428820bacf9f0c012bd3879042c821d6b05b587c6c2cb669cf04179e73c2b5e76a70bb793b3c3d4a084504d883412f39f16312ad3827c2d39f17d9331897f442e321ef10bb7826c4160a16e50f8253b3eaf4e1ef12ad39eb3c11725e28bd67c20bc3e9e176f2aa7856bae59f0bff0aff82e5c123e0d5f053f82bfcaf4e774f05ff9fd3c3ade4fa705ff9613c13321e99045c87ce42cd26d4ebfa7c20049fa25321297487a62ee9f4e4f22a787bc413e21fb105ff875bc17fe4f43380382ce411721f390b189b53e169e17cf0f579553e3c4a08453f7a5153e2eda08330f1994c84cc6208d30f69856cc3b5615ab060c87f74e3e14e4f840085db417fe15e905f482c84818617cf2cda87bc43ade0cb9050e858ccab4e16d30f57831cc108a23cb05a787894fde9584f85ff82ce42d721599063482d3ac09f0bff046a85e84c71e0cb90edc857fc172e1ef7048f8357c14fe0aff0be782d34cef677b0b1c7c20042eda0bff268785aa43d5209a90f3387adc12ee08f7067b87bdc2bee1df7058082fb4f26e0cbd0f4c85ecc18e60a73046985b4c3da60bd30499823cc11561dab0b19826ac1116692505a68582410c60bff0fff827c43de276f7192587ec418ee16890bc882adc186208b738f896f0c581220090f128211418461e130f819f43c142a0b5b0ab5877ec3ff66dc0be87c5c943d4a1e390b9b5343e100269b7068085db43f46560f0f218250c1a8617430bb187d8c11c61f9704ff9e4dc197a0b4d20e15583e2eda1fa3377b823f419fa0afd0b7e87bf419c60ae30f4b87bfc19da09ed0b319e4dc197a0b4d31639dbdcfc82165520fb820cc186616330f198234c19a616d30f6982f4c126615b304798262c15560c730ad585a542d9216090fff85e442d1240b70488859a4196a1f2d0be182e8c2b460a650fb282c8c14720c1904cc507de2d2a44b11f629d1daddef08010f0095bdaedef0b753c0455bdec9ee0cbd310185f2c105608d30569820cc16660b4d0b048c92ce9ee) (ReplayFast.packedGroup 6 0x1ef704fb8247c1abe0a7f0b3f82bfc3f4ec981044c90c94186ea2210526b8484110a4d7b05ff85f7c159af8210f5f6448615920a14f090c7e149af60bff0bef82b353441be218514a28842ad6096b5610855b418020cc90fc8830a42c8217c1042c8c4ac15360a1505b5822edd3019a2185148c8e412d6156b4510c2aed2442156cd910c33a411d23b2ac910c30a4777de22185ffa4e0344430bff7a10bbb042fbdfc2185ff85914188a1eaf4410875bb58431ebb0fb585a6c6f51f421846a85b847af6c8217210c8a242ad6096b541088d03f0430bff0b22831143d5e67ab0eb76a086935e0c00e410c55f45ab5882186669c684bd0a17cb04158234c15a608330599876849a49bfc1860087db553820aa90ed485ea42b6e17b70ebb82bdc2fee158105c082274126e64bf0f2b82914168ad3c1043b82ef42ca2396d053b6cf06174227fce9e0c218c2c6a0ae10b28828a455121d6d055d85aec3d76156b05b587dac2df61dfb0ffd877ac2f3617db04c882f642c0616130faa8228c3faa1d8306296a70715821d8f04438563c2d1e0b670b07878dc121e088f1bf9b0e053d827bdf2d2367b06161eeec18666b33035d831f6d05ff87ffd19821e9d04ce8790c2b8e08570efb85c7c3ebe097f0f7f877fc18ceb2c16560c763d158364bf4740bf00365830c0170c0858dc2e9accc1041f85b8416fa3a690ab5825ac145249af0eb6733063f0a4d7ac660c2ffc3ffe9d410be38309c144e172704538329c174e1fa704338301dfa82974105b6875b469a6086d041485a9d1e820aa706a6bbd04dfa20c09149f832f46765ef418fff8209c3f0af740c7a0c23548a35f7418fff82a9c3b425942cba0c7ffc15761ebb04dd855ac3ed608eb04b5876ec2d361f7b14448590c994609a137e89d08c104e0aa70fc283334b285fd418fff8589cc97eb180cea0c28a43ada0abb0b5d87aec2b76156b05b587dac15d6096b0edd877ac2d3617db066da1905ec82ae4104b8b4604c97e1f85049b8221c2d1e0b670b07878dc121e515f0587833343b425b42d720e39042ca28380c720ca74d8701f6418b0a82edc11de179f0f2f859454b021e9ec320c30043edae1815220858542e2a1f150fc38205c176e08ef0bcf8797c11be16d70b2887e1418521e9f050ab510417aa266b054f82164199a0cbd18d575106134216e13bbd82a7b48830c010fb682ffd3f020aa90ed482ea4160e09670adb85edc3aee0af704fb82fdc3cae76b90ecc82df43f0a09a13bbd821db3f031f6d05ff8594454165c030aff85b1c172e1ef7048f8357c15fe0b3f061b99df44cd61d99042c878f4197a1d9d0abe85f7c199a293ec9c0c26842dc25a830bef70e07f8020956c1c0c2aa42b6e17b70ebb82bdc14ee0937325f85e143cae417f057082684ccf60876d2c0c343cc97e17850b6b905fc15c2ce81054f7a60610c6163512fc7260617fe098f68c0ac6072502fc00e8c0c2ffcc97e098ef0c0c338482fda18185708f22383031ebb0fb585f6c2ca21e9f674082a7c15c20bd4e740c2ef459b98e81843182ffc3ffe92810ff18204c178e0a570efb877fc18ce47ff0fa98dc8c149a1ecd0adf832542f0a0bbd161264a06a4060bff0fffab2042fca1f530bcb859fc3f4e43d11b296b20617fe1fff6f80a8c043e8a17e704db8347c2b121f274c408c8cc6fe609850b176620618020a4d0ee687b343dde17853c68879047aa60b5b0ab5825ac53421641065089ed3be030c010fff87f34192e157705f782e7c10fe15a7194d82aec2ad6096b4980829343b9a1ecd04ef832fc192a178505de8e1245ff23c8d0b1f64c06e1e2088514e968c0617fe1fff590085f1c3f8e0c270b938229c134e0ba70fd38219c180e47ff3c9b82354197ade010f66a04041a9a178505d0b2405820254b0e480c22c42d5a0b6d055d855ac2c761df506488c58b820378d13a18604061a9aaa00ff00c58d462161690ef00c7ffc3d4e0c950b26aa8042f0aa00173006d8063c361f6b0f5d9870bcc031fff1f02883d4405a1e413c538349c3c8a1e2516326a8063ffe1e27045c85e14c011b20185c487d4544019201a01f9b51c830da2018bc29ba1b840332330bc28accbf8030bff0fff8595c186e0bd7066b85b5c2c6e0ad7051b8235c14ce1fd70eeb8241c2cce08270f0387d4c8ffe09f5046a9e4dc197a6fff04d0835342f0a800127ff680062eda6abf0fd160006709276f727ef8275adfff0d4d2a5853ffebd0e0d56bbffc7ffc11520ca9041351ffe10c60bff0fff9b7fc186e16370f6b8209c3ea60af52a379691adbff0bff0fff9d3fc2f8e172704d382e9c3f4e0c67060382a9c3ea60af50ee69e4dc42fa7c2f065e876ec2ad61785050d82aec16da1d6d04d6933fc148a1e453c6882c9c1a4e0a4911e1533fe10520c08ba7fc2ffc7136597f0aff877fc3dee091f06af829fc15fe17df0570877344296365305ff82214148a1e453c68875bc3d5e3c83152182db4d38616ad0be5820ac89e208d3056982f0c2d5617ab059187934d695597f8fa9939fcc2fe088513219e342c2ff7e7f20bfc5f2474317e7f857085bbc107e7b26a73fc7734107e17850fa89e9fa8cff162936685e9fe3d1278d118025a9fe142a0a050fbc5c9fe17fe17ff0fff82dfc3efe0cff0ba385a5c2eee1fef040f8217c18be1dbf05df8769c2fae1f293edf85f9472020bfb0fb585e142ed629a12ddf8577c3dea3652addfc2ef41a9a17ff10a5875d419ea35770f1f5f6fe2ffe71bf0f7a833d42bbe1e3f05de85e1459b979bf84b5855ac16b609a5050a5c6feb9f60cbd0bc297afc13426e86af5fc5ffcad7e15df05709ba1aad7f17ff06a68e124edee3cccad5fc22e492e16abf868587c2c11a616d30be5876ac1356447d38f882e8c614a15c31bbb592fe2ffe1fff04b882e14be7e1729385fc2ca43b4d50bf8bff87ffc140e0ca90ba357cfea40608010b048218c17fe17ff0fff94f7c3e02088106408222419120c070b0382c1c3b0e1f8704a382d1c3e8e08c70b638271c2b8e1db90fa9827d4eeae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1583061c8564c57d5bcd18b218290c3bfa09030fcaa228399a309a134088290c12062efd0fca97a1461420a74e268e2b04110d84d1c7a8a2b042d1e1e3704478323c3c1e1767686862346646637f30ec28303ba1a3cf51506882214adcda0d18b288d94c5342096b0ab582aec3af631b10f44919fb9ea3e71161c063d4610020c010bb68226554a216a90f54826a42b52156704db825dc2aee15f721928595c199a1f850b28831ddb2a20cbd1444825f4d0221fbb0575833ac14a21e110ac885cdd72a216450622822dc156e1f2542a88939c1a6d85518b9c85f147d09b95198f58abebb2a34f7b069b878442b22d6510b2283114116e0ab70be287e5416461fb10ffc8302c1416160b04698334c3da6799d0b258272c12623ecaeb28d8de4eef20a430efe8240ccfb215730469823cc14a2485d0b9b6a9461a9ae251762885f9c2fde329366c88335bc4a31fcd064b821fc65365c030442825159e420bd6f628fe144112e17bf0f3f9e1f4864a1f850b28a11449ef61da133a261146197afb20fc28c2e248c4a43256828832f4d022b0512a58b3644146db051e6c887f5ba0a34f7b61c8822142c8a0c4560d0828dc3fae0d570fab85d5c2f8a165104eb82dd43f461f9505918d5dc56925e852ebe85f2c10560c2b046982b4c2da616ab0bd58252c88fa15f504d182e3413865528e1c8d8de4b80616513bbc8290c3bfa090346c8b36463f0a96a0c6c8c28dc3fae0d5704eb82dd43f2af4e148c88ed557642156b0efd828a42ada16ad061482854178a38ff063cb3c43232316090fb687e8c10c609a115058218412d61d6b0bb5833ac2ad60b6b0fb582bac19360b5b053d87c6c2af60bfb0fdd9fcac6b16161d066e82d5c2b060b990b9c8564c10a61f190b6487a24142ad0e105e2831e509221fa5391897a142f96082b046982b4c3d160b330bd585a24585616e2c248c26959e2209a11505875ac16d6165b0abd8564414a217c918eb82d5c2e0a1ee90b1c823cc19e608d306698342c3f965e8504ea73c46100254b13f3e87844d6fa16c1233e79c463f0aaf20d388c7db417fe17ff0fffa4c44153a0ac70b7f85dfc2f4e1f5304faa3d0513420bdec988c300417fe17ff0fff9480d6a220c410b4b85e5c3f8e1f5304faa3d058b421e16da88c5ffd4a22c5a105bfb33034a2317ff0fffa84443eee0c5f0ed3a76842fca39010efd82fec2ad61f6b064d85dac2f769f20d088c2ffc3ffeba110bf28e4043ea61dfb05fd827dc16be0aff0fd385f7c2ad61f6b71108326c2ed617bb64108dea374230bff0fffaa84416beb7a0d508c7ffd98c293a179d0b884471369211857a82a9bc42308010bb687db410c61fff47a0821dc3bbe0aa75ed0832a42ca20adf58b09700cc6f2f1610627a6385e9c20bf554f087ec410de0d1162f082684d0222a0b27a19dde41486e5a104b5875ac19d61dfd0481855ac16d60aeb064d82d6c14f6157b0fdd9fcac6b16161d05ce833743d9e1583050e82e642e7208530491879543dd20a1505e285645dbc208d30419855cc2db20cc104f8904b418ca1638f6f0c24cd3ac26f333492912c410620c332e969019bcbc30c3d10428768b8bc33b555370858d451121dbb0ab587a246ecda9e1fd708ed542b22a6e1065e8a22412fa0c7d18f5876ec17760a511893855ac16d61dfd064d855ec18861d9904818560c3dd2159316b369b86eef20a431bfaaec83f5c3176d04d09a04454164f4339ba9dde412d615f50ab582d6c14f67f2b05ce8287412461e5504268332c159608d30669820cc1a6644b0fa70e5384d022eba13bbc65386468217cd069d85cec2ad608eb0edd87a6c683198e1863cb258410de42f36870832f48f56c360e870c7db410c677790521b968536c22a0b04b5875ac19d6156b05b582bac12b60b5b053d855ec3f767f2b1ac5858742b0608530f4489fe414299b619daaaec8414a2156b0fcd8296c12f61fb918eb85f24134a0d04e1b0d569c8ec6b56130799638dd4c19d618b04824cc14960ccb0b44857d5ab41b5619d24aa9842d5608d304998292cd24a15f50578821343f1a0c310f2a9bd9392c31fb10591bb983e2c329e727bd6c5862c8a0c450697821bc3f620b2377308313c9ef60cbd22f1b1983dcc3e7a10be285db417fec6610b1897374c996406d0ee19b6b38cc35621553085aac11a609333492ba9862c620af0d530c5824e3e21da30fd5901ac11ca1ed30ed682bc43e6651c4c130c5f2c105608d3056985aac2f562d4b16047318618021f6d0fff85c543e2a0aef0fcf8797c123a0ca7054f827d419520b7d3ccf85b842faa0acd05ed85f6c2b3e0b6b0fb5859ec3eb61ebb0bbd8590d1f4216450622824bccf561faec7d0d84b4fe55f7a185be9e67b6f431fa706548e26d0641e7a1849882f0c2f8a61eb2671834a4b55a7bdd30ee7ae865416096b0ab587cecf20df3a18fff8569dfb4209dec9d0c2ffc3ffe0d1f0f9387bbdfb43389b47a06f6861952389b23126768617fe17ff0fff87dfc3b4e15df0f7a9d5ebab431dad0ed885e33cb430bfb3acc8817b8b430bff5cd082bfd9981b9a18fffb0684174eccc0f4d0c7ffcc97e1626e4d0d92fc8cc189a185ff85ffc3ffe16ff0bbfb06842f4da1a18bffb7c8383430ca904faa5a83fd430859591087e63bd431fff0b22831141a4e8821059363a862ffe1fff05bf827d4174d96a18bb687e8c17fe17ff0fffabc842fda08fd067e82bf42dfa0cc70acb82bdc3cbe0aff0f7f82dfc174e1db90fa9a8284199a1651049f82dd531421645062282abc2ade1fb1059187e543b42c32139ba832542bea6aa7042666286b8061f950f088564511430a75051482e2c2ada08d3059694b1b414364bf0b477028617fe17ff0eff87d4c19fddf21b25f82a3b3e432a0b1d758dea35e430ccd6790c7ffc9af608670b2885cfc16ea7f79065e984f38e43156d0b0187ab3f64368112a586ec863eda0863064d829ec10b24ca3066e85eec3ed60bfb3f958580c13b23208e190d8b1c8aad832185ff87ffc2bfe16c70f6382e5c2f2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b062d8786c19f216050bf8781263c0a0c050bf8833e4ea52161adfc4c58d416f6177b05b587dac3bd6169b042c82da4ad35d789c4f885b5b2f13088504a2a9c442dadc789a90182ffc3ffe8bf147f8be4242f8e1fc706138289c2e4e1f2704538269c2b4e0ba70fd38219c18ce0c0747a082a9dca12d5094b849bf45ab12b589865e952c3ab130c010fffa2a251d121d7b0bbd855ac3ed61dbb0f0d85a6c5dd21f99042c82c9c765608e9041085da41a4e0a090f13832142f8a1ecd0f5385b243d125d7d361063a262c860a435344855ac16b60abb5d9069a263b76477b265182a6c2d360b6b0fb5a5d042cf61f5b3f9562a263eda161d6784855ac3b76097b0efdbf2252e82b888fe44c300416f6177b05b587dac18361e1b0b4d87e6410b20ae90674859043d420c090bf887a245a31b8898431858d42c860a432efe9a27c99460c031ac58560c3d9a0a9b0b4d87e4c10a60b6b0fb5855b411761f5b489087ab39e131f6d064d875ec10b20cdd0b2165c263eda086304b5875ac2ed60ceb0ab582dac3ed60aeb05ad82aec14f61d7b0abd82fec3f76288939e19d91c2c860a431ac59fcac2c3a15830fc98214c2ada0a1505648aa93aa131fff73888209bca131fff0442825155e420826fc84c7db410c60bff7804826743c861f4304618330c3fc615c7042b8295c3bee171f0faf825fc3dfe09e30effb60253412083f0b7082df43b9a0acd0b1b856fc3f0abe210b22831142b5e67ab0bb766827ce22163704a2833843d9a15bf064aaf884197afc090ab582aec4dc271fafe04e90243d0a1d850bb7856bd88120cb1047482be418b60b6b0b0d85f242fe1a409d0008c09388130c0104b58296c78321640ec04fd3c42c6ee711041f85b8416fae420f804e0c851e82ce710f6f8291c3f6e16ef0b0b87f7c193e1e1704ef821dc864a89f10f6b63fc62ffe1fff047f833fc168e0a970b4b85ddc3eee1fef042f876fc177e1da72192a27c42fad8bf18bff87ffc2fca39016050877ec17f6156b0fb58326c2ed617bb46f885a5c3eee9f210ed3637c617fe1fff0fa9857fc2d8e0b970bcb87bdc13ee091f06af829fc2cfe1fa72192830dd13e31f855a887c7c618020bff0fff82935bee2d4f15778829043e0e09f70bfb8289c3ea6b4f0d778c2ffc3ffefaf10eff87b1c2f2e0b5f0b3f87e9c864a174d061b7ebc618021f6d0fa9bf3c42e2a1f1506238285c15de1f9f066fa8bc5ef420a9ed178e0bc4169a16d6c178c25151661fcf1a90187ffd59e20c6747a09f39b59e3b4f17a7885d342c6df4f184a2b860369e3ce717f38753c617fe17ff0fff87dfc19fe0b470ba382a5c2d2e17770fbb87fbc10be0c5f0edf82efc3b4e43250bebafdc4720259df66c88577b7ee30b4d4ed077dc62ffeb57147b8a86859ee3727f054763dc63ffeeb710fa9bedc4188e0a17057787e7d16e20ca6fdb8c7ffd158216270643a35c3d6e30bff0eff82d7d93018b71860087db51ae216150b8a87c54176e08ef0bcf8797c1a1e64bf0b6b88d051662088560c0635c715821d8f48b86d5c618020bff0bff87ffc14821f070eb3876dc16ee1f7704fb8289c3ea6c971c598822142dca09e50f44aff0322e3d271456085d9d11a2174d04ab7f9c71e82f3a10f0b821dc864a174d0f6b739c62c121fa3046aaa1c43e8a08c5066282b142d8a0be70f5b856dc3ede0bef060f82c7da4e2432549388333411add271c5608583b24e34325046b87e142ca209ef6a3898de5e2c2178f14239dde414861dfd048182944af85d4718622876bc8cee0c0b05058234c19a61da1068587f2cbd0a76f6d438c20042eda86b10f0a824541a2a0b15060e85e1c3fce0c170bdb833bc3b3e0b9f052f85d7c2e021ded63588226498fa1f850666859442d3e0b755cd885914188a1e2f0bd7a36c42b6208a5049482c8c3b5ad5a10b6587b2c13960ad30b6987b4c13660bb30b05981bc3fd20804c6d8c7ec41646084d066582b2c11a60cd30419834ccc1d63680dcd8d8de4b806f1610fc7afac4eef20a430efe8240d43620b3505969c7eb43631e8b046982e2c2b220a74df58c7e8c197a097d340882b5463d60d0b18938564411a61ffd120d876acaa51c6b1c5608243b0d6308010b04afcc415020ad10f68857443e1209670ef387c5c3d2e1f977f9890c9414ce0ccd0fc285944122e7d8504d0b82c476aaf1610fb387a2414520c290fc88fb64142a35ff1c7f8eafc11d21f954858832f412fa31270bfe87ff492666a82c858cb2f474d1e0b186228279c3f2a0b2335417fcc715820b66df98c30043edaba310554876a417520b070edb875dc16ee0af705fb83474113a0d4d5098824dcc97eb3310f2b7acc610c6163505498780b166316c90f44abb036663dd310fbd823ac137623410f66879dc2f0a0bbd5898774c61946178505dea64c43efa1643052197ac43d0608631c2496afc166e16030b098a8b43bf5d93185d097f4332630c7b0fb587aec46821ecd0f3bac4c6192aa00117fc8594414eda131fd188251419c21d99064d82a6c2d36156b05b587dac11761ebb0bbd88d043d9a16510f44828a460f18631c7d08590bf463e7110f2b6e8c6100216094268822043fc20811060882844191216070ec38251c3e8e09c7626882264864a46252a3e833343f0abed10b22831143d0e098750189a04454164f7b04b585dac19d6156b0fb582bac3af60bfb0fdd8590c14861dfd04818d62ca225a031f6e893dec150e16510b23a0f442ef61f7b0fb5823ac2d360b3b04dd88d0414a216870f9285ce4180217cd0fca87ec416460bf515a4821342bea605b0b2585f0419a61799067987ba43fb183d18b218290c3bfa090305289444bdba30cbd1444859443f761647057582dd419d60a510b43830042eda1f951c2482c8c59d282610fc882b542b5a1641054a87c44143a0a87058185fa42e72274772f06fb463f46165131bc9700de2c21647054382dd599a2bcd11444831f43b760bbb05288c7ac2ad60b6b0b4389e1c1936157b0b9c877f43ffa1d99062187ba41206) (ReplayFast.packedGroup 6 0x3e051540888b43f060d3d0ac162467abd2e6e8f88cc2a9c177aa6a8e88cc7ffc3aea41610fba82bd4154e1f4d064aacba4729216270f44b0864136287e90fd187ffc2d92293f1ad797a14164e17cb041587a143f2a0b23046982b4c465216ab0bd5856b488fa16e30f618268b8433e81906048286c2c361e1b048d88fdc2ad60b6b0fb5823ac12d61dbb04bd859ec3eb61ebb0bbd87a6c51121f997dd482163d0331fff04d09bf442ec2096b0bb5855ac3ed6081b050d87cec15760bfb040487ac52fd279bf059387a148aae3577068588714bd0997e98431ba6041a4a31c104b661fa618021fff0af8822855bd21d75057a82a9c3e9ab2e91ca48589cdfa2096b0ab582d6c3e760abb0f4487f241052f729050a6b7a7dc521eb9125e825ac2ad6b2a8eaf4c857412d595e985ffbfca42bfe16c705cb87bdc123e0d5f053f859fc15fe9f690f5fbc3a5f5d239490b5c85e14169ea6e9577482b842fbe1f4d05de9bddcb57daee99d0cb9ba412d6156b050d82aec99fe1d6cf374cabbc1801a6e98eba8e26c3e9ad2e8fd74c2ffd56521d7520b08e26c3e9a0c9549748263d65d317856974c2ef54e5192e9867087a25fad29ce8e174c30043f3208590f50820842c819ce985ff85b24527e0cbd2f4285f2c105608d3056982d2c166627a1187a87abd91d2091b047587a6c7bbe0858e474c30241052326ef874c2ffc186ed1810fc282334113209b95a88603a617fe1fff0bcbbfca43f8d9f6985ffb09a5fe5215ff0b6382e5c3dee091f06af829fc15fe8b69061bb46043f0a089904dca9c4556520ccd1c4d62da7fcd209b9067090c943aea41611c4d87a25dad2fd6984b5855ac14369d698be483023dad3af2904318286c2c361e1b048d855ac16d61f6b0475877ec1ab61f5b0f5d87a6c2d920a2904b682ab42c260ba5050aa85a4197a0d4d10ef685a63f3208591eef95403fcd30bff04c785e15acd20a1b0f0d855ac3ed61ebb45349e08bacd30c017d348a68414120c09055888e4bf4d3096b0bb5855ac3ed60abb05fdac9a514d3416167408e26b64d30bff30e19ba2c167ece810bef709a610c60bff0fff85f1c184e172704538269c174e1fa704338301d90d2806968d4856e45112ab290fdd82e0c2f060aeb13bb833ade751c8698fff8209dd3421f85044c856e54e22ab290666a484300d3f1a90adca2ea41436161b048d855ac16d608eb04b5877ac3d366fd1042c88fdc1802163573947eea63eda3d6f11b7825b43b3aeb31059e8210b1753b3a979d4dbf455e51b3a984b585dac19d6156b0fb582bac2bd60c9b04ad82d6c17f61fbb0f44858d56b52176105486d6a63eda086305048302410b216b10fe4820a4142a35ef05928584c3ed21d9d06418daabe35308630fffb46a62c4e17857554bb8a5c5521eb90f718789d0d52f6a904b5855ac15760c6d0eb67daa63ffee6a905538f90d5e51e6a9a6fea9aa6deeec6a986a696afb0d530a1b0f0d855ac3ed639c11b577aaa63ffe4161057a82a9c9bfa2cdcd954c57ac1436fe01050478aa610c61fff771482ce43d721e27545482ab42c261dfb05fd855ac3ed60a1b055d85dad5e521d6d04d08f90c10da0aa70b53835349bfa66b0d454c2db4157616bb0f5d855ac16d61f6b04b5877ac3c36fe0157947fca63b7209f5559477ca6d1867eb955947bca6169aa710d794cbb2c1801cf298bff9fae42e8df729f4c0825b36e531f950ed6821c41899e7298be085a434e53a001101671ca63d9a3e04c394c2ffc2ffe1fff0b7f85dfc13ea17a6d594c7db410c60bff0bff87ffddc520c9d054e85a7411fa0c1305098231c158e09970ecb833dc143e165f0fdf85bfc13fe177f0bd387d4c19522d110ebd855ac12d6fe290f47992fc106e29a1610085944149a1dcd117385e1417be0bbd49007f8a6864a8f41041bb9c4417bdee298bff87ffd44520c15285f9c2fc17fe1fff06549dffc2f8e0c270b938229c194e09a70fd38219c18ce0c0774d0a3d04154e0ccd0fc2ae6834453f1f14764a2725dd92c1c968e487d4dd052b4290edb82bbd15821e0eda14c7ffd8852b829050ba20a4194dc4298fff8759d10520a26dc14e2b05fa82176744147a0a616ee1f9f45608323b10530c0162e4b00a41482ce716f648773592e1c029860087db56b9216150b8a87c543f0e081705db823bc2f3e1e5f046f8343d43020a9f0b04a0f25166216c90f668567c2f0a0bbd1c24832546cca0ba10b449f9041a620911052a8fe93079308850522879143f5e092f05deb64c5678216cf0f2887a7b6b93ce714560b49c511a21dcd6f64717261802f1c961c0992fc1a1ece716f649691c408e2a80c4e4e86850391f1c9849b992fc3cadd1c9860087e0410828ac106437072617febec8c0e4c5ffc3eeecf70df64c27ddd6e1dec9843ba2b04161deec98fb687a74133acac0c764c30043eda0bff0bff87ffc1132c7890b0a85c543e2a159d0fc38311c102e0a1705db823bc15de179f0fcf8317c3cbe0b5f046f8337c3b021781048e87c74194e1f534bc4b5e2419c2a181054fa8d24197a8b494c6487ebc3d0a38496ba4b860331931e890b1ab1d2416d21e25180a855ac2b36e18104d28294414521ecd050a829642eb60cdb05b582bac2f3608bb0addb1c8417b1d7498b2887b343d3e3ff90acf71d262c6a09910ef582fac16d608eb0bad85aec197637e4c5a4c24bc3b0a16c970c08c4b43d9a159ed1a4e2cc43d9a0bcd0acf832555c92092f0ec282f0d9c92c94905bd85dec3ef60b6b0fb5823ac163608bb0b4d8236c137608590b74822446fc9c9498b218290de4921dfd048187e6410b21ee90fd4af9242bb2084edf24c5f14bafa248541308d7ab5c93ea496724f19243af6177b0ab587dac2e36169b2e0d87e638c930a43792487e64545a171b049c87c63d493bf890b218290d0492f249854d85a6c16d61f6b0b3d87d6c3d768630c124c7e6410b20a1905b49fe6df0922bf50b38826942ad61651052d825ec63ae0a290682889e46755f849849287cc5c0920a150bad87d6c16d6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94544fc823fc168e0a970bbb87fbc10be1dbf538885f5b13f30bff20b0929855df2389b7f94857fc2d8e0b970f7b8247c1abe0aff5dcc830db5df31fff627c85f1c184e172704538219c180ea711041371be617fe17ff0fffb13e5a9f208d10be38309c2e4e08a704d38769c3f4e08670603b83650db21f75057a8293519f2c869627cb53e43d9ad0f8c67cf93e59342c72961c0753e62ffe80e90b4b793e62ffec8f90fbb713e62ffea599067f7e3e617fed18161c08263c3d9ab2e90f5f723e617fe1fff04fbbfca4144dd0f985ff87ffc113239495594875d50e5241612530879b42cda16b55bbc827dc13ea0a26dbbcc7ffc2c6aff594d1ca3a8413ea17c7061385c9c3e4e08a70ad38219c180e0aa70f538325502f209a137e885d843be2455704b585dac1a16156b0fb58234c2bd60b9b042d82d6c3b360bfb0be597a145dfa1e850ec282c9c1a4e0a91043182494142afe010ad287a9416d21613052c87be411260bd8c0bcc7ffdfeb2e9b90524a51e412d60ceb0ab582bac19361fbb1444821643f321fa94d3c87a143b0a0b27192f8349b34f31f6d0fffbfd64638a5e850be587f2c10560c2b04698334c15a616d30ef982b2c166609f31560b1b64164e17b9192f834656db20d26ca3cc20043ffeff5969dc8c714197a09bd2f4285f2c3f96082b06158234c19a60ad30b698342c169616ab050582b2c166617ab04f99155c5582447d636c82c9c2f723e8f5ddc8349c178609a3249985cb41a820d0cdddcc3005feb21f310492bf4e42fe21e7162dc823a42c81d3b9860087ffdfeb21e850ec282c9c1a4e3e8f0f98824942fe21e710b20823a58b7208590ecc8a2243c0a3d9f0edd716e61536169b05b587dac18b61f5b353f7a6e63ffeff59629cb5ae43d0a0b271f4785b247e5e16712f4285a8c2fe217cb041587f4411a60ad305a582ccc1a1a1f2d156075ae7cd720cbd18e279ae618021fff7fac85b247e5e5e850be587f2c10560c2b04698334c15a616d30ab982d2c2d560a0b0599879cc2f5609f31560911f461ea0d2705dcbf4e419360a9b0b4d87a6c2ad60b6b0fb5823ac3f360a5b0efd8316c2ff61f5b0bbd8246d8e72df390b38826947d5617f1050a859042af20aa1048277ce63f4608630fff82c9c10f20b2304d182b0c3d8608f90b71834958931c73986008218dfeb21fa9047482da42c8273b105388309416223bcb0bf8877f42ef20b7904218264c6411fd39860087ffdfeb208590fcc8c97c11d21ee90593859041646161905fc87c94124dc5398fb687ffdfeb2096b0675855ac15d60c9b0ebd87eec511216c91f97821643f325e850fd485f2c105608d30569855cc16960b330f398ab0461ea0d27067482da43b3a73b1059e8309416223bcb0efe8210b347316090fb682ffc3ffeff590aff85b1c172e1ef7048f8347c1abe0aff0fd385f7c3d7e0ce1064ab276447560cbd2f4285f2c3f96082b06158234c19a60ad30b6982d2c2d560a0b059985eac13e6447d43ec825ac19d6156b05758326c3f7608590fcc87ba42d921689187a87abc1772325f0674875bc3b3a0b230f0c82fe43e4a17cec3eceaf642ad6c3d9048d823ac3d36cbd8d5ecc326d97b308590b0482ffdfeb216c91eef85a2461ea1eaee1ecc582417feff590fcd85b242d1230f50f57bfa8417feff59054d82dac18b63ddf54ec85fc42ce208790eb782be416460ac304d16a767feb2ced8e4ecc2ffdfeb21e850ec2875bc3d5e8ed9192f8326c3d36156b0475825ac123616710bf8b3b661962292ac76cffd64197a359edb6cc7674178616790fb485f14e761c6d98591adca30db30bff0fffbfd65c6b217e5040a8e4043ea6ab290efd82fec2bfe16c705cb87bdc13ee091f068f8357c14fe167f057f85bfc3f4e156b0fb58e26c2dea0a1b064d85dad91b229a106a68282418129e9904c7ad62585d1c8d985ff830dd93421f850666822654e21e0d9ffac830543fcadf5955947fd662ffedb99062f77d6617fe1fff53aca9664195208a9253085f1c184e17270453ac6634eb317ff0fff823fc19fe0b47054b85ddc3fde085f0edf8769d13929da10f9482265a4b1e35985ff85ffc3ffeac5905bf85dfc3efe08ff067f82d1c2e8e0a970b4b85ddc3eee1fef040f8217c18be1dbf0ed39730d13929da155948226419ea1e3f512cb496419c21e897eb487db410c69d69050d8586c3c36091b11fb855ac16d61f6b0475876ec1ab61f5b0bbd87a6c511208590fcc8a4ac7bbe0ae90ece830a4167a0a15042185a4c1649d2598bff85f5c3f0aef28d12cc5ffc110a09450622859142fae096f4410832bb58b3df294074a9665b732cb99044287795565287292530905857f320bff0fff85f1c184e1727045382e9c3f4e0867060382bd4154eff990413b7a859341ff9984b8baa637f330bff7f948e26c2bfe16c705cb87bdc13ee091f068f8357c15febb99061b82515cd32098eddccff085a301db9985ff87ffc16beff29065372e6617fe1fff46cc85f1c184e0a270b9387c9c114e09a70ad382e9c2f4e1fa704338301d0932c868c6ccc2ffdfe5209f7068f85bfdc332b998d2ccc2ffc3ffe1dff7f948319b73330bff0fffa57a42f8e0c270b938229c134eb1998fd38219c180ec868f0ccc2ffc12e2ea997f94877fc13ee0b5f4af467a6618020bff734c82a14130a1d6f0f57879c419621640f34cc2ef57532081555948e5b482c1ba99caf48779514d2ab28f54cc2ffc3ffe17c706138289c2e4e1f2704538329c134e15a705d385e9c3f4e086706338301c3ea68499044287794128aab292330905859d0247fee24cc564c2c2584998fffa7da43d4ed11977148e5242b720ab90f5c85e143c4e1e89448ca0c643c9a0c010fb68218c2c6aa31904b5875ac19d6156b05b582bac14360adb0eed82aec3af6649f0abd87eec101266070f719870c2b823e05154087e0c2b06161d069e82e543ba9a3198fff8f90de23183198fb68218c18120a1b0f0d8246d6c0286a90ab587dac11d61ee30edd825ec3d76177b0fed9981c3c9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa6f402c2ffd4ff20b390ff28205472925cc371ac82264c97eff290b5c857fc3dee091f06af829fc15fe0c3705a7877342fbed7f98bc282ef4fee2c6a8d3fcc2ffdc9f2ab290ebaa1ca59e52c6f9044282f942fcae3590526b57e51392c9a161c09058494c21ecd0ee685ad47c0a389b7f94857fc3dee091f06af82bfdf1f1d5f98bffb13e41132) (ReplayFast.packedGroup 1 0xbff0fffa9fe416721fe5040a8e524b986e359044c992fdd00a0c270b938229c134e0ba70fd38219c104e1eb90ee68789daff2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 8] (by decide)), ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 6] (by decide)), ⟨(m.upC 2 0 [3, 0, 34] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 15, 3] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 15, 45] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [40, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 46] (by decide)), ⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [39, 54, 6] (by decide)), ⟨(m.upC 38 0 [36, 54, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [40, 46, 58] (by decide)), ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 52] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [58, 57, 51] (by decide)), ⟨(m.upC 59 0 [57, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩, ⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.conC 2 (by decide)), ⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 13 0 3 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨(m.bitC 18 0 3 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 37 0 3 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 39 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 40 0 4 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 42 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 4 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩, ⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩, ⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩, ⟨(m.bitC 60 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 61 0 2 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩, ⟨(m.bitC 5 1 3 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 4 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 3 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 0 22 0 (by decide))⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 121, 141, 143, 155, 159, 193, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 5 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 141 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 159 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h141 : (2 ^ 141 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h159 : (2 ^ 159 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h5, h65, h77, h87, h121, h141, h143, h155, h159, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b2 b32 b38 b43 b60 b70 b71 b77 b79 b96 b107
