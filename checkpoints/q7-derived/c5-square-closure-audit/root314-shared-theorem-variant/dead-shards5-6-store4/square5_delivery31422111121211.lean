import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (C5FormatShared.subsetCount cube w f List.nodup_range)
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 18143082815497)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 101715094462601)))) (.fork (.fork (leaf 101715094446217) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 31338833174565) (leaf 22542605918217))) (.fork (leaf 31338833158153) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 1417261))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 131403519221903)))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 106114751783085)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 99517816152213) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 48933166964745))) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 99135164195684672269221896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 128107132035209))) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 51132727140365)))) (.fork (.fork (leaf 59928820162573) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 52232104501263))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532717199) (leaf 131406606491847)))) (.fork (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 1712209))))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535388905489)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 132506252353743)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672078421)))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 64327403610133) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 135804653084887) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426865737))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364353055))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 141303419363537))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419347153) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 66528306045013) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025727869210456654004) (leaf 151124878140404171691163828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511223) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 70926621139033) (leaf 66528440164409))) (.fork (leaf 66528305946681) (.fork (leaf 70926621024345) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255266907) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607277)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4325725) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4292993))) (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4473225)))))) (.fork (.fork (.fork (.fork (leaf 4505993) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4538831)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4473321) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543863340) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 117659824472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cf19bb88b3c62d3634f1854d893c641c238f184588a3c63e6230f185d7883c63a823f718bb48bdc616820a809bb8c20044ee30cf11db8c565456e31f7b19b8c761c46e30a471eb8c7ab45ae309ad1ab8c20a44ae30b4d1cb8c273452e30a2518b8c5ed442e309f91f38c29245ce3174105684d9c611e2267186788e9c63b5a2a718fb18c9c64a6222718b4d8f1c617b62c718fbd8d1c6148e24718be38e1c6114e28719b308c1c63d5a207184d68fec62a9a2fb18ae68dec6171227b18bc48eec63d9a2bb18aa48cec6169223b185128f6c61a0a2db184198d6c6466225b185498e6c6188629b18f218c6c62d2e21b1865b8fac62fde2eb18bdf8dac617fe26b1846c8eac63f722ab184c88cac616e622b18fb98f2c62d662cb18ed98d2c63fe624b186858e2c6131628b18f048c2c62b9220b18b0c8fcc614622f3185d48dcc63ae22731856d8ecc619362b318e978ccc614f616389198c76b47a631f631698c7ef46a63087d0ac1494c619e239318ed68a4c63ec63131854d884c62db63e318f7d8b8c62ff636318ea3898c641c23a3199a08a8c63ee2323192e8888c65fa23c318f0e8b0c63f7a3431843e890c63e26383184498a0c62b06303185c4880c63b8e3fd18f8d8576a5fa30cf11be8c7d8c4fa30b131de8c5c4c57a30a1319e8cfb4447a30b891ee8c26b45ba315db1ae8c7c6c108d25d186008e7462b2a29d18ae88c7463da221d18432893427da30c011768c33c46da315951368c552475a30b891568c576c65a31f1b1168c261c79a309cd1668c75d469a30bd11268cb5443e2938d186008a346412230d19aa8883462d363f51854d8bd462db637518bfd89d4641c23b5199a08ad462d2a3351854a88d463ee23d518fe08b54617421d409aa8c23c44aa30cf11ca8c76b452a31f6318a8c2f6c42a31f7b1f28c291c5ca317c71b28cd9844ca31ead1d28c26b454a31d831928c2e0c44a3154d1e28c573458a30b4d1a28c21f448a316fd1c28c59f450a32b211828c2e2440a316971fc8c32dc5f2317ef1bc8c5efc4f2317891dc8c2d245723154919c8c236447230a251ec8c26445b230d051ac8c2dcc4b2317731cc8c5acc532309b318c8c7fcc43230d0b1f48c7cac5d230b2b1b48c78244d2315c91d48c28c455233a611948c75c4452308b51e48c7b6c59230a351a48c235449231e9b1c48c3194512308a51848c7fec2e29209184008fc4611e22f1186788dc463b5a27118fb18ec4619122b1185448cc463e9223119af08f4463d5a2d1184d68d4462f92251184148e4462c5a291190708c4462d3621118fbd8f8462f8e2e1184538d846144a26118ec18e8463ca62a11843e8c8464742221185498f046116a2c118b4b8d046196e24118bf78e0463f3e28118bdf8c0462b22201185b98ff862ee62fe18b598df86136627e185598ef863fe62be184858cf86165623e18f048f7867ec22de198f082a026bc30a4712f0c9d8473c3169b14f0c7cc441c131e184008878619e23ee18be48bb86105236e1907089b862d363ae18fbd8ab86148e32e18be388b86144a3ce184d68b386170634e184fc89386169a38e18b3e8a386149230e18fa08235241c30a9b1f304fd8614422f6193b08dd8642c21eac93b0c300476c3084715b0c291c66c31f1b11b0c5a6c7ac3171b16b0c5b6c6ac317fb12b0ccd0472c31d4114b0c7dc462c31fc10b4a48586105a173e9f30c5b6c5cc333410bb84d98619e226619dd087d8a74c30cf11530c76b464c31f631130c7dec78c30a471630c5f1c68c308a71230c26b470c31d831430c2e0c60c30a531030c21f47f4317d317d0c8e846f4333a113d0cac8477430cf915d0c2be4144933a1850182b7a47430cf11ed0c7d8c5b430c891ad0c28b44b430adf05494e6863ee629a18ed9830aa63430cf110d0c7d8c7d430bdb1750c7dec6d4308a71350c2e2475430a931550c281465430985051248a8610023ca18bff8b286131e34a18ecf82a02494308011c50c22a451430a0f05404c2862ec620a1845a8fc863aaa2f2185aa8dc863faa27218ec98ec863b9a08129590c33c466431f631190c2f6c7a430a471690c5f1c6a4308a71290c2e2472431ead1490c26b462431d831090c7b347c4317d305494b8863b5a36218b9e89886197a1e1c9d10c33c454433b410fb14c88611e222218b9e8f086197a2c2197e08d0866042242195e08e0863fee282185078ef02604308f11010c239c7f831ee71de04bf0611e237c18bab89f0615ae3bc19b6087822578308f119e0c33c447831dad1ee0c7d8c5b832ec11ae0c78244b8336c11ce0c589453830c6f18e0c5c7c43831e9f1f60c7e7c4e812ec184378e3026d8308011360c7fcc75830c0b1560c5acc65831db31160c5a2c798315b31660c586469830a191260c32a4150138c186788a3063b5a30c18fb1883063af23f418bb78bd062dde37418bf789d063c3a3b4184a38ad0652821d4699a0c300446830b611ea0c5d843a812d4186788d5063ec625418b8d8e506153629418f8d8c5062d36214184238f90617b62e4184538d9063d5a264184d68e906185a2a4185168c906152622418f6682e22788308011620c7ffc6883088f1220c327c1501384186008a1063b5a3041854a881062d2a3f8184728be0619ca3781934089e062d363b81854d8ae063a8e33818ea088e063f4a1e1c9ec0c30045b0328811ac0c2a544b0316951cc0c33945303268118c0c5a6c43030a9b1f40c5b6c5d031d411b40c7f043ee126818fb18ea06148e2a818be38ca06114e22818f568f206135a2c8186168d2063c6a248185498e20614a616829440c33c461030bfb1040c5fec7e031ffb1780c7c6c6e03169b1380c7a6c760315db1580c291c66031edb1180c7ab47a0309ad1680c7dc46a030a2d1280c5524171139018f048a406150231018605884063b6615b29f00c23c45c0317ff1b00c57bc4c0315bf0f044e80619662a018ec18c806135a22018fe38f0063d3616469600c2004680308f11200c2acc70031ff31400c2a0460031faf1000c2c7c3c11) (ReplayFast.packedGroup 6 0x1fcd11bcc5f4c7af32e7916bccb8846af3094712bcc5d1c72f31f1b14bcc566c62f30cdb10bcc266c7cf333410fb84b9e6180236798ed6899e62b2a3a798b418a9e615fa32798676889e6173a3c799bdc8b1e6668234798650891e62e363879844d8a1e63e363079864d881e617f63fb98afd8bee62dca17149bdcc7dc44f7316951ddcc7b6c57731e9b0ffd4cee619e223b98ed68f6e63ec62db98aca8d6e641c225b98b4d8e6e617b629b985238c6e62b8e21b98be38fae6114e2eb98f568dae6135a26b98aa68eae617122ab98aa48cae63d9a22b98eb88f2e615262cb9866d8d2e63db624b98be98e2e63e3628b98f4d8c2e62e3620b984a38fce63ff62f3999a08dce65c4227398b4a8ece62d062b3985ce82bf266730c01119cc2a6c7a7316db169cc5fec6a731d47129cccd0472732e2115a84a4e65bd2313984dc884e614f23e398f3c8b8e63e8a36398b62898e6179e3a39846c8a8e6132232398fb9888e63b663c3984c58b0e63c5e34398ae7890e63a5e383986008a0e619e230398fb1880e62b2a3fd98b488bf664c3237d98f5689f66135a3bd98aa68af6662b233d9848488f662f923dd98fe48b7662c5a35d991ac897662d3639d98b2d8a766117631d98f5d887663b763ed98be38bb66114e36d9854989b6614a63ad985c18ab663fba32d9971088b662c323cd9850c8b366128e34d98ba389366175238d985b48a3663e3630d98acd883662cb23f59866d8bd66133637598a8c89d6666823b598bcc8ad662ae233598ae08584246b30c011eacc2a6c5ab30b5b1aacc5fec4ab31d471caccf86452b333411c2c4c5661802215986788f9667f322e59998c8d9662a92265984b88e96617122a598aed8c96617b622598f8d8f1662d362c598aad8d16617f624598ea38e1665c4228598b4a8c1663aea20598fe0830c27f330cf117ccc59c46f331e7113cccf6647733169b15ccc2f6c67330b8911ccc7b345b313d9998cc830025b330c011accccc644b331e711ccccaa645333169b18ccc236c433317fb1f4cc751c5d332e211b4cc2a544d330ba11d4cc2bd43b612a9986008ca663ec622998edd8f266114e2c9995908d266152624998fee8e2665c4228998fe68c2662fa62099850c8fc662a8e2f1985b48dc66193627198fad8ec663b622b198f508756266333e19118cc5a6c7a332b21168ccb8846a330947128cc5d1c72331f1b148cc566c62330cdb108cc266c6c313e19854d8b8662db6361999a0855c24c331dad1d0cc211c54330a47190cc591c44331f1b1e0cc5a6c58331e9b1a0cc5c6c483309471c0cc5fec50331fc7180cccd04403323311ff4cb8845fd31d831bf4c2e0c4fd316951df4c2a5457d315dd19f4c2e74741123e9861e8f7a63c7a08ec96f4c30046bd30cf112f4c76b473d31f6314f4cb22463d3162510f4c74947dd30b251774c7c946dd316e71374c335c75d3086f1574c29bc65d31f1f1174c227c79d3099f1674c567c69d3085f1274c317c71d31d811474c7bb461d308d91074c26447ed30b7317b4c5dcc6ed31f7313b4c23cc76d316b315b4c26cc66d31db311b4c5ecc7ad30ab316b4c7fcc6ad3166b12b4c7fac72d31e1b14b4c242c62d3098b10b4c77ac7cd31ecb1734c93246cd320691334c5a6c74d30bdb1534c7dec64d30a471134c229c78d30b891634c7ab468d309ad1234c7b3470d30b491434c2a4c60d308330512481a619e23fa98ad68bea62ec637a98fb189ea62b2a3ba98b488aea62db633a98fdd88ea62cf63da98bfd8b6a6104e35a98f8a896a62e2a39a98fee8a6a62d7a31a98b2f886a63f723ea98b0c8baa6175236a985e789aa64c523aa98eb88aaa613a232a98be888aa617123ca98aed8b2a63e3634a9862d892a6157638a985bd8a2a6130e30a98423882a63b8e3f298b088bca63d5a372984d689ca62b9a3b2984e68aca62d2633298f2988ca614a63d2984098b4a6144a35298ac1894a62f3239298b198a4a61a0a31298b7e884a63c9e3e2984e98b8a63f5236298611823b24c530cf11d14c7d8c545315951914c29c4445331c91e14c7ab4585309ad1a14cd72448530b891c14c576c50531fdb1814c7c6c4053159b1fe4c2dec5f931ec71be4c771c4f930aa71de4c8b2457931ff919e4c301447930afd1ee4c2a4c5b9317d30ac14d726699225c98f668e7262d9a29c98ee1878e263930cf110e4c211c7d931e471764c7c6c6d93159b1364c576c75930cfb1564c2e24659334c91164c289479931fd91664c22e43bb134c9840282f3a499308011c64c23c451930cf11864c56b441931f491fa4c78245e9336491ba4c5f244e9308b11da4c7ab4569308af19a4c291c469315b91ea4c5a6c5a9317fb1aa4c5c544a931fdd1ca4c586452930a1918a4c7da4429317691f24c23b45c93086905404d9262ec6264993448e926188e2a4985238c9263c8e2249864d8f1262d362c498acd8d126110e24498b6d8e1262ff62849867d8c1263ae220498b8a8fe263aa22f898fee8de262d7a27898b2f8ee263f722b8997448ce261492238985a68f6263e9a2d8984668d626123e258984098e62616ea29898b198c6261286218985a28fa2619a61fa29744c27e46d131e85051249a263d5a3a8984168747a55131f631944c7dec451308a71e44c982414492c8986788d2263ec624899c688e2263fba28898b5e8c2262e7a2089865e8fc266ce22f0986448dc26151227098fa48ec2612122b099c048cc26741223098f568f426135a2d098be48d426105225098b168e42641c229098b4d8c4263ef621098be38f826114e2e0985128d826466226098f2982a4a74131dad1504c211c641316471104c7c6c78131e9b1604c251c68131fc71204c8cc43c39380984008a026180230098478880263ec63ff18b4b8bfc6196e37f18bf789fc63f3e3bf18bdf8afc6142633f185ff88fc611b23df18fdc8b7c6132235f185b9897c62ee639f18fb98a7c62d6631f184d9887c63b663ef185598bbc63fe636f1857989bc612163af184c58abc63c1232f18b0c88bc61432)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fb58f8d8bed63d3637b58b9389ed63f8e3bb585498aed618061d8299dac33c4476b15951edac2d245b6b0a051adac26b44b6b0c471cdac591c536b0c9b18dac7a6c436b09c71f5ac7f1c5d6b0afd05c14dad63ec626b58aed8ead63fb62ab58f8d8cad62b3622b584238f2d63b8e2cb585538d2d63d5a24b59f108760a716b1f63145ac304c616b2bd5105acbcd47e6b1ec5156a4bcd62b2a37358b4889cd6626a3b358f668acd6135a3335862388cd619363d35852d8b4d6187635358b5d894d6526a36c49c9ac2b64170529358b6c8ab12626b0cf1109ac7d8c7c6b1595171ac2e246c6b15db131ac776c746b1f1b151ac326c646b0afb111ac2fec786b0847161ac771c686b3195121ac5e1c706b1ead141ac26b4606b0acd101ac294c7fab086517eac5a0c6fab171513eac78d477ab0af505964af5615b223d499eac7d942a1d23d586788f7563ec62dd5956a8d7564daa25d585298e756170629d58fe38c7563d3621d5847d8fb562c8e2ed585128db5610521eac936acd65413593ad585da82dd255ab1f63196ac794c45ab16531e6ac26b459ab220105c14d35619e224d58fb18e3562d7a28d596928c356762a20d586098fd56792a2f5584848dd5615b227559eaa8ed563e362b5584238cd56632a23558f29826b27aab1f6316aac26ec6aab1e7b12aac2c1c72ab0a8714aac309c62ab2b9510aac5d147cab1e53172ac30146cab0c53132ac32e474ab09ad152ac2a8c64ab0c47112ac291c78ab0c9b162ac5a6c68ab1d5b122ac221c70ab16db142ac75c460ab1771102ac30c47f2b151517cac24546f2b0b7513cac2ed4772b082d05fa4ae5619e233959aca88e563d5a3d958fe48b656105216589acac791c4b2b159b1ccac33ec6d11299584168543a632b1f6310cac556c7d2b0cdb174ac31ec6d2b0847134ac75c4752b09ad154ac214c652b0acd114ac20e418613c95856c8b25619e23495938a892563e3638958aed8a256171230958f6688256135a3f1586238bc5619363715853d8df124e2b0c7b1be24ec5619e22b158fb18cc56754a231592f28f4563d8a2d158ba28d45612922515960a8e456171229158aed8c4563bb621158fed8f8563e362e15864d8d8562b36261584238e8562b762a1585538c8563d5a221585498f0562fa61e58960ac33c4682b1f63120acaf94702b0a93140ac5c9c602b1f27100ac7c6c7fcb0c9b17f2c211c6fcb15bb13f2c7ab477cb1fc90b2c4af962c5a33e58f5688f96108e3de58f8d8b796137635e58601879624bcb0cf11cf2c7d8c53cb3b6518f2c26b443cb08471f72c311c5dcb16471b72c791c4dcb1f1b1d72c326c55cb1e9b1972c566c45cb15db1e72c5c9c59cb16bb1a72c271c49cb1fc71c72c33ec51cb0a931872cbd9441cb09091fb2c2b6478c92f6586788dd96171227658f248d41276cb0cf115b2c7d8c66cb159511b2c5a447acb154916b2c2b646acb3c6512b2c7ab472cb25a514b2c2e2462cb15db10b2c7f6c7ccb1f1b1732c566c6ccb0c5b1332c2aec74cb0b7b1532c7b1c64cb1dc71132c2a9c5b493c658fb18b1962b2a34658b4889196108e386586238a1962c8e30658f23881963e363fa5864d8be963d3637a58acd89e962e4e3ba5852d8ae962d7633a584e388e963f8e3da5867d8b696152635a58b088e4124b4b0cf11cd2c7d8c534b162d18d2c20a4434b0a931f52c28945d4b17271b52c7c6c16f526a592828262a754b0cf11552c7d8c654b1d711152c336c794b0adb1652c5b6c694b1f1b1252c326c714b169b1452c576c614b17271052c5aec7e4b09c71792c7dec6e4b0a471392c5f1c764b0a931592c7ab4664b09ad1192c58b47a4b3d0505c44b49619e235258fb189496444a39258b4d8a49617b63125852388496114e3e258f568b896135a36258be48989617123a258f668a896152632258fe68543a444b08db1e12c5b6c584b167b1a12c55ec484b17071c12c321c504b1e871812c209c404b36051fe2cd3145f8b0ad91be2c33c44f8b15951de2c5a44578b32c519e2c26b4478b08471ee2c311c5b8b1f1b1ae2c326c4b8b15db1ce2c296c538b0c3b18e2c5aec438b0b891f62c78145d8b2ac51b62c78444d8b17491d62c27442bed2ac58fbe85662658b1f631162c214c798b1e531662c20e42bed34c58678893163ec638c590a28a3166a8a30c58549883162e4e3f4585538bd163e3637458acd89d16108e3b458fed8ad16135a334585c488d162a923d4585a48b5163fb215f69aa2c7d8c4a8b08331ca2c7f34528b1dd318a2c2ae43b61214586788f9163ec62e458f568d916108e264586238e9162c8e2a458f238c9163e362245864d8f1163d362c458acd8d1162bb624458b938e11614b62845861d8c1162d76204584e38fe163f8e2f85867d8de161712278585498ee16460a2b859ec28ce163c92238584a48d4127b0b1f6316c2c56546b0b1f7112c2c5454730b091514c2cb214630b1ec510c2c5d147d0b08051742c28146d0b0bc31342c2bf4750b1f751542c560c650b1db51142c574c790b0ab919824b2163ec634858aca892162d2238858fec8a2162e92308585e1882163c223f058fba8bc162db237058eda89c16144a3b058b428ac1617a6330584fa876c2460b0cf11e82c2d245a0b1d491a82c2b64720925058ed987dca720b1f631482c5654620b0a251082c26647c0b1fd31702c2bf42b05360586588543a4c0b0ad9149c4e8163c122a058afc82922640b17c71102cb014780b169b10704b01619e234058ee3890162f8e38058fe38a0163e3630058b4d880163d363ff98b8d8bfe62db637f98bfd89fe62c8e3bf999a08afe63ee233f98f5688fe6135a3df98be48fb425bf309471afcc5d1c4bf31f1b1cfcc566c53f30cdb18fcc266c5cc121f986788fbe666722ef98be48dbe62d3626f9852387ab275f30cf1157cc7d8c65f333b9117cccce479f3169b167cc2f6c69f30a47127cc571c71f317c7147cc229c61f31ead107cc26b47ef3154d17bcc2e246ef3154913bcc7b3476f30a9315bcc30b466f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f3d8b0b8bcf6186e373d8b8789cf63ede3b3d8f8f8acf6117e333d8b5f88cf62f7e3d3d85578b4f62abe353d921e875da4a7b178d1c9ecb504527b3a2117ee4c4f63ffe213d8ebc8f8f611ce2e3d8bab8d8f63fee263d84378e8f62ede2a3d84778c8f62dde223d8bf78f0f610ee2c3d8b378d0f62e5e243d86598e0f62f1a283d84da8c0f65a82203d9d108ff7614f22fdd99a08df765c423d8093eec200477bb275d196e4af763fc20a8099eec200447bb08f11eeec56b45bbb15f11aeec58a44bbb275d1ceecf37453bb1e6d18eec237443bb0a191f6ec5a2c5dbb098b1b6ec5acc4dbb1db31d6ec2acc55bb1f73196ec2a0445bb1fe10fc84f37610022cdd8eb28d3763b9624dd8be58e3762d6628dd84398c3762d1620dd85458fd762c322f5d850c8dd7619520ce893aec200476bb0b2115aec248466bb0a1911aec9a942f213d5d84768b576154a08149aaec23c44abb0b731caec5a2c52bb179118aec764442bb0a191f2ec78a45cbb1fe11b2ec5da47781265d86788e9763b8e2a5d8fe38c9763e36225d8f4d8f1762bb62c5d847d8d1762c8e24ec922ec33c470bb0bdb142ecf6741711305d8bff881763e563f9d85758be7613fa0a349bcec328c3d71279d8b5987fca773b085f17104ae762d661f2a99cec7e44473b08110f044f67619e22d9d8fbd8d676148e259d85128e676169209ac94cecaa24633b17d30ec1486762d3215189f4ec33c45d3b1f631b4ec244c4d3b162d1d4ec5f4c553b36b5194ec2e24453b1d831e4ec2d2450392c9d8b5982aca693b0c01124ec76b4713b17ff144ec7ffc613b1541104ec7aa47e3b09a9178ec56a46e3b1da9138ec599c763b0967158ec215c663b0a57118ec7fdc7a3b080f168ec5c3c6a3b1f0f128ec323c723b168f148ec7a3c623b158f108ec2e3c7c3b178f170ec56046c3b1f81130ec27b4743b0bed150eca434643b1db7110ec24a4783b33ad1a0e4b0762d360a469a0ecc5b4483b0ad91c0ecffb461d9281d8fe38c076144a201d8f4d823ea7fdb0cf117f6c7d8c6fdb21ed13f6c2a4c77db172715f6c2a9c67db1f1b11f6c566c7bdb0b7b16f6c211c6bdb1fdb12f6c289473db09ad14f6c2d2463db2b6d05c4487b619e23eed8fb18bbb62c5a36ed8be989bb63cb23aed84dd8abb62b7632ed8f8d88bb619363ced85bd8b3b6108e34ed8eed893b6144a38ed84d68a3b616920b889876c7d8c41db1ead1fb6c211c5edb1f1b1bb6c26ec4edb17271db6cd79415252b6d86788cdb63ec6236d8b168f5b63f922d6d85498d5b62cb2256d8f938e5b6193615ba94b6c58b41525316d8ba2885b6118a3e6d947a8b9b619e2366d8fb1899b67f5a3a6d84198a9b61526326d8b93889b6154e3c6d8f8d8b1b62b36346d863d891b6108e386d8fed8a1b6135a306d85c4881b62a922d449fd6c7d8c5f5b1ead1bd6c211c4f5b1f1b1dd6c5c9c575b098505494ceb611e223ad8bb18f6b62b2a2dad8b488d6b62d2625ad856c8e6b6709a29ad86828c6b62e8a21ad84b08fab6499a2ead8fee8dab6599a26ad84238eab6188e2aad8f8d8cab6193622ad84dd8f2b6100e2cad8f038d2b614b624ad861d8e2b62d7628ad84ca8c2b6526a20ad84fb8fcb63c222f2d8fac8dcb61822272d8bdc8ecb66a9a2b2d8bc48ccb63d9a232d8ba48f4b63aa22d2d97e68d4b62d66252d8ff98e4b63fd6292d8f048c4b61026212d98168f8b6505a2e2d9d168783a6c5b0a811316c5ea42c313a2d86428a8b61406322d8efb888b62e6a3c2d8f188b0b62a22342d8bd8890b61322382d9282877ca505b1dcd10164c0b62b9a202d86428ff36439a1df697e6c23c46f9b0b7313e6c27cc779b168b15e6c7e44679b099111e6c5ec47b9b161916e6c28646b9b08b512e6c2324739b172114e6c5ea4639b32210f074873611e23ecd8ff98bb361a1636cd8f0489b363c623acd8ae48ab362a2232cd8b8888b3612b23ccd85018783a599b09ad1a66c7b346a9924cd86788e336469a28cd8fb18c3362cf620cd9aa68fd363d9a2f4d84d68dd362c8e274d8f4d8ed363f8e2b4d85c18cd363f262cc491a6c5a6c7a9b0a4716a6cdb545641354d8678895363ec6394d95268a5363d5a314d84d6885364d1a3e4d84298b9361712364d8aed899363e363a4d863d8b312549b0cf11926c211c449b1f1b1e26c576c589b1e8505c44d1363d16244d84d98212a709b0cf11426ce634609b2d8d1026c7c6c7f1b15db17c6c2e246f1b268d13c6c7ab4771b1e4715c6c566c671b0cfb11c6c28947b1b0c050afb4b6363ec6358d85bd89636108e388c9cc6c7814531b1ecd14464c63613160a1890c6c7d4419993e8d8f8d8771a5d1b0a3d1b46c24f411d9268d86788ea363f922a8d84148ca36591a228d8f4d8f236177616589646c7d8c691b08fb1246c591c711b235505124a236144a308d84d68823619f63f0d8acd8791a5e1b1d911b86c2dcc4e1b17731d86c5acc561b09b31986c58ac461b0b2b1e86c7a542ea92d0d8552823b26a1b17711286c7dc4721b17c912804a43669aa310d9c5a884365eea3e0d856c8b83619e2360d8fb1898366d6a3a0d947a8a8365642320d85c4888362d363c0d846d8b0362db6340d8abd890363df6380d8efd8a0362ff6300d92fa88036108e3ff58b238bfd63c8e37f58f8d89fd63d363bf58acd8afd62e4e33f58fe388fd619f63df585498b7d63b0635f58fe9828924beb0cf11cfac7d8c53eb159518fac7ab443eb09ad1f7ac5b345deb15491b7ac21944deb1d711d7ac5c5455eb3545197ac2bd445eb0a931e7ac5b9459eb17271a7ac78d449eb1f1b1c7ac771c3b0528f586788c3d6121220f592d28fdd678ca1eac97bac33c46eeb1f6313bac565476eb1ec515bac5d1466eb36b511bacced47aeb0b8916baca1d46aeb1ead12bac26b472eb17c914bac58b462eb0a2d10bac20b47ceb2a89173ac2a4c6ceb169b133ac5c9c74eb16db153ac77ec64eb17fb113ac7c6c78eb1d71163ac5b9468eb0987123ac5c5470eb1d7504e64a1d63ec630758423881d62c8e) (ReplayFast.packedGroup 6 0x26338fb18e8ce3ffe2a3386598c8ce2f8a22338a998f0ce16662c338f998d0ce2cfe24338a8b8e0ce3c6e283386478c0ce153e2033865f8ff4e2eee2fd385af8df4e152627d385bf8ef4e11da2bd38b5a8cf4e114e23d3864e8f74e2d362dd38b318d74e2fea25d3999c8838273a71dad14e9ca64c63a7205310e9c5ad47da726d31769c7c3c6da709ed117149b4e2b5a3ad38fff8ab4e41a632d38b3f88b4e197e3cd384768b34e140634d3848e8934e3b0638d391b18a34e3b8e30d38f8d8251a41a715ad1fa9c76b45ea735531ba9ca94c4ea71eed1da9c247456a708ed19a9c5c5c46a71d371ea9c7ddc5aa70a791c914d54e19e225538fb18e54e129a29538aa68c54e3c2e2153851b8f94e113e2e5385bb8d94e2d5a2653853c8e94e2f1a27609529c8d8c64a725131129c251c78a71d471629c2e3468a71f1b1229c5a6c70a70abb1429c211c60a708a713f14814e2b5a3f938fff8be4e16be379384eb89e4e2ebe3b938f078ae4e3c3e33938ef388e4e3cee3d9384da8b64e2f1a359384768964e3d2a3993930c8e24a532715ad18c9c7ffc43270cbd1f49c5af45d27173d1b49c824c4d270b5f1d49c5d7c55271e0f1949c787c452709b51e49cef8c592708ed1a49c7a5449273a091c49c227451270a9d1849ce18c135920938b5a8fc4e6e262f138f8788b8a6e270cf11389c7d8c76271fff1589c944c6627094d1189c55347a27089f1689c32fc6a273a090b564944e3ffe391391b18a44e128e31138aa38844e3a8e3e138f8d8b84e193636138b4d8984e15763a1385bd8a84e108e32138ee38884e2b763c1384538b04e6fc634138bbb8904e2e9e3813853c8a04e1406301386428804e3cb23fe38ac18bf8e2d320a249bf1cef8c4fc70c8514f14ef8e2b5a2be38bfa8cf8e2f1a23e38f468f78e3dee2de38fbb8d78e12ee25e38b318e78e168608ec94f1c7d8c63c709ad10f1c7ab47dc70c2d1771c2a4c6dc72a891371c294c75c71e531571c29e465c7179905db48b8e18023ce38ed68b38e3ffe34e38aa08938e2b5238e38ed48a38e12ce30e3852b8838e191e3f638ac08bd8e17da37638edb89d8e3bee3b638f5a8ad8e2f1a3363853c8a43246c739631eb1c958c5ac72e211ab1c3214115d2563864289c8a72c7212314b1c9c8c62c715ad10b1c7ffc7cc716b51731ca18c6cc70a9f1331c267c74c716771531c5e3464c708ed1131c7a5478c70a031631ce80468c7089d1231c2a7470c70b4d0aaa4a18e3b5a30638fb18818e3ffe3fa38f0e8be8e2ffa37a3847289e8e3b063ba38ee38ae8e178e33a38be388e8e3e363da3864d8b68e2d3635a386638968e2e4e39a38b5d8a68e2df631a38bfd8868e2fba3ea384118ba8e164636a38f9189a8e15263aa39e518aa8e2e9e32a38b0288a8e3efa17989e51ce28c594717f51a51c5e3449470a630f7b4e28e180228a38aca8c28e740220a3854a8fc8e2e2a2f2385668dc8e138208649391c7ffc764708af1591c7b3c66471fb71191c7abc7a471d571691c2d9c6a471e791291c7ad47247178d1491cf60462472d4119a04848e5c463e2384578b8825c4715ad1b11c7ffc4c4716b51d11cb88454470a9f1911c267c444716771e11c793c584708ed1a11c7a5448470a791c11c5e3450470bcf1811c227440470a9d1fe1c7fe45f8715551be1c28944f870b4d18464ef0e2b5a2bc38bff8cf0e3ffe23c384ff8f70e3bde2dc38adf8d70e3b7e25c38bbf8e70e3efe29c384bf8c70e19ee21c39f008fb0e11be2ec38ed78db0e14f226c38bc68eb0e18162ac385058cb0e156a22c38ed98f30e2f662cc384b58d30e2a5624c384768e30e3d2a28c384978c30e123a20c38fd48fd0e113a2f43854e8dd0e119e27438aaa8ed0e16aa2b438ffc8cd0e169a23438bf08f50e190a2d43866c8d50e511a25438fb18e50e2b2a29438e998c50e2e66214385498f90e2e4e2e438f8d8d90e157626438f638e90e19fa17989521c7d8c64871d471121ce8847887169b1621c74cc688717331221c229c152538438ff98a10e2cd630439bc18810e3f223f838f148be0e7bfa3e009bc1c23c44f0715ad1dc1c7d8c57071fff19c1c5654470708111ec1c30445b073e011ac1cf7f44b0717911cc1c54445307248318c1c782443071d791f41c239c5d071ff71b41c21bc4d07176f1d41c23bc55070aef1941c5bbc450717ef1e41c59bc5907172f1a41c940c189d24838ad68e20e3ec628838fff8c20e2b2a208386268fc0e2c2e2f038b878dc0e3ede27038f8f8ec0e117e2b03855f8cc0e2d7e23038bdf8f40e155e2d038aaf8d40e3a9e250386598e40e11da29038f5a8c40e2db2210385018f80e190a2e03848e8d80e4ffa26038f8d8e80e3b8e2a038ac18c80e3b0622038fbe8f00e5c422c038aa38d00e3a8e2403864d8e00e2d36280384838c00e140e200384538fff6132a2ffd85498dff6185a173493fec76b477fb09bb15fec251c67fb1d5911fec5ba43c393dfd84788b7f63ffe35fd8514897f6125228bc9cfec29e44a7929fd84008c7f611e221fd8ad68fbf615522efd85fb8dbf63a1e26fd8f008ebf616022afd8b0c8cbf66d8222fd84c58f3f63c122cfd8ed98d3f63c5224fd84088e3f63ee61f90947ec200461fb15ad107eccf747efb33bd17beca1f46efb3d7d13bec2aa476fb0b0115bec586466fb1d6511becaef42d153d7d84008b5f64cfa357d8b59895f61566397d8ff98a5f63b96317d995e885f63aca3e7d8fb98b9f61642367d8ed98c6324cfb08011d3ec2dcc54fb168b193ec286444fb0b211e3ec759458fb0bcb1a3ec26cc48fb1eb31c3ec202c6579287d84008c1f611e2207d86708fef615c22fbd86808def63b2227bd8eb28eef616e62bbd8b598772a677b080111dec23c47b7b15ad16dec79b46b7b08dd12dec2864737b168b14dec262c637b16b310dec76cc7d7b0ab3175ec7fcc6d7b1f73135eccaf4757b0ce1155ec2b843b2132bd847888af63ffe3cbd93ee8b2f6145234bd8f14892f6125238bd9f008a2f6627a30bd8f04882f6189a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd069aedc5acc4bb70ab305404e76e4c3229db99a08c76e5c4221db8f568fb6e70822edb85168db6e2ff626db8b4d8ac8275b7169b0be34ab6e19e232db8fb188b6e129a3cdb8f0b8b36e113e34db930c826b249b708011c6dc2dcc51b71f73186dc5acc41b71db31fadc2acc5eb7098b1badc2a044eb708e9050c4ed6e3fc2225a95adc23c466b715ad11adca7f47ab7212b16adc31b46ab70bad12adcdc6c72b73e9b14adcd66c62b73b9b10adc58647cb70a19172dc23a46cb7245b132dc782474b71e29152dc204464b739ab112dc7e4478b717a9162dc5dcc68b722eb10554916e3fe6385b84058a16e6d82305b8b598816e13663f9b8ff08be6e16e6379b8eb989e6e3e221d909dcdc5a2c57373cab19cdc5acc47370a291ecdc78a45b371ff313a54d66e2ffe259b8fff8e66e11de299b8af78c66e10ee219b8f948c4f27d3717ff174dc7ffc6d370c4d134dc585c75370c37154dc5c3c65371f6f114dc7c7c793708bf164dc5afc693715bf124dc5efc71370aaf144dc557c61371d77104dc32cc7e3709b5178dc7ca473f9371b840089c6e11e23b1b8bb18ac6e2ffe331b849488c6e79d63d1b85268b46e3c9a351b84f88946e2dc6391b99f58a46e2c32311b8b458846e3d163e1b84c58b86e2b16361b8b598986e13663a1b8ed98a86e2f66321b8ae58886e16563c1b86758b06e3ee6341b85f98906e2f22381b8fc88a06e3fc2301b86088806e58023feb8ebe8bfae2c4237eb8aaa89fae10e23beb8bd88afae18ea1da499f5cbbac47d737ab1ef5c28645bd71e8b1af5c262c4bd709b31cf5c76cc53d71f0b18f5c7dcc43d71f911f75c304414d12eeb84008dbae3fc226eb84608ebae3f222aeb8eaa8cbae2ee622eb84d982caa79d7276b1675c7f8469d71f911275c5dcc71d71f731475c26cc61d71db31075c2cac7ed7098b17b5c58646ed717a9105549dae10023b6b84788adae2ec6336b8bff88dae3ffe3d6b9cd58b5ae3de2356b8f71895ae17c6396b9bd58a5ae1432316b8b45885ae13163e6b8ac58b9ae2d66366b8ed9899ae2f663a6b85b58a9ae15d6326b9600889ae3ee63c6b8b658b1ae3a36346b85f9891ae2f22386b9e258a1ae2c42306b8499881ae3bfa3fab84388beae2b460cdc9bd5c20044f5708e91dd5c2a0457572c0119d5c7acc475716b31ed5c26cc5b570b731ad5c75cc4b571f110bc84e6ae100229ab84788c6ae795621ab850c8faae11d22eab85408daae6d8226ab85598eaae3c122aab8b598caae102222ab85b987e42795708f11655c5a2c6957098b1255c5acc71571db31455c7fcc61571f7319ce482ae10023f2b8bb18bcae2ffe372b8ff089cae11823b2b8fc88acae16e6332b8bb988cae2d663d2b84d98b4ae2c56352b8675894ae3d2a392b85aa8a4ae3aaa312b8ec9875f2425708011f15ca42c5c570b731b15c5dcc4c571f731d15c23cc545716b31915c26cc44571db31e15c5ecc58570ab31a15c7fcc4857162b1c15c59ac50570af31815c7c2c4057084b1fe5c2cac5f971df31be5c262c4f971ecb1de5c2c6c5797161919e5c286447972eb31ee5cf6cc5b970a811ae5c78844b9715211ce5c8e2c5397334b18e5cfb2c439709291a254fb2e2ffe2ecb8fff8db2e4e9626cb8f148eb2e10222acb93258cb2e2e2e22cb8e9b8f32e2d1e2ccb84cf8d32e2efe24cb8b3f8e32e3eee28cb84d78c32e15b220cb86598fd2e136a2f4b853c8dd2e2f1a2c8893a5c23c476973e0115a5cc4f43c11334b847888d2e3ffe3d4b85148b52e6896354b9f258952e4c96394b84088a52e3c12314b84778852e3e5208769f25c7ffc5c97167f1b25c7ca43eed264b8ad68e92e11da2a4b8f4a8c92e113a224b854e82d52789708f11625cbe2c2ec5344b84788912e2ec6384b8bd88a12e10e2304b9d458812e4f163f8b8f048be2e16f2378b8bbc82d124f1708f11dc5c20445717084919c5cbc2c14d1238b84788f62e2b5a2d8b8bb18d62e1822258b8fd48e62e11da298b8ade8c62e177a218b8bde8fa2e3fc62e8b8baa8da2e1132268b862487822751708f11545c56b4651717631145c311479173b0b1645c7824691708111245c212471172f0b1445c23b461170a691045c56f47e1717bd044c4bc2e2b5a370b8bd689c2e113a2f0c9d85c23c4561717631985c5ffc46171fff1e85c7bc45a171ee31a85c2f8c4a1716d11c85c30341265290b84008c42e7086210b8b598f82e2d162e0b8e958d82e2bd6260b8b0c8e82e14322a0b85d48c82e16d2220b95f98f02e3f222c0b8bc88d02e3fc2240b8f108e02e1502280b8f598c02e1366200b8eb987c427fe717fd17f9c23946fe717dd13f9c760c77e73e8d06634afce100233f3851488fce3c523df384948b7ce3a8a35f39de1897ce7bfa39f386058a7ce141631f38ed9887ce2f663ef384b58bbce2a5636f3975989bce6d823af38f108abce3b2232f38bf088bce18223cf3856c8b3ce7b6634f39c79893ce19663f729c79c7ffc51e71e7f1879c75fc41e70cef1a594fdce3b5a2f738fb18ddce70e627739f398edce14862b738f218cdce175e23738b7b8f5ce159e2d7386428d5ce14f225738e978e5ce157229738ffc8c5ce3cf621739b52828927ce71dad1739c7d8c6ce720531339cd2cc74e716b51539c7ef464e70a7d1139c8cc478e71f4f1639c766468e70bc71239c326c2d75387386788a1ce3ec63073867c881ce3df23fb3863b8bece149e37b38f9789ece13323bb3853c8aece2d7633b39b3088ece1936177a9ed9c23c45b6715ad1ad9c5d8c4b670a4d1cd9c793453670abf18d9c23b44367089d1f59c2a742aa92eb384008dace2b5a26b38bb18eace3fc22ab384348cace118222b384768f2ce2b7a2cb385de82d52696708011259c288471671e211459c7644616717e11059c30447e670ad913994bcce144a37339b528251a4e671fff1d99cd8cc566720531999ce74c466716b51e99c22bc5a671fb71a99c7abc4a671df71c99c755c526716af1899c2d9c426727231f19c5e345c672a4317104d8ce2b5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25578ac38f19a72af0bc714abc5f1c62af0c9b10abc5a6c7caf1587172bc94c46caf0a791e334995e3c6608129d2bc2f6c17112a57947e8ad6a64af168b112bc9e746c753c5786168b15e10063457997d854d248af0cf11c2bc7d8c50af1dc7182bc7f1c40af1f1b1fcbc7a6c5f2f15db1bcbc5c9c4f2f16471b204ee5e3d9a0a9295cbc5654672f169111cbc58447b2f1d6904cc4b65e3b5a3597854d8965e2ff639978ea38a65e6682319797108865e152a3e978b4a8ba5e3b06369785c189a5e2bba3a9785ce87872552f0cf1194bc771c452f17c71e4bc7c6c592f169b1a4bc5c6c492f15db1c4bc974c512f3341184bc29e4412f1e791f8bcec5c5e2f09091b8bc55244e2f3d99198c4ec5e19e22b1791ac8cc5e2f920b88918bc7ab47a2f17cd0beb4b45e3b5a35178bfd8945e3a8e391797108a45e3c3a311785c18845e542e3e1785ce8b85e3d5a36178f1a85c524c2f1e950eaa4e85e6cf60c0a950bc7d8c642f0847110bc591c782f1f1b160bc7a6c682f1727120bc7f1c702f0a93140bc2df41705301786008805e19e23fe7856c8bf9e73ce37e7977389f9e5bce3be78b208af9e131233e78ac488f9e3e2e3de784cb89f1a5bcf31e71af3c58944bcf1f1f10734e79e141e29e78b878839a63cf2ee710f3c9b9c7dcf24e7156d4bb9e15ae36e7861b8839a4dcf28e71d73c939c55cf2ce71973c98ec45cf1e9f1e73c5afc41cd2ce78aaf8d39e2c3e20e69273c7e7c71cf17bf10734a39e18de30e78fb78839e11b23f678ed68bd9e3ec63767935389d9e183a3b67850e8ad9e3a263367858988d9e132e3d678b5b8b59e2dda35678ef68959e15be396799d08a59e5f4e316792d38899a42cf1e791f33c30e45ccf0c7b1b33c29ec4ccf1f1b1d33c326c54cf171b1933c2b6c7cf122679ad3894c278cf0c011633c33c468cf15951233c750470cf1db11433cf86460cf15491033c2f4413993fa78aca8ee9a5f4f15951bd3c28b44f4f0c911dd3c7ab4574f084719d3c7c6c474f08071ed3c781c5b4f09950b9a4d69e3cf21d2e92d3c5a6c734f0a4714d3c7ab4634f17cd0b9f4869e10ca3ea78ea08ba9e19ca1f149b53c7d942e7d26a795438ea9e454e2aa79a4e8ca9e3cf215f69153c3004794f1dad1653c7d8c694f39271253c21f4714f0a7d1453c7c5c614f0b371053c57b47e4f23311793c7d7c6e4f32071393c771c764f0a791593c7d14664f1f1b1193ca8ec7a4f1d3b1693c26ec6a4f16811293c27a43cb1392786008a49e19e231279e138849e12823e278f288b89e12a236278bd38989e13ae3a2791438a89e140632278bd08889e66f615709e13ca09c584f08e11a13c7d9c484f16e71c13c98ec2bcd282786788c09e450e20278bd08ff1e738e2fc79ba38df1e131227c78ef38ef1e18022bc786788cf1e4c7623c78af08f71e3bc22dc785f08d71e1702270692e3c321413d139c786008a71e3b5a31c78fb18871e3a4a3ec785928bb1e2e4a36c7853789b1e3c3e3ac78f8a8ab1e140632c785fd88b1e2ff63cc7997d8b31e3e3634c78b4d8931e2a6a38c78b938a31e148e30c78be38831e185a3f4784d68bd1e517615829ba3c33c44e8f26191da3c26b4568f1ead19a3ce11c468f1e6f1ea3c911c5a8f25d31aa3c5a6c4a8f0bdb1ca3ce984528f0cbd18a3cb884428f09471f23c5d1c5c8f2df91b23c7c6c4c8f159b1d23c87e4548f0cdb1923c2bec448f0bfb1e23c266c588f0b891a23c97443ee124478f3c85f3a708f0cf11423c7d8c608f2cfb1023c28b47f0f0a7917c3c7d146f0f1e7913c3c98ec770f1ef915c3c5c24670f0a0311c3cbeec7b0f155916c3c79646b0f089112c3cea1c730f169b14c3c5f1c630f1d8310c3c5cf47d0f2e211743c27a46d0f15471343c326c16753a879ecc88d62550f0a371943c7c3c55b5228786008f21e19e22c879b038d21e148224878b208e21e2bc228878ef08c21e17c2208784c48fc1e3e2e2f0785c08dc1e3bce270785018ec1e5f762b07997d8cc1e2ab2230784ac8f41e166a2d0786428d41e11ca250784f48e41e167629078b9d8c41e193621078b4d8f81e2a8e2e07971089a026c0f397b1303cd274740f28fb1503ce01c640f1dad1103c7d8c780f1fed1603c224c680f16131203cc8144661380786788a01e73f630078f378801e3c3e3ffb930c8bfee135a37fb8f5689fee4ba63bfb8b4d8afee17b633fb9d3088fee5c423dfb96fc8b7ee43f235fb9d7c897ee448231a09cfdc300453f71dad18fdcb3ec43f70b251f7dc5c945df70a6f1b7dc280c4df732fb1d7dc54d455f717cd0e8f4cbee3ec622fb8f038f3ee75760906967dce4f469f73661127dc7dec71f7169b12e94a3ee180230fb8678883ee12823f7b8f288bdee12a2377b859b89dee13ae3b7b8eb88adee1406337b866d88dee2db63d7b8f8d8b5ee2d36357b84a3895ee2f8e23ba9cbdc26e452f70a7918bdc7d1442f716c51f3dc79e45cf715571fdd4d9ee3b66267b84b5823b274f70801153dc23c464f70a01113dc7f8478f71d91163dc7e4468f71629123dc78a470f71f11143dc782460f71d73103dc26cc10153fbb8ae78f6ea5f7709bb1bddc56ec4f771f1b1dddc326c57771dc719ddc551c47772e210ec14f6ee18022dbb8ed68d6ee3ec625bb985d8e6ee135229bb8ad48c6ee3d1e21bb8f078faee14062ebb8f2c8daee137626bb8add8eaee3e362abb864d8caee108e22bb8ee38f2ee3e4e2cbb84d68d2ee3d5a24bb8ac18e2ee185a28bb852982a4a61770801105dcdf6c7e771f5f179dc59bc6e771e1f139dc583c76771ed7159dce0e46677168b119dc262c7a7716b3169dc76cc6a770ab3129dc7fcc72771f73149dcd8ec62771629109dc5e447c771f91171dc744457b9363b917e823c24c772d411d1dca90c73b52a3b86008c8ee3b5a223b8fb18f0ee3fda2c3b843e8d0ee14fa243b91988e0ee3b8e283b8f8d8c0ee2e36203b84dd8ff6e3a822fdb8448855626fb71e2f13edcb50477b72a4315edc2f3c73b533db8eac88f6e166a3ddb8bdd8b76e2b36) (ReplayFast.packedGroup 6 0x96115cfc33dc673f237711cfc7c547b3f099d16cfc78746b3f0add12cfc927c733f3a9f14cfc7c6c633f0cdb10cfc261c7d3f0847174fcecdc6d3f1f71134fce1d413593a9f8fb18aa7e2b2a329f840388a7e3c0e3c9f8b938b27e132a349f9d3b854d2493f17ff1c4fc79e4125d289f86008c27e3b5a209f8b4a8fc7e152a2f1f86728dc7e11ca3380938fc887c3b593b1f8ed68ac7e2ffe331f96bb88c7e3dfe3d1f8b9b8b47e3e6e351f84c78947e2bde391f8ecf8a47e2b7e311f8bbf8847e5a823e1f96278b87e3fba361f91bb8987e775e3a1f960f8a87e3f72321f8aff8887e3e7a3c1f855e87872583f15ad1a0fc5ffc483f20ef1c0fc2dcc503f1773180fc7dcc403f16b31ff7c26cc5fdf1db31bf7c2acc4fdf162b1df7c2cac57df0ceb19f7c262c47df1e951ef7c58645bdf0a191af7c24bc4bdf3cef1cf7c8a8453df324f18f7c5da443df1fa91f77c2a745ddf089d1b77c76bc4ddf08cf1d77c555455df0cd91977c321445df1ff91be14f3be10022cef8bb18d3be2ffe24ef8ff08e3be118228ef84348c3be2f52392a9077ce9ec7edf17ff17b7cc6bc6edf1f9113b7c5e4476df17e115b7c304466df151111b7c233c7adf0cf116b7c76b46adf1f6312b7c565472df364f14b7c336462df0a9310b7c5c9c7cdf1f271737c329c6cdf0aa71337c7c6c74df0c9b1537c7a6c64df159b1137c211c78df09071637c581c68df1fdb1237c7ab470df09951437c28b460df0b351037c2e247f5f1e0317d7c28146f5f1e1d13d7c56745e9d3baf84dc8aebe3b8a33af8fa288ebe2d8a3daf86008b6be705e35af9d3d896be555e39af8ea08a6be539e31af8b14886be3c523eaf992b8babe54ae36af9f0089abe14323aaf8bb48db02555f0cf11957c76b4455f1f631e57c2884595f08911a57c8a84495f364f1c57c2acc515f0a931857c5acc415f17271f97c7c9c5e5f0ca71b97c2a9c4e5f168b1d97c7c6c565f0c9b1997c7a6c465f159b1e97c58645a5f0a191a97c2aec4a5f08471c97c56ec525f0cbb1897c7f6c425f0ba91f17c2da45c5f09ad1b17c7ab44c5f16591d17c983c545f0a2d1917c5464445f1e031e17c2e24585f1e1d1a17c7524485f1e9d0bcc4e0be2ffe282f85b98c0be2ee6202f8fb98ff3e559e2fcf8b598df3e136627cf8ed98ef3e2cd62bcf85958cf3e131623cf8b0c8f73e14322dcf84978d73e5d6625cf863c8e73e3ed21dae94e7c2d04639f2acf10e7c7e447d9f17e11767cbd3c6d9f0c011367c2084759f1ec10f8a4ab3e2ffe32cf85b988b3e3ee63ccf8b598b33e3b6634cf85598933e131638cf91508a33e143230cf84978833e2ed23f4f863c876ba5e9f1dad1ba7c7d8c4e9f17ff1da7c5654569f1f9119a7c5e44469f0c111ea7c54445a9f08cf1aa7cd93c4a9f0a931ca7c5c9c529f1f1b18a7c2aec429f1ec71f27c5e645c9f1e9d067e4d93e185a264f84818fe9a749f0a471527c5a6c2db5324f8ad68893e16e63c4f926d8be3a589f17ff1a27cd7dc489f17e11c27c7f84509f08111827c3044409f08cf1fc7cf5dc7b1d2f8f84768de3e2d66166a93c7c5acc771f0ab315c7c7fcc671f22a111c7c74447c013d8f86008b63e11e2358f8ed68963e3ec6398f8bff8a63e152a318f8b8a8863e66823e8f84e08ba3e19ee368f8ea089a3e12523a8f85108aa3e1542328f845088a3e45423c8f85598b23e2b66348f8bdc8923e2d66388f8ed98a23e16e6308f84f98823e18163f0f8bc88bc3e7c02370f8fa489c3e11923b0f84388ac3e19b2330f960788c3e3e8a3d0f8b628b43e4c1e350f8f018943e1206390f8f0e8a43e1526310f85ce8843e10ba3e0f8b938b83e2f32360f8f8d82aea4c1f15951d07ccf6c541f1d591907c2654441f15bb1e07c326c180d2c0f8ed68d03e2ffe240f98d08e03e2d36280f8a938c03e4fee200f8f0e8ffde3c062ff79fd38dfde2f9a1d3e93fbc76b477ef17ff15fbc2e9467ef1f9d11fbc5f7c7bef0b6316fbc30342bfd35f78bb1897de3ec639f78bff8a7de46ee31f7854a887de2e2a3ef799a08bbde114a36f7867b89bde12523af78fc88abde16e632f78bb988bde496e3cf78b598b3de136634f785a6893de2c5638f78ff58a3de165630f784d6883de3d2a3f7785aa8bdde108e37778ec989dde3e363b7784098adde2e4e33778aa982a4a46ef17ff1ebbc7d943a7d2d7797108d5de15b22a7692bbc2a4c72ef1f1b0b934a5de3ec6317784a3885de3a8e3e778f8d8b9de2d3636778423899de114e25b69d3bc30b415252a778fb18c9de3b0622778bfe8f1de10062c7785498d1de5a2e24778b4d8229a70ef17b90ff44a1de3ec6307785fd881de2ff63fb78f8d8bede2d3637b78b9389ede148e25b69ddbc7d8c576f1dc719dbc7f1c476f1f1b1edbc7a6c5b6f17271adbc591c4b6f0a931cdbc30b43d5929b78fb18c6de100621b78f1a8fade15262eb78f568dade6ba21726935bc3004756f0cf1155bc5a44656f1e51115bc2544796f0981165bc75c43ec134b7988087822496f0b731c5bc5dcc516f16b3185bc26cc416f162b1f9bc2cac4c2d2f37864d8dcde3bb627378f938c902766f0cf1159bc7dc4666f1771119bc55247a6f25d1169bc26b46a6f0c47129bc326c2df5393786008a4de2b2a21a6989bc33c4426f171b1f1bc2a6c5c6f1f1b1b1bc5a6c4c6f0cdb1d1bc211c546f0bdb191bc7dc4446f250104d64f0de3b5a2c3797108d0de3c3a24378bfe85a0a706f1dad141bc2e94606f1e15101bc78747faf17fd059a4bf5e2ad637d7854089f5e10e61fb29debc7d8c57af159519ebc760c47af2b211eebc200c5baf169b1aebc2a4c4baf1efb1cebc5fec53af172718ebc219443af17151f6bc7c6c5daf1e351b6bc211c3d5926d786788eb5e3ec62ad78b668cb5e159a22d785c48f35e15262cd78fed8d35e2b360aa6926bc5f3471af1f650e9a4a35e2cfa0b82986bc7f043a8120d78fb28fd5e19ca2f579cab8dd5e3b0627578f1a8ed5e3d5a2b5786238cd5e148e235793b08f55e19362d578b4d8d55e14f2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a093090c7c6c824309ad3f10c771cbc430a533710c280c2b054e2186009d88619e256218ed6998862ffe462195219e8865a825a21922b9a8866dfe4a21aea09c8863fba52219710988864e3e42218f7f9f0862e6e5c218af79b0862b7e4c218bbf9d0862bfe54218fdc99086d782442197df9e086bb82582184679a0862fc24821bb609c0862c0a502186729808611ca40218ea09ff063c3a5fc184b49bf0611fa4fc18bcc9df06157657c18b5d99f063e3647c1864d9ef062bb65bc186238b3fad783080125e0c23c4e783162929e0c78a4c78331af21e0c7824fb830a01122d5770611e26dc197df937063f2275c185b9957062ee665c18fb991706998279c18b5996706136669c18ed99270615e271c18b15947062cd661c185959070613167ec1952b97b0614326ec18b0c93b063ed2264abb60c76b4ad8317ff3360c7f848d8308113d60c3044b58331af3560d3304958317913960d3d04a5830cf73160ccd0485831f153e60c2674b9831e1d3660c2b74f7014cc18bb19d30616e654c18bb99930611e644c18b599e306136658c18bd99a3063fe648c18ff59c3063e9650c18f65983067c0240c184099fd062ff25f418b199bd063e0a0b44a7a0c9e3cee8308012ba0c23c4ce830cf323a0c27ccf683168b2da0c2864d6831e2125a0cdb04e6833e0129a0c2324c683087121a0c5ec4fa830c0d0b68575062ffe6d41944f9350676fe754199a0955063dfe65418b9b915062b7e79418bbf9650619ee6941849492506180271418478945063b5a61418bff905062f727e41a70097906119e6e418b0293906ed0276418bf0959063fc26641b8c0919062d667a4185b99690613e66a418e959290611d672418bc894906b70262418b8a90906114a7c4184e0971063a826c41851093106454274418f59951062b66644184d9911063b6678418eb996106125668418f88921063d2a704184649410610e260418bd890106cf027f818f0e97e06123a6f8185d293e063afa77818bef95e0610ea1554b3c0c5ffc8f031e033dc0cdfdc68fd5b8186009ae063b5a4b818fb19ce0619ca5381847298e063c2a43818ea09f6063c3a5d818f609b60611fa4d818bcc9d6062d7655818f5d99606193645818b4d9e606188e598184639a606135a4981842983172e3030c0128c0c5ffcc3030ab320c0c8a84fd030a212f40c7504dd0309c12740cf5dc2e297681860095a062b5a66818bff91a0646ee7a818fc896a062e2a6a8185b992a062ee672818fb994a06114a628184e090a062d667c8184d9972063b666c818ea093206156674818b15952061656648186759120613167881851096206454268818f4a9220616aa70819e77942063afa60818a8e85862810317ff3f80c22a4be030c573780c263c9e032a433b80c915cae032e211dbf59c062ffe47018ee29ec06693a5b01a5809ac0615b2098ea580c5ffce60343012980c2b643e6d63018fb285f5a86032a433e80cb504ba0336ff3680cbffc9a03289f3a80ccd04aa030ad92c8059406705a1f90a280c5accf2031e730f90564062ffe69018f7f924062e6e71018adf944062efe6101867b9040612527e018bdc978069c026e01866c8233a9c0308013b00c3004ac0315ad3300c30448c032fbf3d00c8ddcb4031f913500c5c5494030b733900c5dcca4031f733100c2294840309c13e00c5accb80309b33600c76cc98031d413a00c2acca803162b3200c59ac88030b2b3c00c262cb0030a213400c7a5490030b553800c2a04a003097d3000c5ea4800308ed1fffc557470ed2fff8bff8dffe3fba27ff938f8effe5c422bff8aff8cffe3dfe23ff8b9b8f7fe2bde2dff8adf8d7fe2efe25ff8fdc8e7fe19b229ff84678c7fe5f7e21ff8b148fbfe635e2eff992b898b26dff0cf1137fc2fec75ff17fb157fc7c6c65ff169b117fc576c79ff0a47167fc26b469ff1ead127fc7b34627d38ff8bff8a3fe2f4e30ff8b33883fe112e3f7f95218bdfe48ae377f971089dfe15b23b7f8ed68adfe3b06337f85c188dfe2ffa3d7f85be878725aff17ff1abfcf9fc4aff16671cbfc225c52ff169718bfceedc42ff297716bb4f9fe2ffe2e7f909f8d9fe13fe267f85018a9fa74ff15110aac4a9fe6d4e3c7e993fc7dcc2f21227f864285ae278ff31a71a3f4b1fe3db217389a3fc565448ff1ead1c3fc211c50ff1f1b183fc201c40ff1e071fdfc26542a692fbf86088defe3f2227bf8fb98eefe3b662bbf84c58cefe2c3223bf8fd48f6fe2f52324e96dfcde3c16e535bf851687ab24b7f0ab31cdfc7fcc537f0a8118dfc74443c1121bf86008fafe757e2ebf8b4a8dafe104226bf85e082662757f0c01155fc7b04657f0ac104cc48afe108e3cbf8ee38b2fe3d5a34bf8f1a8760a497f0c011c5fc5654517f1dc7185fc5f1c417f1f1b1f9fc5a6c5e7f171b1b9fc201c4e7f1e071d9fc5fec567f0995199fc2cd4467f0a951e9fc5c545a7f08a11a9fc27043a81253f8ad982a02727f15f3149fc26cc1355313f851682e22427f0c011f1fc76b45c7f17ff1b1fceedc4c7f28771d1fca5dc547f265f191fc7aa4447f15a91e1fc215c587f0a0f1a1fc5c3c487f168f1c1fc563c507f1581181fc7e04407f349d1fefc26e45fbf1dc51befc5b144fbf365f1defc2ec457bf092919efc7d8c47bf16911eefc25845bbf33d51aefcfb7c4bbf0a951cefc760c53bf1f6118efc200c43bf25770bcd4fb7e3fba2edf936f8db7e1406335e936fc2dcc75bf1773156fc7dcc65bf16b3116fc26cc79bf1db3166fc57dc69bf0ab3126fc58ac71bf0b2b146fc33ac61bf098b106fc31e47ebf1e9517afc58646ebf0a1913afc77dc76bf3cef15afc5da44941335f8fb188d7e2f223d5f8fc88b57e2a22355f8bf08957e1822395f9fd38a57e13ee315f86168857e13323e5f85498b97e72ee0aba9b2fcc05c3b6d265f8ed68e97e763e2a5f8bd08c97e60be225f97108f17e2d2a2c5f854a8d17e11ca245f94db8e17e3c3a285f85ce85a0a60bf1dad102fc5ffc7f3f159517cfc7cdc6f3f2d4113cfca27c773f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabb2118c2becf8630bfb2e18c261cd86308472618c771ce86309072a18c5a1cc8630a9b2218c751cf06316072c18c2a9cd06369d12418dbb44e06308a92818c7aa4c06315a92018c599cffa308572fe8c283cdfa3168f27e8c7a3cefa3158f2be8c2e3ccfa3178f23e8c5604f7a31f812de8c27b4d7a31db725e8c5844e7a3099929e8c27dcc7a31f6121e8c2584fba317b92ee8cbefcdba31fdd26e8c5a54eba30a952ae8c760ccba32bb522e8c2194f3a31e352ce8c9b5c115969d18600927463b5a71d18b48947463a4a61d18592907463b027ed1842097b463ec21f14b768c30049da31dad3b68c7d8cada317ff3368c56548da344513d68c7bfcb5a309ff3568c225c95a317373968c263ca5a315ef3168c767c85a315bf3e68c5dfcb9a31f7f3668c33dc99a309953a68c2584a9a317b93268d0d4489a31fdd3c68c9c7cb1a32fbf3468c57fc91a36b513868c5a4ca1a30a933068c30b481a309033fa8d5144bea3153537a8c5cd49ea31e1d3ba8c3394aea3151133a8c24748ea31d413da8c5e44b6a30b4119275ad46bb824b518ff09cd4610225351a7a098d4699821790a1a8c76b4faa317ff2ea8ca27cdaa34e0126a8c233ceaa36a512aa8c5a4ccaa3768122a8c5f84f2a31fe12ca8dc604d2a316b324a8c2dcce2a3179128a8c5444c2a36e5120a8c7874fca308e52f28c780c16696e518600939463b5a7651847e959462f32665184b49194610ba7a518ea09694619ca1714b528c76b494a31f633928c5654a4a30a933128c30b484a308ad3e28c2734b8a354513628c787498a30ba53a28c8ddc2e2954518472991462c061534a228c76b4f0a31f632c28c8cc4d0a37f912428c290ce0a316432828c5cfcc0a317cd2028c7d9413e97f918fb197e465c426f918ec193e4676fe7791840182a4aaf231dad33c8c7d8c8f2317ff3dc8d7844b72317ed35c8c7fb49723081d39c8c26f4a7231fbd31c8c21f487230a7d3ec8c2c5cbb23153736c8c2cdc9b230a8f3ac8c7a7cab231f7f32c8c33fc8b230aed3cc8c57b4b323161334c8d8644932317fb38c8c5a6ca3230a47274858646ad2241918b419fa463f8e5e918f4d9ba462c8e4e918f569da462f9a153eab48c7f74cd2316bd2348c5bfcf5231fb92d48dac44d52352912548c2584e5233017047b54a4618026291867890a4615b27c9191989724674126c918ee393246178e749184d6952463d5a64918f8d91246193678918be696246145a68918b8d922462eb670918aed942462d7660918b7d9024617127f1185a497c463a926f118b6693c46173277119c9b95c463e9e67118b4091c465f7e7b119cab96c46125208f6b588c33c4962317a13988c2b64a62323313188ce82486231dc73e88c2f1cba2309ad3688c7ab49a231f1b3a88c326caa230a2d3288c5c6c8a2315db3c88c5aecb22333413488c2e24922308f73888c2d24a2231d493088c24a482230b993f08cbefc3e9d5e1186009b8463b5a4e118bff9d84687c256118b12998463a4a461185929e8462e4a5a118b0e9a8462dce4a11866b9c8462dae5211860798846133e421185cf9f04610be5c11862f9b0463b024c1184209d04648ae5411b808990463e2a44118b8a9e0463fba58118b5e9a0462cbe48118fdc94042e02336ff143b540463ec660118b48900462f427fe1856c97f8614066fe19e2b93f862b0677e1b1f095f86176267e1849491f863ec27be197df96f862f366be18f2792f863e3673e18fbe94f862e4e0a92b1f0cb79c2ced43e18fb19f7862ffe5de196bf9b78614264de18b499d786dec255e18bd099786cdc245e18f9b9e7862b1e59e195219a7865a8249e19b7f9c786513e51e18bff98786adc241e19ebb9fb863b5a5ee18f8a9bb8668fe4ee184ce9db8615ba1e1cab70c5ffc6fed66e1aa7091b8689c27ae1a17096b8695c26ae19b7f8e10295c30c013970c33c4a5c31e513170c2544fec142e18b6d9f3863db65ce18b4d9b3863d364ce193409d3863ff60a94aa70de384c9c32e212270c25846cbd78e186009638619e268e184a392386548670e18f8d943863ca260e184a89038619b67f618ab897d8612c21796b7b0c20049ec315ad3bb0c5ffcaec338ff33b0d69848ec31e253db0c5494b6c30ad735b0c283c96c31d9f39b0ca90ca6c32d4131b0c915c86c336ff3eb0cb884bac33b7f36b0ca27c9ac31ec53ab0c5b64aac3334132b0c593c8ac30a773cb0c3044b2c3092934b0c7e4492c3177338b0c26cca2c30b2b30b0c2d5482c31d553f30c59f4bcc30b4d3730cf0dc9cc309ad3b30c311cacc30c9b3330c7a9c8cc309533d30c570c3b9d5a6186009a9862ffe4a61b3809c98681025261acd09898610ae4261852b9f1862e1e5c618b479b1862b1e4c6185c79d1862b0254618fc099186693a44619b2f9e18648ae58619b7f9a1861372486185d89c18612525061b7d0981863fba406197df9fe8613ee5fa18fbe9b882df431f6327d0c5a44ef430b832bd0c59f4cf430a5323d0c7df4f74309ad2dd0c27dcd7430a4725d0c3044e743169b29d0c7e44c7431f9b21d0c2dccfb4317732ed0c5accdb4309b326d0c58aceb430b2b2ad0c7a54cb430b5522d0c2294f3431f610b4a56686180269a18678926862ffe71a1a71094686186e61a18e9b906863e6e7ea184c097a862f026ea186849ea829d431dad3b50c5654ad4308653350c78748d4308e50b8a5ea863b5a5aa18fb19aa862b2a4aa18b489ca86f24252a1956a98a869a4242a18f8d9f286128e5ca19dbf9b286178e4ca18be39d2863f8e54a1864d992862d3644a18f4d9e28614b658a18b5d9a2862df648a18fcd9c2862db650a18bfd982862c8e40a18b089fc86135a5f2185a69bc8614a64f2185669dc8686425721845299c8610ca4721842e9ec862f325b218f2b9ac8618224b21925b9cc863f225321849498c865dce1796a190c5a44fa4316952e90c9adcda43397b0fb0534863ec675218423954863b8e652184d69148614a60b82bc90c7d8cb2432e213490c32f49243173d3890c251ca243) (ReplayFast.packedGroup 6 0x5bc98fff9af26a7924bc98bbb9cf26109a0b7ea9e4c5e34c7930b8d0f7b50f263ffe7dc985a6977263e9a6dc984a993726118615debae4c5ffcab9309b532e4c2ad411bd45c98b4d9e7262a4e0b62ace4c5ea4150169c98fd4823b29393097d064c5c7262b9a0a34a8e4c25f411d961c986789072641c27ec999a089432bd9315db3764c2f6c9d931f1b3b64c5a6cad930cdb3364c2a6c7cf146c984009eb262cc25ac9843082a02d5930c012564c76b4e59317ff2964c22a4c5931ea92164c26a4f99315a92e64c599cd99308572664c295ce9931ff72a64c203cc9930a0f2264c5c3cf1931f0f2c64c5a3cd193158f2464c2e3ce1931f812864c27b4c1935f492064c7f14fe931dc51a4e57d2611b26f49a9c493d263fba77498b5e95d263f1e67498fdc91d26e7127b499a4e96d263e8a6b498b629b52296931f6339a4c5654a6930a53057e58d2619e243498aca9f5262d225d498ea485842da930cf126a4c7d8cea9315952aa4d9924ca931e5922a4c26ecf29315bb2ca4c7c6cd2930c9b24a4c2aece293084728a4c7b1cc2931dc720a4dbe24fc931ddb2f24c26b4dc931ead2724c560cec930c132b24c58b4b51166498678919262d227a4986819692618066a49b7c4929263e3672498f2d94926137662498b2c909262a227c498548971263f926c498f5693126188e7449864d951262d7664498acc9112613ee7849860896126ff12684997df92126172270498b309412610c2604985b990126593a24a0bfc4c24a4bf1332a70edb5be26108e4f8984d69de263d5a578994ca99e2619e247898fb19ee265e6e5b898b489ae2612b64b898add90422e7134389067854e2619e26389b2c490e263a527d898b949762617126d898eed936261936758984ad956262b767108b2c4cd2748b131f453cc4c5b14b3130cf134c4c56549313450938c4c300ca313728930c4c7c6c83130abb3f44c211cbd131ec73744c771c9d134d213b44c26b4ad131ead3344c2e0c8d1336b53d44cadb4b5130afd3544c2e2495131d4904cc5ca2611e25289867898a263ec642898b489f2263cb65c8984dd9b2262e4e4c898b2c9d226152654898a8899226152244898fa49e2263f9258898f569a226188e48898b239c226193650898f4d982262d7640898fe39fc26558a5f0985c19bc2613ee4f098b3e9dc2618225709b98499c263b22470985c89ec262cc25b0984309ac263c524b099a5b89282e61308f12984c2dccc61317732184c5accfa1309b32e84c7fccda131d8b2684c212cea131e092a84c2464ca1315f9044c514263b0679098f2c964263b8e69098f8d826ea92131633132b5c4262d2251098662984263a524109854885962fc130cd52f04c2364c8116e0986789382617f67609b6049c042ac136a090678598263b5a46098fb19e82612065a098f019acc2d4131d472504ca90ce413169b2904c74a4c41317291d2b5082619e27c098ee39702648ae6c098f8d930263a5274098b94950262bb60b88b204c33c488131f633c04c5ffcb0134bf13404c25349013154d3804c7c3ca013089f3004c26fc80131dbf3ff8c21fcbfe308ad37f8c211c9fe316473bf8c7c6cafe31e9b33f8c251c8fe31fc73df8cb884b7e30ad935f8c280c3b054bf186789cfc63ec653f18bff98fc690e243f1867c9f7c615f25df18b7c9b7c63df24df18fb39d7c616ae55f18fab997c62fee45f184079e7c618de59f185379a7c63dde49f184f79c7c63bde51f18ff7987c6103e41f186449fbc63c265ef18a899bbc615b276f0a778c25f416a976f1aeb899bc2ade30b4d0baa59bc6140646f186009ebc62b5a5af18ed69abc63b064af1925f9cbc63b8e52f185e398bc62f8e42f186729f3c611ca5cf18f8d9b3c619364cf18b4d9d3c62e3654f184a3993c62d7644f1853d9e3c62ff658f18ea09a3c63c3a48f1944f9c3c6437e50f1848e983c62f4240f199a09fdc62d825f7185279bdc618ee4f7186089ddc6125257718bdc99dc63f22477197df9edc616e65b718b599adc62cd64b7184769cdc6187a5371850f98dc62b9e43718b619f5c612f20c38aeb8c3004dae3159526b8cb884eae316bd2ab8c32f4cae3173d22b8c251cf2e315472cb8c5d1cd2e33a0924b8c7c6ce2e30c9b28b8c566cc2e30abb20b8c2fecfce31ec72f38c771cdce31f5b2738c2cecece315bb2b38c25eccce30a272338c266cf4e30a032d38c5564d4e315832538c2244e4e30afd2938c7504c4e33abf2138db1c4f8e31f152e38cdb3c4d7d6c718fb2931c6126a74718651951c63d5a647185e2911c63e5278718ad8961c63cb26871913f827a290e30c013838c7d8ca0e317ff3038c565480e357913fd8c28a4bf6309c537d8c7f149f631d293bd8c7ca4af63172933d8d24c48f631e413dd8c2504b763085135d8c5e9c97630c5739d8c2b5ca7631d3731d8c2cdc87631f373ed8c2adcbb6316b736d8c26049b6317813ad8c5e5cab637d3132d8d0ac48b6363313cd8c7f74b3632e2134d8c251c9363154738d8c751ca363096130d8c5ee483631f1b3f58c326cbd63169b3758cbefc9d631dc73b58c241cad630a073358c229c8d631e573d58c2654b5630a033558c560c95631f7d3958c2a4ca5630c2d3158d8c042a6942b185fd9f2c6da6217faae58c76b4d9631f632658c2394e9631e1d2a58ce824c96309472258c7c6cf1631dc72c58c760cd1630b832458c78d4e1630a530456542c63f3a1714b058c76b4816367313f98c760cbe631dc73798c7c6c9e6309473b98cea7cae6308e50f0e59cc63b5a47318fb19ecc610065b318bfe9acc615264b318f0e9ccc6114e53318b4d8751ac66316912198c7d848a617d318bcd974c63f366d318f8d934c62d36753184a3954c62e4e65318be39fe428a636301054a5e4c61526593184e69a4c6185a08aca498c3004e2630cf12898c76b4c26317ff2098c5654fc6316912f18c2e24dc6315db2718c776cec630bdb2b18c5f6ccc631fdb2318c7c6cf4630c9b2d18c5a6cd4631e9b2518c566ce463179b2918c316cc463))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cd98b4d9b3662bb64cd98fbd9d366144a54d98e9492662c9b31fff226cc26d4153d78d98fff96366197e68d98ba79236616fe70d98f5794366145e60d98b5e90366ca527f59864297d663ff26f59bdac93d66144a77598a9395d662d361f7ab3acc78748eb31ffd0eac5ed663ec65b598eb19ad6616c64b598a919cd6616465359be1497f22c6b308f121acc2accfab315b32eacc5accdab31db326acc2dcceab30c0b2aacc7824cab3162922acc5c442f2179598fff96566eb920b5eb4acc300c1865495984769c56614d25159847483062c2b3080120acc7fccfcb30c0b2f2cc5accdcb31db3272cc2dccecb315b32b2cc5e44ccb30b1105405196610027a598478969662b5a6a59b3cc92966f5327259ba2c949662f2262598b149096664ae7c598f049716614326c598ff9931669e3236c0ba2cc23c4a8b30b11322cc5c447781445984009e16611e258598b359a16612d648598ab59c1662d6650598ed99816610e6405985b99fe6618165f998fd99be663c124f9985409de662c5257998e8885e42cf336b9925cc51e6618ba7b99849396e6619361f46b5cccba342b594b9984009ce66913253998b1498e66f53243998bc89f6663a225d9985409b66615664d998f599d6662d66559984d9996662e1645998b459e6663f96599985e59a666a9321618a4ccc5ca4171171998bbe94666117a0b82b0ccc33c483331f633f4cc2534bd33154d04565ba663ffe4e998f579da6614065699864287562cd3315ad234cc2eb4b1317a99840096a6616e66a998fb992a66649e72998b5994a663b666299855290a6615667c9984c59726618566c99840a9326615027499859082862a93315ad324cda064893315ad3c4cc23b4b1330aa5344cc5d941029489984009c26611e250998ad69826664ae40998f049fc6614325f198ff99bc6648b64f198b599dc6616425719847499c663f963d5ca38cc329414297b198ad696c665d1a7518b58cc23c49633166b398cc25aca63316b3318cc76cc86330b733e8cc302cba331f91368cc58a49a331e290f045d4668a3255198b14994663c527e18a28cc7e44f2330b732c8cc5dccd23316b3248cc26cce233162b288cc59acc2330b2b208cc7a54d4317e1984009786611e26e19992b938663c127619850c958663fe66619922d918662d667a198f109686616e61d90b50cc56b494331f91390ccbefca4330b73310cc5dcc84331f733e0cc5accb83309b3360cc76cc9833162b3a0cc7c2ca8330ceb320cc262c883316193c0cc992cb0333cef340cc2eb414d148199ae88ea7ae0331d83280cc2e0cc0330803200cc5ff4ffd3167d2ff4d5bc4fad16fe9859e93fa6117a1e1cbbf4c56b4afd3083d33f4c58f411d947e98bb482862f7d31f7d054956fa616821d40b5f4c7d8c97d372a939f4d59a4a7d316d931f4c214c87d31f633ef4c211cbbd30c4736f4c7c6c9bd30c9b3af4c5c9cabd309c732f4da0a4152545e98ad69e7a62ec659e98b319a7a614c649e985a19c7a63a8651e98476987a618460812a0f4d24242ec57ee98ed697ba615b26ee9850193ba62b0676e98ec195ba668fe66e98f4e91ba63dba1e1cbd74d59a4b5d30b633574c249c95d315273974c326ca5d3169b3174c291c85d31ead3e74c30b4b9d30a2d3674c33c499d337370fb15d3a612f654e985138de72c9d308012274c23c4f1d315ad2c74c5d8cd1d30c992474c7e2ce1d3164b2874c5accc1d308732074c58acfed3172b2fb4c7d54ded3152527b4c7934eed30bbd0f4a55da6180267698ed691da63d824650bdb4c26b4b6d31ead35b4c30b4b9514b698b509cda63eca53698ea098da6176a43698b6085dd2fad30cf12eb4c76b4dad31f6326b4cedfcead31e1d2ab4c2a4ccad32a1722b4c2a9cf2d309ad2cb4c566cd2d31d2924b4c5ca4e2d31fdb05c4545a6100261698ad9905a612d67e698540979a6b052262cb734d60a49cd3262d19275d9a62d660b72ab34c7d8cccd37fa92334d4ea4f4d358692d34d71a4d4d3349d2534c26b4e4d31dc52934c211cc4d30b832134c7c6cf8d31f9329f0571a619e26c698fb1931a63f8a74698e94951a62e52646985c1911a6171278698fc98f35ab0d30cf13434df6a490d30a473834c5a6ca0d315273034c2d8c80d31dc535f85fea610065fa986169bea63b064fa984569dea63b8a57a98b6c99ea6188e47a985239eea619365ba98b4d9aea6138e4ba98a939cea6d0520b62a9d4c33c4c7535ea921d4d16a4fb5309ad2ed4c2f14db531d2926d4c5ca4eb530b632ad4c2e24cb533fd10f13516a63ec679a98423966a6148e69a98f8d926a62d3671a98b93946a62a4e61a98549906a616c67ea98ee28edfabd531dad3754c7d8c9d5372a93b54c7f14ad5309ad3354c211c8d531f1b3d54c5c9cb5530a933554c7e4c95531f431a1b5caa63b5a52a98ec198aa6170642a99dbf9f2a63b3a6730ae54c2b34d9531f632654c9b5ce9530a932a54c74a4c9530a2d175b512a6108e78a98623962a63e3668a9864d922a6160e70a984438eb52a15308393054c79ec81531f1b063d5fca618025f298ed69bca63a4a4f2985929dca613ce5729844f99ca63c3e4729b70485c52f6530cf12d94c7d8cd6530cf92594c5be4e65315cf2994c287cc653156f2194c25e4fa531ec32e94c20e4da530b632694c29ecea530c9b0493554a62d361526b294c59e48a5309790f675e4a62bf259298ba89a4a63e9a492986389c4a6149251298af9984a61366090aa094c58c43e417e298ed6978a619866e298602938a616c676298f13958a6124e66298f8d918a619367a2984a3968a614f66a298f53928a63c3a72298f1c948a616fa62298ea8908a687920a48be14c76b4b85317273614c229c98531f1b3a14c5a6ca8531e273214c751c88530b633c14c5b0c3c39582991f4856b2d0531dad2414c7d8ce05315952814c304cc05308032014c5a0cff931d9d057e57f2619860a92b7e4ccd04513d4fc996df823b2ef9309610bd855f262ffe67c9865991f26116615febde4c554c1025) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff39a2c7ffca68b0ccb31a2c546c868b09331e255f516194a7c44aea2c257411d96d45840093516c6b26658baa2c2004aa8b15ad32a2c7e448a8b6b193ca2c2dccb28b177334a2c7dcc928b16b338a2c26cca28b1db330a2c2acc828b162b3f22c29ccbc8b0b2b3722c30ac9c8b0a153b22c7f94ac8b095d3322d51148c8b08ed3d22c5474b48b171d3522c2d54948b1e953922c5994a48b0a813122c3304848b1f513e22d3114b88b0c3f3622c2c343e7d4c4584c69d1163e1a1edeaa22c77fcc88b1f0d059f511162a3a0b54bc22db46411e158458ad69a116eed21762a422c76b4e08b1f632822c7fb4c08b081d2022c26f4ff0b1fbd2fc2c21f4df0b0a7d27c2c7c4cef0b08932bc2c2c5ccf0b1f1723c2c54dcf70b0b372dc2c5bbcd70b1e9f25c2c5afce70b0aed29c2c57b4c70b161321c2c8cc4fb0b3a092ec2c771cdb0b0bc726c2c5f1ceb0b1fc72ac2c7c6ccb0b0c9b22c2c5a6cf30b1e9b2cc2c796cd30b175b24c2c576ce30b1d3b28c2c26ecc30b0a5b20c2c54ecfd0b16bb2f42c75ecdd0b15872742c5b6ced0b08fb2b42d77e4cd0b6885244251a1610227a858fa696a162ea20a48b542c935c2a7d4a8584009ca1611e2528585b998a163ee642858b599f2163b665c8585599b2163fe64c858ef99d2163c12548584389921618e244858b189e2163ea20a80ac42c5d4418e168858b86854fa910b09ad3842c7ab4a10b0b4d3042c5734810b53f93f82c56bcbe0b7b053782c7d149e0b0c013b82c7964ae0b15593382c268413d147059d3f82642f60b0cf12d82d1fe4d60b52052582c23dce60b09292982c76e4c60b4bf92182c2e24fa0b265d2e82c5e24da0b1d492682c2d24ea0b16cd2a82c3414ca0b0b992282c2f7cf20b1f4f2c82c7d64d20b0c112482d4414e20b08b539fc5441611e261058fc89041616e67e058fb9978162d666e058ed9938163fe676058685958163be666058f04918163c627a058ae49681610e26a058bd8928162e227205863a892daa40b0cf13102c5654840b48053e02c2424b80b08293602c5f24980b09cd3a02c2894a80b1d713202c5f44880b0bd13c02c2414b00b63493402c75a43b31480586009c01619e250058b4898016171240058aa49ffe63ee25ff98eb89bfe619424ff98ed89dfe62f9a57f984f499fe615220958a3fcc33c4f7f317a12dfcc2584d7f3350d047b52fe6105a153eb9fcdda443ebd53f9864298fe62ab243f9b6fc9f7e618f21e2eaefcd536419e16df98678937e64cba75f98fe487ab2abf31db732fcc7ca4693945f98b5a97be2f3f315ad2cfcc23b4d3f30a6924fcc2374183171f98fff947e6102a61f9860a907e6194a090cbf7cd25642b595ef98fb19bbe63ffe4ef9b81c9dbe691f256f9865999be62b8a46f98a999ebe616665af98f999abe615064af98ebf9cbe619de52f9865f98be62e9e42f985af9f3e616fe5cf985499b3e63f724cf9ac149d3e62e4e54f9ba2c993e63e3644f9bf1c9e3e6157658f98b0c9a3e617521798a47cc2004e1f31fff287cde564c1f364d9207cd8d64fef30a812fbcc2884def30b1127bcdf8e4eef367792bbcc26d43afd6779840091de611e27b798ad696de62ec66b798bff92de63ffe737984da94de62a2e63798f1b90de6191e7d798677975e6197e6d798ba7935e6e5727579aedc955e6145265798b14915e6125279798ea2965e62c8a69798f04925e62eee71798ff9945e6101661798b59905e613667e798b85979e62bd66e7984b9939e6115676798535959e62dd66679ba3c919e63d5e7a79a8dc969e6b0526a798b0c929e6143272798590949e611d262798517909e614d27c798ffc971e6ec726c79864e931e62b9a7338ba3cc56b4a8f31dad323cc7d8c88f31fff3c3cc5da4b0f3355d343cc7fa490f35829383cc5c74a0f30ba9303cd6f2480f308ed3fdcc2974bf73165d37dcc25749f730a353bdcc7c84af730a3133dcc83848f732df93ddcc2f34b773169b35dcc78749773155339dcc7aeca77308a731dcc5df487730a933edcc58142f315db984789b6e6c2b24db98bc89d6e63c1255b98fb9996e63b6645b98ef99e6e6d37259b98adc9b2e2d37361b924dcc7ee4e37317b928dcd6f24c07161b9a75c906e6c0727eb98bfa97ae6b7926eb98b18821c29d7308013b5cc56b4ad735829335cc58648d730a193d5ccc93cb57324db355cc548495730c9d219c5cae63ffe52b984dc98ae6b17242b9b65c9f2e63d5e5cb9863c828bad97315ad265cc5da4e9730a192a5cd9ce4c9731fe9225cc5c74f17309650476562e611e268b98fff922e62c5270b98494942e63c1260b98bbb902e63fe67f398abc97ce614f26f398b5993ce616fe77398f5795ce6b052355cb39cc23c48e7361593d9cc5e44b6731e09359cc2dcc9673153122805cce63f465339851a98ce63ea609fca19cc23c4fa7361592e9cc5e44da731e09269cc2dccea731f732a9cc5accca731db3229cc342cf27309eb2c9cc7facd2731deb249cd07a4e2731fa3289cc588cc2731f05209cc77342b917e3984c5978e664ae6e398ed9938e62c52327ebb1cc3004ac731dad331cc7d8c8c730c853d1cc2894b4730b7b351cc5dec94731f1b391cc326ca473171b311cc251c847317273e1cc569cb87316bb361cc7504987316693a1cc5e64a8730b03321cc5df488731f7d3c1cc7874b0730a93341cc7c8c18654839bb3485e42e0731fff281cc26d43cfd60398400900e63ffe7fd9bcac97f66c6b26fd9854093f66144277d9b26c95f66136a67d98a8b91f663c6e7bd9864796f6619de6bd9865f92f662e9e73d985bf94f663d5e63d98b5e90f662cf27dd986429776618026dd98478937663ffe75d98b4895766145e65d9bc6c917663ff279d9bdac96766145269d98f1392766124e71d9b0ac947663e3661d9864d907663c127ed98b8d97b663cb66ed98b5d93b663e9276d98ea095b66152266d98b3491b662f327ad9858196b662efa27fcb56cc2d7413f94ad986789cb663ff252d9bdac98b663c4e42d98a939f3663e36) (ReplayFast.packedGroup 6 0x5a558ed69a9563ec64a558ec19c95617065255a62a9895616c642558eb19f1563b3a5c558fc99b1562ba66b30a62ac789ce8ab1f1b2a2ac251cc8ab17272812511563b5a7855867696156fb2a68558ec1921561706705585fe941562bba605584ee901563ac67f958f1397e56124e6f958a9393e563e367795864d95e562d366795854391e56170e7b9584a396e562e4e6b9584e392e56148e73958efa94e56a84a6395859690e56969208acbecac76b4bb2b1f6336cac56549b2b1dc73acac2f1cab2b17c732cac7c6c8b2b0c9b3ccac5a6cb32b172734cac5bec932b17fb38cac549ca32b0b6330cac758c832b1e233f4ac7774bd2b0a93374ac5c549d2b08c304325da5619e256958ed699a563ec64695ad929ea562df25a958f7c9aa563c264a958a899ca56aa2a5295b38a98a56fe2a42958ee39f2562f8e5c958fe39b2563e364c958b4d9d2563d36549585c3992562ff644958a939e2562c8e589585b19a2563ac648958eee9c2563a4650958b8a98256165a40958aba822b2fe2b1dad2f8ac760cde2b0b83278ac2774ee2b6c152b8add1943ac567158ed691c562b2a7b15aa3296c563b066b1585c192c56d82a73158f8d94c5618b66315849d90c5615767d1585fd974563d8e6d158f139345616c675158ece96392aa2b0c01328ac76b48a2b15953c8addf94b22b1d83348ac2e0c922b6c15388ac7c6ca22b0abb308ac2bec822b0bfb3f0ac7b1cbc2b1e27370ada6949c2b0b633b0ac758cac2b1d9d330ac27748c2b0afd3d0ac7874b42b21bf350ac551c942b0865390ac326ca42b1695310ac5c54842b15fb3e0ac5a84b82b0cf50b725b056128e6814a60ac76b4e82b15dd2a0ac2774c82b0a95220ac758cf02b1ffb2c0ac7a6c3a4d68158ffe920563b5a70158f0e940563b3a60158bce9005616c67fe5849397f9619366fe5853d93f96107215cebbf2c76b4afcb159533f2c771c8fcb0bc73df2c5f1cb7cb1fc735f2c7c6c97cb0c9b39f2c5a6ca7cb1e9b31f2c2e1c87cb09473ef2c561cbbcb17fb36f2c549c9bcb16473af2c2734abcb0b6332f2c758c8bcb08ad3cf2c2cb4b3cb1d2334f2c33d493cb50b10f0e5c796f74a51e5b2b2987962d7a41e586789fb963ec65ee5a9b29bb963df24ee58fab9db963c2656e58ab799b963cde46e5a5729eb96a8ca5ae58bfe9ab9611ca24bea572c5654e5cb1d832972c2e0cc5cb17fd2172dc394f9cb1f1b2e72c316cd9cb093b2672c2aece9cb0bfb2a72c7b1cc9cb1e272272c2d8cf1cb0ac32c72c7b0cd1cb0afd2472c86fc572d70e58600943963b5a60e58b8d90396160e7f6584a397d963c3a6f6585d293d961586776585b195d96124e67658e9391d9619367b658f4d96d96110e6b658ffd92d962d2a7365a5b485c52a6cb0c0131b2c5a4486cb5b253eb2c2604bacb178136b2c275c9acb1dd73ab2d0ac4aacb7d312f32595961802456586789e5962d22596584c49a5963d02496585c09c5962fce51658ef39859685624165be989f9962d7a5e658fb098192dccb0b832732da994eccb3b7f2b32c7e4ccccb09472332dd19416c57a658bfe9699611ca0b34b532c76b494cb1f633932c760ca4cb0b833132c200c84cb67313e32c7674b8cb0a933632c2d8c98cb17273a32c7c6c3c4d54658ed6991963b8e44658be39e1963e3658658b4d9a196128e48658a939c1963c3a5065856182d8ac0cb1dad2032c5a54ff4b0a952fd2c2e94df4b08e527d2d72c4ef4b1e1d2bd2d9cc4cf4b24f504a351e962d2246a4bdd2c3004b74b0cf135d2c5a44974b17b539d2db694a74b098931d2c7a04874b0b813ed2c205cbb4b76a50ef35b69619e24da58fb19d696a34a55a58f7c996963eae45a58f099e6963cde59a58b5e92292d34b159524d2c261ce34b08473d9254696180261a58b4890696b64a7ea584c097a962f026ea584eb93a962fae76a58b5e95a96856266a5be9891a963eca7aa58fb082a52b54b1dad3552d8664954b16bd3952c211ca54b0a473152c591c854b1f1b3e52c5a6cb94b1e9b3652c251c994b15273a52c7f1ca94b0b633252c758c894b1d833c52c2e0cb14b1d9d3452c27743c3948a58aca9c296140650a58ec1982965f7640a58aac9fc96178e5f258fe39bc96497e4f25849a9dc96193657258f4d99c962b0e47258b239ec96139a08acad92d77e4d64b15db2592c7c6ce64b1dc72992c789cc64b16bd2192c7d8cfa4b1d832e92c2d8cda4b1d632692c574cb8d17525860095496f84a0cf0b292c576c8a4b0bdb3c92c7f6cb24b1f1b3492c5a6c924b159b3892c771ca24b1d473092c2a9c824b1d833f12d409417055e25845a9b89611e24e25846c9d8962f72562584389989613e646258ef99e8962d665a258ed99a8963fe64a258fb99c8963f2252258bc898896102242258b8887822f84b15e12e12c7784d84b1de72612c280ce84b2fbb0aac550963b5a64258fb191096e33278258f0e960962d7a68258ec1920961706702585fe9efa2a04b1dad3012c7d8c804b0c033fe2c7ff4bf8b3d7f05495bf163ff20a24a7e2c28b4ef8b0c910b9a55f162cbe67c58f868747a8f8b17ff2da25ef16190a0a24ade2c2e3417fd6bc58ad692f162ec673c58bff94f163aaa63c585aa90f162e9a7dc58ade97716113a1d7cb6e2c22d49b8b17110ac85d716171a55c58f46830facb8b0c1f22e2c263412dd79c584009671611e269c5ab6292716150271c58530947163ea261c586389071613e67ec58af997b162d666ec584d993b163fe676c5848595d12ad8b08f13362c2acc8d8b15b33d62c5accb58b1db33562c782c958b0c0b2ba25cb162e3652c5854d98b16133642c58f8d9f3162d365cc58acd9b3163b8e4cc584539d3162e8e7f90aa62c5dccc98b4a852262c26ccf18b090b234256316100268c58478923163fc270c584088e402a18b0a933062c7df4173140c585c69fd162e1a1f3eafa2c2004de8b25bf047853d162d3677458be38760aae8b46850f0459d161a1615c8a3a2c5ffcf68b0b8d0aff56d162bfe6b458f86874fa968b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a08b5c6c33c4971b0a2539c6c2814a71b0b8931c6c20b4871b0c293ec6c7ab4bb1b35d10b1d5b6362b5a4d8dbbf49d636182a558d850a9963614ca2d0ca2c6c27ccf31b1df32cc6c5accd31b1db324c6c7dcce31b08d93d06546363afa08d4b0c6c2f3460b9418d846c9fa36d11a5e8d85b99ba363ee64e8d8b599da363b66568d8f9599a3618d6468d8ef99ea362f725a8d84009aa362b5a4a8d8fff9ca3610e2528d863898a363ea2428d96009f2363a425c8d85889b236179a4c8d851a9d23660ba548d85d6992362cba324ea246c30442e31788d863c962361262172eb446c2004911b15ad3846c7e44a11b17913046c7f84811b0c113f86c2c44be1b2c013786c2a049e1b16b33b86c7accae1b1fb33386c27cc8e1b170b3d86c5a2cb61b15eb3586c26cc961b08733986c7bcca61b156b3186c5ee4861b08713e86d2d14ba1b17313686d60a49a1b16193a86c2864aa1b0a693286c54e48a1b0c9d06315e4362e1a1d6eac86c2f6cd21b65252486c5a6ce21b1d4717105443616f6610d847d904363e367e0d8f4d97836128e6e0d8b93938363f8e760d971090492ac1b16b33306c76cc8c1b1f733d06c7e44b41b17913506c7f84941b0b1116005c836e44a08f0a906c7e44c41b17912106c2044f81b171116005703610026c0dbe2293036194a740dbaa2950363fc2640d840891036c6b2780dad7a960361502680d8fb9920362cca700d8ed99403618566a74b006c2004801b08f13ffac7f84bfeb081137fad85649feb63593bfac7824afeb0a8133fac58c4bc4947f586009efd63b5a5bf58e929afd6164a4bf58b6b9cfd6113e53f5abe298fd69dea43f584bc82f3afbeb1f632efad9364dbeb16bd26fac5c54ebeb0bfb2afac5feccbeb1f1b22fac5a6cf3eb17272cfac291cd3eb17c724facac84e3eb1ead28fac26b4c3eb0b8320fac58b451757ef58f9a97bd6116a6ef58b5e9fca29deb16bd267a5dbd63fc256f5840899bd688b24658a37ac7ad4f5eb420905c156bd63f226af58bc892bd63fc26d44b97ac7d8ca5eb1e27317ac549c85eb1f1b3e7ac5a6cb9eb1727367ac7dec50d14cf58fb19d3d6c9b254f58b8a993d617f644f58bfd9e3d63ff658f58f8d9a3d62d3648f58f4d9c3d62e4e50f58523983d6564240f58e939fdd6135a5f758f569bdd616c64f7584298a5b2eeeb0cc52bbac2714ceeb0bc523bac74a4f6eb17292dbadf5d4d6eb09e725bac5b5ce6eb0a6f29bac227cc6eb57c521bad9364b6497d7584da9b752baeb0b690eac5b5d63c3a4d758bbe995d2eaeb16c30617555d62c221798b2bac7d8c8aeb15db3cbac7f6cb2eb1f1b34bac566c92eb1dc738bac789ca2eb0aa730bac7a0c82eb0b633f3ac758cbceb15d3373ac7d0c15254e75860182a4aeceb17732b3ad2a14cceb09b3233ac2044f4eb1f4d2d3ac2cac11a96a758406929d6194a1fe4b93ac3004a4eb1595313ac5a4484eb0b993e3ac5664b8eb1dc10b085b1d63b5a4c758aed9d1d63bb654758fed991d63e364475864d9e1d62b3658758ee39a1d63c4e48758ed39c1d6154e50758eb1981d6ff6a407584ee87a0aff6b1f632fdac2c0cdf6b1f7d27dac2a4cef6b1e23061955ed6180267b58f7491ed63ab27bb58ad085f72b76b1ffd35dac2f743ab14bb58ed69ced63ec653b5b35a98ed6e36a43b5b8cc9f6d63b065db585c19b6d63c3a4db58fbe9d6d6128e55b58ea3996d63e3645b58b4d9e6d63c4e59b584539a6d63ac649b58ae982a4ae36b1dad28dac771cc36b0bc720dac7c6cfd6b0c9b2f5ac251cdd6b16bb275ac7874ed6b09992b5ac5e74173166b58fb191ad6a96a7ab58ee396ad6178e6ab58be392ad63e3672b5864d94ad62d3662b58b9390ad62d767cb58a93972d617326cb58eb1932d63efa74b58f1182a4aa96b1dad325ac7d8c896b1d833c5ac2e0cb16b0bfd345ac2774916b1f7d385ac758ca16b4c650549582d6bbf240b58aed9fcd63e365f358ee39bcd63c4e4324a79ac5ee4aa6977358ed695cd6148e67358b2391cd62d367b358f4d96cd62a4e6b358fe394f52966b7935399ac5654a66b1691319adc664866b177d3e9ac2f1cba6b0c9b369ac296c9a6b16bb3a9ac5844173155358608994d65f7e4535b58c9ae62f26b71992c9ac5df4d26b0969249ac2f1ce26b24730acc544d611c261358bd395822826b1d793f1ac7d9cbc6b0b57371ac5fdc9c6b0c6f3b1ac7bbcac6b1fef331ac23648c6b17b93d1acbefcb46b4519351ac7f84946b0811391ad1164cf3152358ed6988d63ec642358aca9f0d6806a5c358ee39b0d6178e4c358be39d0d6a8ca54358f8d990d6193644358b4d9e0d6128e58358b939a0d62b0e48358a939c0d63c3a503585b1980d63e867930a01adb9943ec57fd58ed697f56108e6fd5852393f562c8e77d58f8d95f562d3667d58f4d91f56128e7bd58a9396f563f8e6bd5a1ea92f563c3a73d5845e94f5616c663d58ece82e0a87ab0b3d3eeac5ff43b055dd5b292977e2dbab0c0126eac33c4ebab40c52aead6a94cbab16bd22ead2d54f3ab09892ceac7a04d3ab0b8124ead4754e3ab0cd538f2547563b5a61d58b4890756b5aa7ed5867697b56fb2a6ed58ec193b5613ba76d5a60a95b563ac666d58e9391b563d367ad5842d87d82b5ab1dad356ac5a4495ab68d5396ac789ca5ab1527316ac749c85ab1f1b3e6ac5a6cb9ab1e9b366ac251c99ab17c73a6ac216ca9ab1ffb326ac787489ab0b833c6ac2e74f34158d585e6828d2d1ab1dad246ac7d8ce1ab0b63286ac758cc1ab5f55206ac760cfeab7c5505c157d563b5a6f558ee393d562f8e7755aa3295d563e3667558b4d91d5613f67b5584a396d562ff66b55bb2a8787296ab0c0139aac33c4a6ab1dad31aadc79486ab0cd53eaadda54baab095136aac55449aab16893aaac2604aaab178132aad11548aab5a553caac771cb2ab17c734aad519492ab1f1b38aac5a6ca2ab09fb30aac251c82ab17fb3f2ac549cbcab1e1d372ac2d8c9cab1d633b2ac7e74acab1f43332ac5c548cab77e53d2ac248c2dc9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x529da1048760ac53b1fff214ec323cf93b349d2e4ec7ad43c1d6c9d866685552993b1fff3a4ec28bca93b1d67324ed1bd42f9d449d8f5d9e2763ef6589d8be39a2766342489d8fbe9c2762c0a509d85cc982763d06409d862c82892fe3b08232f8ec5c8cde3b0b39045753c763ac6771d8efa95c763c4e671d8f8d82a1a8e3b1dad3d8ec789cb63b1527358ec7c6c963b169b398ec251ca63b17c7318ec7874863b1ffd0f415f47610025d1d84789b4763ffe4d1d8f049d476199a551d86059947610ea451d8ed99e4761982253eac8ec7b54d23b1e95248ec5d94e23b1e2b288ec26cc1795611d8bb19047616aa7e1d8ec987552bc3b08f1370ec5d8c9c3b17ff3b0ec7ffcac3b1d79330ec2de48c3b17793d0ec7de4b43b08f9350ec239c943b1757390ec2fdca43b1ff7310ec7ebc843b086f3e0ec5dbcb83b08ef360ec2bbc983b16ef3a0ec57bca83b0bef320ec5fbc883b1ef13c0ec77c4b03b1ee3340ec2f8c903b0cb3380edb9b4a03b0877300ec7ca4803b09b536765ffb62c0a4e74aff6c7f84dfdb16a527f6c5644efdb39a1040a55fb616ba1f20b3f6c28948fdb1e8518d05efb63ffe5bed863598632d7db1f7d18d052fb6100273ed8b3594fb62ad663ed8b5990fb610e67ded8fe5977b63f666ded850a937b62d4a0a80baf6c7b5416a955ed8bb9997b63ee645edbd4c9e7b6136659ed8ed99a7b62d4a49ed85959c7b6131651ed840a987b62c3241ed85328bacafddb0c052f76c330c12a56eed8b3e82d529ddb0c11044c5dbb6111656edbd0699bb6580246ed8bb99ebb63ee65aed8b529abb613664aed8ed99cbb6102a52ed859598bb6131642ed85329f3b65d665ced867483062d9db0ad92676d53b4e9db088d0eb7553b689da64ed8f3c8273a89db0cf13c76da3b4b1db4d6d12e95a3b619e248ed8fb19c3b64ba650ed930c983b65c4240ed96fc9fdb62d365f6d84d69bdb63d5a4f6d8be49ddb617b6576d845399db648ba476d84198c902f6db2a892db6c58b448b96b6d8b5292db62cfa08d4b9b6da5b4a6db7b5931b6c2a1486db26db0a935f5b619e25d6d92e99b5b62d7a4d6d930c9d5b62d36556d84d6995b63d5a456d95909e5b61052596d8b168aa22d2db1f6324b6ded64e2db152728b6c5a6cc2db0a4720b6c5f1cfcdb09ad2f36ca6743d596e6d85d8939b6c8da766d8b37959b63d6a666d856c971b28cdb56093d36d0824f7e15a6d84009a9b62cd64a6d8ab59c9b62d66526d8439989b616e6426d8fd98cb72f8db175d0bb2571b614066c6dbc86931b6ac12746da10488eeaa8db3bab0400591b6116a446da7169e1b62fea586d856c9a1b611b2606ca436c56b4e0db155d2836c79741671606da9d6901b613727fad85e297eb6b25a6fad860693eb63ade77ad84b795eb6136a67adadd691eb6108e7bada0868591ab75b1ead35d6c26b4975b082d39d6c7f344dad53ad840098eb62ffe43ad8fff9f6b62f725dadac969b6b6181a4dad8eb79d6b612de55ad84da996b6b21a45adaefc9e6b6a55a59ad8ff09a6b63f2249ad8bb99c6b63ee651ad8479986b6136641ad8ed99fab62f665ead85959bab63f564ead86759dab6131656ad8f6599ab6199a46ad85a29eab62f465aad8b0c9aab65f7e4aad84609cab610d2518ca956c2004c55b0cf12156d6cb4f95b16b32e56c2dccd95b0ccb2656c5e44e95b1f912a56c2d14c95b15112256c2c44f15b0c112c56c568cd15b0a812456c313ce15b510d2856d6434c15b6a4d2056c7accfe5b0a052f96c5d14de5b09b32796c2e24ee5b6b8d2b96c2d2cce5b0a312396c26c4f65b17390b9756cb63ffe6b2d863592cb6f41a732d960094cb6179a632d847990cb616227d2d8bd9974b63d966d2d85a2934b62f46752d926d954b64eba305cb296c291c8a5b2b213c96c20b43d59592d8bff9a4b63ffe492da5a29c4b62d66512dbd06984b611e6412d8bd99f8b63d965e2d858d9b8b612660b44a716d0634ec5b096f2b16c5ee4cc5b0ad92316c2004f45b5ccd2d16c307cd45b65c52516dddd4e45b602d2916c2804c45b7c2d2116c25e4139d7c2d84da970b62d7a6c2da2c6930b618e2742db026950b6139e642d8627910b63d86782d8ffc960b6879a682d85b1920b63d5a702d84d6940b6159a72f4b016deb34805b76cd3fe6c33c4bf9b09b537e6c5af49f9b75cd3be6c5accaf9b4b4533e6c7d648f9b0c4f3de6d6434b79b6a4d35e6c2814979b0b8939e6d0f34a79b1ead31e6c20b43add43cd8b239f736ee6a5dcd9d049b7363d364dcd8fe3952d2eb9b08012ae6c7ffccb9b1f2b22e6c31acf39b2c012ce6c2c44d39b093124e6c7484e39b172f28e6c75bcc39b0bcd20e6c5c8cfd9b0a352f66c758cdd9b16fd2766d3d142a4d76cda2c6821c2ad9b15ad3366c28d48d9b0b5d182e5eb362cf25acd8b979ab3611b24acda5a29cb362d6652cd8ea598b36580242cd84989f3362ed21d38ae66d1634d99b08712666c31c4e99b734d2a66dad34c99b08012266c7f84f19b17412c66c2364d19b1f912466c2dcce19b1f732866c5accc19b1db32066c59acfe9b098b2fa6d60a42c316f4d8fb193d36108e774d8ee395d363d5a674d84d691d363b067b4d8be996d36105a26d6b5a6c273c969b788d24265cd36139e534da2a698d36136a434dbca69f536b21a5df8aea6c2dccda9b1f7326a6c5accea9b1db32aa6c59acca9b0c2b36c651536161a1d6ebca6db934b29b7e4d34a6c5b44929b0af338a6c26cca29b177330a6c5e44829b1f593b265f93610025e4d850093932dc9b0b112726d8134ec9b0c4f2b26c7fe4d499664d8fff9193616567a4d8fd596936199a1d54b526c7d8c949b510d3926c2894a49b1e853126c2614849b26d73e26c26b4b89b08473626c591c989b1f1b3a26c7a6ca89b09473226c5c9c889b1fc73c26cb884b09b0a933426c7df41705484d8b689c1365802504d8b59833cac09b08012026c7d64ff1b0c112fc6c7e44df1b0b7327c6c5dccef1b16b32bc6c26cccf1b2c0123c6c212cf71b17410b8c56e36542e) (ReplayFast.packedGroup 6 0xa813c81c56ccb2071db33481c302c92071e093881c5e24a20746033081c2e2482070bdb3f01d7b24bc07169b3701c2a6c9c0720e13b01c5ac4ac071d413301c7744145d46038fb19e80e3d0a5a0386589a80e41c24a038b4d9c80e3c7652038fbd9880e114e420386149f00e144a5c03849697e72d80715ad2601c7ffce80716612a01df5f4c80732572201c5864f0070a192c01c21a4d00708ed2401c28bce0071f692801c7fe4c0071eaf2001c3214fffb1eb12ffec2894dffb3c050fbd53ff6edfa77fd858895ff62e2267fdbdfe91ff62cc22efebdfec2004b7fb08f135fec5d8c97fb1fff39fec2a04a7fb0ab331fec56cc87fb5cfd3efec5accbbfb1db336fec2f6c9bfb1f8b3afec332cabfb0c0b32fec2e2c8bfb081b3cfec5a6cb3fb784534fec782493fb091938fed07a4a3fb20e130fec57e483fb5abd3f7ec7ac4bdfb0b45377ec204c9dfb17050f575dbf6a5fa56fdbc2299bf63fe646fd86059ebf62d665afd8ed99abf616e64afd8ad99cbf68d921d90a97ec2e44c5fb2fbf217ec2dccf9fb2c9d2364573f610026cfd8478933f619e274fd8fff953f6162264fd8b88913f6150278fd8559963f62b6668fd8b59923f63b6670fd8fc5943f6181660fd85c5903f63c127f7d848c97df62f126f7d8afc93df61132777d85c495df62cfa677d8f4291df619627b7d851796df641c26b7d8b4d9237296fb15f939bec274ca6fb1dcd0f0458df610e6437d8fd9955f2fafb6b192ebec7f84dafb0811222c535f62ee2757d8b60875c2aafb080132bec31848afb1e6105405e5f688fa42bcacbec7d8cd2fb15db24bec7f6ce2fb1f1b28bec566cc2fb1dc720bec2a9cc4f97e7d8678979f63ec66e7d84da939f65c42767d930c959f6b21a667d8f56919f6135a7a7d8ea3969f63f9a6a7d8416929f62d36727d85c4949f6114e3b96b13edefa43d05427d86309f1f62cca5c7d85529b1f6efd24feca63ec2764e8fb08af2a3edfc74c8fb1eb1278e511f6136a787dbfee961f64c32687d8b4d921f63d5a707d84d6941f6552e2d96b03ec33c480fb17713fdec7dc4bf7b0a3137dec55249f7b15c93bdec5734155957bd85ed99ef63c764dbca3deda0f44ba57bbd8ad696ef63fe66bbd860592ef6141673bd8b5994ef63b6663bd8bd990ef63f167dbd84b5976f62f166dbdbc9e823b29b7b08f13adec33c4ab7b151132dec5c44937945bd8be69e6f6140659bd8f5a9a6f665f6799ca4dec7824e37b6f3d28dec5e24171161bd8678906f63ec67ebd85ed97af6148e6ebd845393af6155a76bd854995af63d9a66bd96268aa228d7b17113d5ec773414695abd8efc9aaf62afa0898a55ec23c4e57b573d295ec7554c57b1f4d0f0450af6136a7cbd930c972f6f25a3af8b65ec56b4997b2fbf3a5ec5ea4a97b155d0ff4592f63d6a44bd8be69e2f6841258bd95219fba2d17b0a65245ec5d8ce17b1fff285ec7f54c17b0835205ec2b4c17997f3d84be97cf644961f18b79ec7a149e7b0cb13b9ec20b41851573d8b888c282ce7b0801239ec56b4f67b17ff2d9ec7bfcd67b08cf259ec7d64e67b0c11299ed69b4c67b1f91219ec23b4fa7b0b732e9ec5dccda7b16b3269ec26ccea7b0ab32a9ec762cca7b084b229ec2a04f27b09192c9ec25f4d27b0c690f8c524f63b5a713d8fb1944f63ac6613d85b1904f63a467e3d8491978f6dcea1e1cb71ec20049c7b17ff3b1ed1f74ac7b163d331ec57948c7b77e93d1ec59acb47b096b351ec55ac947b16b3391ec76cca47b0873311ec2dcc847b1d2b3e1ec23acb87b092b361ec7ecc987b0a813a1ec7f84a87b1591321ed40f4887b5845241e5e0f63d1a583d8b8687b7ad07b169b3fee520f6c23a703d8ebe82d52a07b1ed5222e580f62e1a163ea01ec5c343a3d7fdd8fb197f762f8e6fdd845393f763b0677dd85c195f7618067be8b3eeded742b5947dd84009ef762b5a5bdda5f69af7611da4bdd85529cf76142a53dd8fe598f76105643dd86159f77614565ddda7ce9b7762d664ddd84d99d7763b6655dd8bd9997762a8a45dd85599e776165659dd8fb99a77617d649dd8b319c776150251dd8f8e987763fc258dca0eec280cfdbb1eb50ec157b762b5a6edd8fff93b762cfe76dd8abf823b2adbb1f63336ec280c8dbb1eb53d6edff54b5bb09ad356ec760c95bb17c7396eceedca5bb169b316ec214cf39142dd8f5d9f3763b765cdd8fbd9b376114e4cddb26e9d3762e8a54dd84c294312c9bb1f63226ec5564f1bb7fed0512563762b2268ddac8e82d5291bb1f63386ec7deca1bb17c7306ec229c81bb0a253faec7a0cbebb0c05273a5bd7610a60a92a7aec76b4eebb1d472baec549ccebb1e1d23aec748c3ac57b5d8fac96d7618226b5db58c92d763f22735d847694d7616e6635d8bb990d7612fa7d5d8b599757613666d5d8ec5935761096755d848c93bb2aabb080132aec56b48abb0ab33caec59acb2bb0a8134aec569411d9495d8ad69c576154a515d84f2985762cca7e5ca0aec279cfbe97e5da5f6823b2bcbb1fff372ec323c9cbb09b51a4e5d97688aa565db46a99976b4aa465d9d6d8549af4bb1fff2d2ec227cd4bb0cbf252ec29fce4bb09b52d525497613ce625dbefa8597a84bb0a473e2ec7ab4b8bb09ad362ecac8498bb1e853db65d1762fc2545dac62991763e92449ca22ec56b4f0bb08ed2c2ec59acd0bb16b3242ec74ace0bb611d36ce54176e41a605d8fc8901763fc26158bfcec2894bf3b160505495be7612460a92a7cec7f2cef3b0c2b2bcec5acccf3b1db323cec7fccf73b1f732dcedc834d73b1f9125cec5e44e73b3a7b29cec2044be89639d844687cfa873b1fff3ecec78fcbb3b168d0bbb5b6762ffe4d9d85b99d6763a56559d8475996762b22459d8ebe9d7b2f33b0a032ccec7ad42a69699d8fff9267616fe719da54e85b7aa33b09d304095867616a217b0a0cec56b4fd3b17632f4ec5c44dd3b15c9274ec7734ed3b0ad52b4ed8474cd3b0b55234ec56f410257a9d8b0282892b53b1e1d354ec7ad4ac114a9d8f5a9ca761406)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781385a882a02b02708f13409c5824902708773809c24a4bc39501385889804e2cca4013b7619298affc71dad2ff1c26d4dfc71d8327f1c2e0cefc716952bf1c7ff4752d67e384b0829da8fc708013df1c23c4b7c715ad35f1c338497c70ae139f1c2a5ca7c74fc9253158f8e2d6643e38ff99e112fbc70c113b7a5778e2e326de39a26858629bc716b33af1c7f2cabc715ab28fc5978e100245e38b459e78e3a5659e384759a78e143249e38b0c9c78e79de51e38bb49878e3ed241e397eb8f6cafdc70cf12f71c5654ddc71ead2771c26b4edc717c92b71c2734cdc717d10eb851b8e18027ae3867896b8e2d226ae3b17192b8e152272e38ea094b8e17925ce2b171c300485c708a13e71c7a842ee15ce3a6be83002d9c708bb2671c76ece9c71f7b2a71c5f1c82c564e38b939138e6ba248e2bc71da38c152558e38fc39d98ad1c7476305b15238e19e270e38f939438e154e60e3864d9038e2b367f638fad97d8e2f0e6f638fed93d8e8ac67763859695d8e171267638aa482ab28ec71dad3db1c7d8cb6c71f4335b1c214c96c71f9339b1c2ab4a6c71e8331b1c2cb486c71ffd3eb1c5e1cbac71e1d36b1c326c2a8d4d63992b9d58e2e227e38aab1cbefccac71e2924b15158e180279638eb89658e3ee269638650876c292c70c1138b1ddbf4a2c7171130b1cbbfce8b1416386019f98e130a5e63b4619b98e3d064e6390ce82892ecc70b2d30de5598eb76a1dacb331c26d48cc725d33d31c5a6c84b95a638ed69a98e3a8e4864a531c7644e4c709450ac85498ea8c65062b131c554c84c71efd3e31dc724c3795c638fdd9b18e2cf64c638eec87f62e8c71f7b33f65518e3ffe6463bcbe8245a88c748633c31c2cacb0c709e53431d8474cc9948638f959c18e18d648bca831c3004c0c70cf12031c56b4ff471dad2fd1c7d8cdf47694327d1c5f84ef471fe12bd1c2044cf470c1123d1de50cf74755c32dd1d370cd7475c2325d1c2364e7471fb929d1d788cc74717a121d1c7a44fb4746c92ed1c2184db470ab326d1c56cceb470bb32ad1c7ecccb4758c522d1c5accf3471db32cd1c5eccd347087324d1c7d24e347174b28d1c332cc3471eab20d1c56acfd4715eb2f51c206cdd4716ab2751c55aced4741e92b51c56d4cd475b232351dd174f547169b2d51c2a6cd54716db2551c751ce54708c72951c209cc54717712151c7dc4f94716b12e51c7504d9470bd12651c7f04e94717c12a51c7b44c9471dd12251c2e24f14715db2c51c7c6cd1470abb2451d3c8ce14708ed2851c2974c1471e1d2051c5df4fe470c5d2f91c5e64de470c530be153c8e3ffe7723848e95c8ee98667238b3191c8e3c1a7b238f5292c8ab6471fff3591de5f42e9d4b2386009cc8e19e253238ed698c8e2ec64323ba2e9f48e2d365d23854d9b48e2db64d238ea39d48e2ee255238fb89948e3c3a45238b589e48e3aa259238ffe9a48e3a82492384ba9c48e3da251238ba69848e1712412384099f88e2aa6597caf11c2004dc4715ad2711c2364ec471fb92b11df8e4cc477d7d2311d8d64f44716192d11c2864d4470a812511c5484e4470b212911c23a4c44717692111c23b4f8474c23255c5708e3ffe6c23bcbe855fa984715ad3a11c5d8ca84716293211c7514884778453c11c7fccb047080b3411c302c904716b33811c26cca0471db33011c33cc80471eab3fe1c56acbf8715eb37e1c22ac9f870a6b3be1c2aacaf8748bd33e1c21548f8717953de1d2f0cb7871f8335e1c210c3f454bc38ad69cf0e3ffe53c3847698f0e2b6a43c3864e9f70e11a25dc38b319b70e12ea1e0ca6e1c7ffceb87797d0b3f5570eed8665c38b149170ef08a79c38f489670eb18a69c38ff99270e101671c38b329470e2d6661c384d99070e3f967ec3845597b0e14d66ec3840a93b0e2f2a48bcbb61c2004ad8715ad3361c5d8c8d874cc33d61c76f4b5870bbd3561c236495871d613961c5e44a58763593161c2dcc85870a813e61c5accb98716653661c7cac10694cc38eb09e30ae98717632a61c550cc98708132261c5fe4de8178c3846c97d0ab1871dcd04fe5a30e180648c384c285562e18708f12861c56b4c1871fd52061c20d4fe870ac92bf657d0e10026f43847893d0e2b5a77438bff95d0ec2b267438bc891d0e9f3a7b43b1ac96d0e3c126b4385b992d0e150273438b5994d0e2cca63438f3990d0e3e567d4385759750e102a6d438bca9350e3faa7543841a9550e159265438ee69150ed5b21f20bca1c2c44b28717112c625a50ef2fa5382a4a1c2004e28715ad28a1c5ffcc2871fff20a1d1c0cfc870b912f21ddbf4dc8746c92721c2dccec8717732b21c7dcccc877d7d2321df8e4f48716b32d21c26ccd4871db32521c5864e4870a192921c7facc4870b2b2121c33acf8870bab2e21c77acd88741e93e415310e102a74438f6a9510ec23a5a4cb221c200488871e293c21c2114b08778453421c7fcc90870c0b3821c282ca08716b33021c76cc808717b33fc1c2dccbf071f8b37c1c7f2c9f0715b33bc1c5e2caf07557d33c1c24648f071d913dc1db514b707171935c1deef4970708c139c1c2994102953838fff98e0e2cfe43838abf9f60e11b25d8384009b60e2b5a4d838bff9d60e3ffe55838fdc9960e9ffa45838ba79e60ec6065983a3819a60e8d924983bebe9c60e3b225183bf1c9860e16e641838bb99fa0e3ee65e838b0c9ba0e14324e838b599da0e136656838ed999a0e3fe646838ff59ea0e16565a8386759aa0e18564a8385d59ca0e3bd65283bc2298a0e83d24283aaf69f20ed1065c8397599b20e10d24c8384609d20e3eba548385319920e3f4644838f069e20e3a8658838fda94632d10708012441c56b4e1071fff2841c2a04c107324f2041c5da4fe070c9d2f81c2274de070a9d2781d3ae4ee0716632b81c2354ce071f4d0f0651c0e15667b038ad996c0e2d666b038ed992c0e16e67303860594c0ef08a0b90b181c200486070c013e81c23c4ba070cf13681c7ffc9a0715113a81c2c44aa0717113281db00c8a07) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c522f9c5ca4b3e579f3a16e87d8ab3e71f293eba5a7ce174e49f3b0de9c7ce130a51f384919a562c3e71f6320f9c336cfde716db2f79c276cdde71f1b2779c5a6cede7159b2b79c251ccde717272379c291cf5e717c72d79db38cd5e70b272579d24f4f1c572f38593924f2a5e71eb53179d082485e72a433df85f3ce2b5a5cf38fb49b3ce14324cf38f2e87ce2e9e74a9d0657553ce14d21fe8b279c56b489e70b1d3c79c2a742c3158f38bff9a3ce3ffe48f38f7f9c3ce13fe50f3844b983ce192e40f38b9b9fdce3e6e5f738ac79bdce2bde4f738ef79ddce3b3e577385cf99dce2b7e47738edf9edce2efe5b738fbf9adce12fe4b738aff9cdcec6e6537384bc824bac6e74a7321b9c5d64fae74d732eb9c5ffcdae70c113700535cecae67573a549955ce19b26592b2b9c20048ae715ad3cb9c5ffcb2e74d6334b9c336492e708cf38b9d964ca2e71e2930b9c591482e778453f39d258cbce763593739c2a049ce717a93b39d52f4f77956738ed6999ce9eba467386769698af4e715ad2d39c5d74d4e71e5d040a529ce11b27273bebe949ce8e8a6273ac39909cebbf27c738aed971ce17b66c738fed931ce3e3674738b4d951ce2b3664738f13911ce3a8e787385539454ab0e708013439c5ffc90e741333839c58a4a0e71e293039c24a480e71d453fd9c2e14bf67084537d9c59149f6778453bd9d2a4caf6758c533d9cc95c8f670cf73dd9c7fccb767080b35d9c282c9767160b39d9c3354a767635931d9c5acc876709b33ed9c5eccbb67087336d9c2a049b670b733ad9c7e2cab671d2b32d9c23ac8b67091b3cd9c5e2cb3670c1b34d9c2d0493674a6338d9c2464a3677eb330d9c233c836717a90b8c5face2ffe5eb3bd999bace3fba4eb3af999daceeb2656b3860099ace190a46b38f429eace130a5ab3bc599aace2d364ab3aa499cace634252b3bd2998ace16c642b38f139f2ce164e5cb38f8d9b2ce2b364cb38b8d9d2ce13b654b38ea0992ce668244b38b5885dc2f1670c012c59c2a6cd16716db2459c751ce16715272859c8384c16761532059c7504fe6716b1327157cce16f66f338fbd93cce3e3677338b4d95cce128e67338b9391cce2a4e6152bd99c56b4b66717633599c5ffc96670a193999c5864a6673cef3199cbacc8667092f3e99c2754ba6715d53699c7da49a671f5d3a99c7fe4aa6709d33299c76bc8a6708133c99c3214b2674ad93499c5a4c9267271f3899d4cc4e8c55133b5cc984ce2d4a51eca099d3e74fc6765932f19da94cdc67169b2719c751cec6715272b19d454ccc6717272319c7c9cf4670aa72d19c7c6cd4670c9b2519c566ce4670c5b2919c2aecc4670b7b2119c261cf86708472e19c5e1cd8671fdb2619c9c7ca865743386429bf12a86708013219c33c4886715ad3c19c5ffcb0670b633419c758c906765d33819dae64a0676dd33019d774c806745193fe9c7f84bfa758c537e9c2a049fa71f493be9c2accafa71eb333e9c2e248fa716b33de9c26ccb7a70a0535e9c5a2c97a70bcb39e9c2894a7a70a1931e9c321487a766993ee9dc54c3b5d5dd3aaf694172dba717ff26e9c56e4eba71daf2ae9ded64125d65d384009174e19e279d38bff9674eb2a669d3846f9274e9ac671d3a82e9474e16e661d38bb99074e2d667ed384d997b4e15666ed38ff993b4e1a1676d3859595b4e150266d385a091b4e3fc27ad3bd2996b4efaa66ad3a6c992b4e144a72d3868294b4e190a62d38f4290b4e3b5e7cd385c49734e2b726cd38bc49334e7c0274d38b889534e91a664d385569134edea678d3850c9634e2c3268d38fb48baca91a717ff3869c5734a1a70b2d3069c572481a716f53fa9c78c4bea720e1067b5bd4e2b5a4f538bff9dd4e169a5753b1a499d4e2d9a47538bef9ed4e134a5b53846a9ad4e2cfa4b538a8e9cd4e2f325353847698d4e175243538fb487fa2faa71f632ea9c5654daa7098526a9c774ceaa71e232aa9c2894caa70aad22a9d698cf2a70a0504e65654e19aa4952b4a9c9c7cf1254953bae4921c2e2a71f6904765454e4e3e61538ed69054e3ec67e538bff9794e16c66e538eb19394ef4a6765385499594e3c4666538f0e9194e2d86092ebd29c5ffcb4a70cc304975a94e19e24a538bff9c94e17b652538fbd9894e148e425384539f14ed1265c53855a9b14eeb924c53a82e9d14e16e654538b599914e3fe6445386859e14e9b26585385129a14e1a0a485386429c14e3d0a505384c29814ea92640538ed79fe4e17125f93b0de9be4e2f124f938ae69de4e7c0257938b8899e4e2b92479385189ee4e3c625b93867b9ae4e5bf24b93938f9ce4e927a53938f1398e4e164e43938f8d9f64e2b365d938b8d9b64e13b62e60a6c9c5ffcab25759385129564e3ff2092eb2c9c20048b2717ff3cc9c233cb327673d34c9c304493271f9138c9c2dcca327177330c9c7dcc832716b33f49c26ccbd271db33749c2acc9d271d8b3b49c212cad27098b3349c2a048d2709193d49c5ea4b5276cbd3549c7e142e314a938b149ca4ef08a5293ac6298a4e3fe6429384059f24e2d665c9384d99b24e16e64c938eb99d24e3e224a62aa49c7a14c92709852c715124e2a221790bc49d24f43a7d5893bde2876bad1270cf12449dfc4c3ec570938bff9424e3ffe6093abe49024eb626097ebf89c26b4be271ead3789dedb49e271e853b89c2614648157138564828d2ce270a152389c3054f6270a6524ae56c4e3ffe6b13865992c4e3e660b7eb989c33c4a6271f633189c25348627154d05565f44e3ffe5d13b1ce82dfada271fcb2689c20acea2716b32a89c26ccca272c012289c2cacf2271fe12c89c5a943aa9691384009244ecc267113841e9444eefd261138ab59044efafa7e1384399784e3eb26e138fd99384edc7a761385409584e2d4a1fe4b309c20048c2715ad3d09c2854b4270c153509c5a94942747dd3909c2a04a427175d3109c2acc842715b33e09c5accb8271db33609c57ac9827081b3a09d07a414c554138f6c82ce2c8271ec305b15104e3c12) (ReplayFast.packedGroup 6 0xa213a75c7d24a9d70b893275c281489d7592b3c75c7ffcb1d716913475c2da491d717693875c7abca1d70c853075c756481d70a253fb5c2a44bed75a8b37b5c23949ed717773bb5c92fcaed717f5248559dae3ffe476b8a889edaef2865b6bbd3282d7ad6d715ad25b5c7ffce6d708ed29b5df9acc6d70b5f21b5d55acfad70b692eb5c5574dad71f6926b5cc93cead74493374c555aed2d6656bafa2915ae2d66796b8b85965ae2d1654f2b4b5df8e492d7179138b5c7fa4a2d7177330b5c26cc82d71f0b05345f9ae11e25e6b8ad69b9ae9ac64e6bb1ac9d9aea0ba566bbca1999aec2b2466bac659e9ae78825a6b85b99a9ae649e4a6b8f049c9ae11d2526b8b59989ae2cba426b8f959f1aeae26630aae35c2004d8d708f12635c56b4e8d717632a35c5ffcc8d71fff2235c7e44f0d70b732c35c5dccd0d71f732435c23cce0d716b32835c26ccc0d71db32035c5eccff570ab32fd5c7fccdf570d0b27d5c222cef571d4b2bd5c772ccf57162b23d5c7cacf7570c6b2dd5c7facd7570a7325d5c242ce7571f0b29d5c7d2cc7570b2b21d5c33acfb571eeb2ed5c77ccdb57098b26d5c77aceb571ecb2ad5da92ccb57752b22d5c5c44f3570b112cd5c7824d3570a8124d5dccace35708ed28d5c2974c35742ab20d5c2864fd571fe92f55d60a4dd570ba92755c5d04ed5708c12b55c2dfccd570a2f2355d752cf55708132d55c75f4d55715532555c2354e5571f4d2955c3124c5577b2b0aef50aae10027cab8478972ae2b5a6cab8bb1932ae2ffe74ab8fff952ae2aba64ab8fae912ae2c3278ab85d4962ae2e8268ab8460922ae145e70abaea5942ae102660ab8ebe902ae2aa67f2b846a97cae3e9a6f2b862493cae2bbe772b8ba195caef656672b85bf91cae83d21fa2bd95c7d8cb657158d3595df0a496577e2905495ccae11e2532b8ad698caec9e6432b84349f4ae2c325d2b86609b4ae2a3a4d2b842482352ea5715ad2a95d7b2cca570bad2295d93ccf257492b2c95c2864d257171d0ff4524ae1002712b8478944ae2ec6612ba515904ae11c67e2b8f3e978ae11aa6e2b8466938ae1726762b84c9958ae3c12662b85a2918ae13927a2b8582968ae60ba6a2b8590833a2945708013915c23c4a45717633115c204c8457782b3e15c7824b8571dcd3615c7c14985715c93a15c5484a8570b653215d872c885717f905a25e0ae1002582b84789a0ae2b5a482b8fff9c0aefb96502b8b0c980aeb052402b8a8e9ff2e16fe5fcb846a9bf2e3e9a4fcb84249df2e2bbe57cb866099f2e2b1a47cb9e209ef2e145e5bcb8a909af2e2ed24bcb8f619cf2eef9253cbbc6c98f2e16c643cbb34585ddafb9708012ee5c23c4db9715ad26e5c5d8ceb97089d2ae5c21a4cb9708d522e5cf104f3970c492ce5c2c84d39761cb24e5c2d14e39716d328e5c7b4c146961cb8bb19072e16a67ecb8ba9828d2bd9708013765c23c49d9715ad3b65c5d8cad9717ff3365c23b48d9770cb3d65c204cb5971d7d3565c7bf4959758cb3965c28d4a5971dcd3165c7b4c859717533e65c7824b9970b453665c3124999708d53a65de32ca997155d3265c936c899708c10b0c5e32ef4961fe8ac65c56b4d197095d2465c2374143170cb84009432e11e260cb8ad69032e2ec67f4b8fff97d2e11c66f4b8b4993d2e9a96774b926d95d2e1432674b8b0c91d2e2e827b4b846e96d2ead9a6b4b8ae692d2eba96734b8f0494d2e1592634bb8a590d2eef927d4ba4a182dfaba9708cd36a5c2fe414914d4b8ad69d52e3ffe554bac149952e2cba454b84ae9e52e16fe594b851a9a52e2b9a494b85e69c52e11e2514b8fff9852e1592414b84e49f92ef9e65e4b8f1f9b92e3d5e4e4b8b919d92e191a564b86429992e3ac6464baa9490fcaf49708012d25c230414d16a4b86009292e2b5a724b8ed69492e2ec6624b8fb19092e3ffe7c4b85af9712eea326c4b8f4a9312e1406744b8b5a9512ee58a644bac149112effba784b8ec19612e16fe684b8b4d9212e3b8e704b8ea39412e118e604b8f8d9012e2e4e7f8bb6c597e2e11da6f8b852e93e2e2aba778b8f0e95e2e3fd2678b8bbe91e2e17527b8b9dad96e2e78826b8b851092e2e3a82738b8fd294e2e18ba638b8fa190e2e15267d8b8aa99762eeb160812b6c5c56b49b1764f322225d62e2b5a558bb08e9962ec9e6458b84769e62e2aba598b8ff49a62e76b60a68a4c5c7ffce31717b928c5c56e4c3171fb920c5c28bcfd1717772f45c7abcdd170b7f2745d6f24ed177b592b45de364cd171e272345cff44b5157a8bb94585c9ab5170cf13545c54a495170b2905c45ca2e7d1a0b82a945d07a41689628bbfee90a2ea6626c8abe45c2cd4b9171f650f1f5b22e3b5a4c8b8ec19d22ec9160b82aa45d058c1525648b8bbe9122e3ffa1e1cbc45d80f4c331588bbeba8287ad1171e5b2445c256ce1171f1b2845c326cc1171dc72045c7c9c82497f0b8f16878fabe171fff3785c32fc9e170a7f3b85c7ca4eee9570b85c699c2eadba51d4a385d082cf61708012d85c23c4d6170ce12585c2b842b21730b8acb94c2e3e1a1fe6b185c56b486171e733e85c59acba1778b90f905b42e10024d0b85599d42e2cd6550b85409942eefd25feca285c7d8cf2171ffd2c85c788cc4f9690b8494855da921708013885c2dcca2171f733085c5acc82171db33f05c2accbc171df33705dbae415014e0bab399d82e2d36560b84d39982e84ba460bb4f99e82e105a5a0b8b969a82e63424a0b8b029c82e3efa520b84618254ac417174105245082e16e67c0b8bb99702e3ee66c0b8b599302e1366740b8ed99502e3e56640b86359102e1656780b86159602e9016680bb45e91f8a901715ad3805c2a94a0170b553005d84748017151d3ff9d9934bfe7080d050a5bfce10024ff384789dfce16e657f38fb999fce2d6647f38ed99efce15665bf38ff99afce3be64bf385409cfcec33a1e08a9f9c23b4c7e70aa5277850fce3ec67df38453977ce174e6df3a8f982a4a9be743d50f0e5d7ce2efa1e1caaf9c3314cbe7))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x577b840099dee11e2477b8fff9edee2b2a5b7ba0ed9adee5c424b7b84a39cdee2a8e537b8ea398dee3e36437b864d9f5ee2d365d7b85bd9b5ee3b8e4d7b8add9d5ee120e557b85ed995ee140e457b84539e5ee132a597bb4dd9a5eecf76497ba82e9c5ee9ac6517bb8dd985ee16e6417b8bb99f9ee3ee65e7b84799b9ee2c324e7b8f579d9ee2d66567b84d9999ee3b66467b8bd99e9ee145e5a7b85599a9ee2de64a7b8f959c9ee3e16527b8595989ee3be6427b8f659f1ee18f25c7bbe1d9b1eeb5164c7b8bbb9d1ee9576547bb43d991ee7882447b8ba09e1ee2f62587b866485cc2d0f70801243dc23c4e0f70a01283dc2c84c0f71e21203dc23a4ff777ef92fddd3ae4df7764f327ddc2bc4ef7708112bdddf72cf7d967bb840091eee2b5a7bbb8fb196eee3ffe6bbb85af92eeedd7673bb850194eee2d6a63bb8bb490eee3c427dbb8474976ee2b066dbb8bc8936eefc7275bb8476956ee3efa65bb85b9916ee3ee679bb8b0c966eefe760a92b4ddc7d1493770cc53e1d5c6eea0ba51bba6b1986ee16e641bb8b0c9faee2d665ebb85599476add771fff275dc2d7ced7745192b5dc280ccd771fe1235dc7564f5773c412d5dc5444d5774839055952aee2b5a72bb8fb194aee3ffe62bbbd9d90aee16be7cbba28c972ee14066cbb8b5a932eedd3274bb8ff0952ee2b0664bb8a88912ee3efa78bb8bc8962eefc7268bb8549922ee16e670bb8fb9942ee649e60bb926d902ee2c327f3b8aa997cee2d666f3b8ed993cee193a773b84f595cee3fd6673b8ef591cee2c46472abd9dc2004b67708f1359dd417496774d63399dc2dcca6771773319dc7dcc867708f33e9dc5864ba7716b3369dc26cc9a771db33a9dc5eccaa770ab3329dc222c8a771feb3c9dc7bacb2771df3349dc77ac92771ecb389dd07a4a2770b45309ddd8ec82770a013f1dc5484bc771e21371dd3ae49c771f893be45d8ee1002563b8ad6998ee2ec6463b9e209e8ee19d25a3b84349a8ee2e824a3b8fae9c8ee18e2523b8fd1988ee181a423b8ac985d0af8771fff2e1dd80ecd8770b5f261dd4174e8774d632a1dc2dccc8771619221dc5accf0770a2f2c1dc2accd0771ff9241dd476ce0770a25281dc32143d5d603b8501900ee2d6a7fdbb74d97f6e2b066fdb8fbe9d18a9fb708230fd15df6e3ffe57db851499f6e125247dbbc229ef6e2eee5bdb8ff99af6e18164bdb8b599cf6e3b6653db8b4598f6e2b6643db84b59f76e3ffe5ddb850c9b76e2c324ddb85179d76e3ff255db8f3c9976ea3b645db8f579e76e190a59db85129a76e16f649db8f8d9c76e128e2e20a8edc2004c3b731490ad65076ef8b67edb84dc97b6e2d8a4edab76dc22d4a0b94edbb56d9db6e100256db8fff99b6e3e6a46db8b5a9eb6efafa5adbbbad82d7ad5b70c01256dc7ffce5b71595296ddff74c5b76525216dc5a6cf9b70a9b2e6dc5fecd9b71d47266ddb22ce9b71dc72a6dc2f1cc9b71f1b226dc326cf1b708072c6dc781cd1b70b87246dc5aece1b70995286ddfd6cc1b77d7d206dc22d49cb57f5b840097d6e3ffe6f5baf2d93d6e116a775ba6b195d6ef2b6675ba82e91d6e16e67b5b8bb996d6e2d666b5b84d992d6e1566735b859594d6ee2b6635ba2ad90d6eb0527d5b8b0c9756e145e6d5b863c9356e3d5e755b8bb49556e3ed2655b975982a028ab71fff20ad5e56e3ffe595b84949a56e2eee495b8f3c828bae2b71fff28adc2864c2b7582920adc2dfcfcb7097905175796e18026e5b8fff9396e16be765b85019596e9936665b8ea09196ef9167a5b86009696e19e26a5b8ed69296e1922725b85c49496e1422625ba4cd9096eab361e1cbe2dc3004b8b70cf1362dc76b498b71fff3a2dc5654a8b7549b322dc7cd488b708b53c2ddff74b0b76525342dc2d7c90b7169b382dc280ca0b742b1302ddcb1480b7510d3fcdc751cbf371d8337cdc771c9f370bc73bcdc7c6caf370c9b33cdc201c8f371e073dcdc2e1cb737172735cdc5aec9737099539cdd326ca7371d4131cddba6c8737519b3ecdc2e24bb370a1136cdd266c9b371e1d3acdde994ab3708e532cddaa6c8b3708593ccdc2664b3373abf34cdc20841129499b8bbe9c66e12d21798a8cdc33c4c3371e8520cdc3244fd370a252f4dc77242e696e9b867893a6e3ec6769b850295a6e2c0a669b85c491a6e15267a9b864896a6e2a5a1734b54dc7d8c95377a65394dc2394a5373ff3314dc3244853724bf3e4dc54d4b9371dd3364dc23d43a594c9b86729d26e11220b34aa4dc56b4c9371763224dc7ffcf1377d7d2c4dc7b94d137498b244dd0face1370a29284dc58a4c1371e29204dc24a4fe371d452f8dc2e14de377845278dcc95cee3717772b8dc7fccce37080b238dc302cf637160b2d8dc5accd63709b3258dc76cce6370873298dc2dccc6371d2b218dc57acfa370b4b2e8dc246cda37094b268dc306cea375beb2a8dd1ef4ca3716b5228dc2d7cf23747eb2c8dc7644d2371511248ddb514e2377feb288ddc06cc2375edd208dcbaccfc37091d2f0dd93ccdc371619270dd60a4ec376d8b2b0dc5474cc370b7f230dc5754f43709d52d0dc2354d4374c1b250dc204ce4371693290dc5d34c43715df210dc78fcf83756732e0dd180cd837169b18d05306e3ffe741b84e99506e1046641b8eb19106e3c7e781b8a939606e8e3a681ba3019206e2d366becb80dc56b4a0371fff300dc5574803763030f1f5ffae2b5a5feb850c9bfae3fd24febac149dfae5d6657ebbc6c99fae3cba5412a3f5c5f84f7d71fe122fc56fae3ffe6beb8bfa92fae3b1a73ebade494fae2bbe63ebac14917a287d708f13ef5c33c4bbd715ad36f5c76b49bd715953af5d71acabd717e132f5c7f848bd708113cf5d17e4b3d77fdd34f5d949493d7510d38f5c5a6ca3d71d4730f5db22c83d7688b3f75c771cbdd71f1b3775c26ec9dd708073b75c781cadd709953375dadac8dd7091d3d75c7874b5d71ffd3575d9dac95d77e393975c5e44a5d70b733175c5acc85d70ab33e75c7fccb9d73c413675c782499d7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177332b3c79648acf15593cb3c5accb2cf09b334b3c2da492cf151138b3c3244a2cf089130b3c2acc82cf1e733f33c7fccbccf1d8b3733c212c9ccf0b893b33c7504accf09193333c5e248ccf0b413d33d841cb4cf1e093533c2a0494cf5edd3933c2574a4cf1f213133c58c484cf15313e33c5ddcb8cf0a790f575b19e18024c6784789d19e19e254678ad69919e2ec644678fb19e19e3ffe5867a8539a19e16d24867b7e39c19e3cb250678eac9819e156640678f599fe9e2b665fa78a8c9be9e2a224fa786489de9e112257a78b5999e9e136647a78ed99ee9e3a325ba7a0ed9ae9e17124ba78ea09ce9e16e653a78b8598e9e2d1643a78af59f69e14365da785859b69e18164da7840d9d69e2d7a55a797109969e2f1245a785089e69e168259a784c89a69e2c3249a78f049c69e16fe51a784a39869e2a8e41a78ea39fa9e12aa5ea78f2a9ba9e17524ea7a0f49da9e3e3656a7864d99a9e2d3646a7855d9ea9e3b4e5aa784539aa9e2f324aa78fbe9ca9e152652a78aa998a9e102642a7b8539f29e11da5ca78aa19b29e3f464ca78bc99d29e145e54a784119929e2b0a44a7863c9e29e186658a78f579a29e2b9a48a78a9c85722e14f68190ad65429ede4e60a7b9939029e3a327f27860897c9e2a324704b793cd9f43ee54f278f9d9dc9e11765727865d99c9e3e3647278b4d9ec9e3d365b278ee39ac9e3a8e4b2786539fe42e64f0c012993c5d8cc64f1f632193c7ffcfa4f15952e93c5d3cda4f6c072693c5af4ea4f2e212a93c2dfcca4f09472293c551cf24f1d472c93c2d1cd24f0a192493c7c6ce24f0c9b2893c5a6cc24f1e9b2093c5a2cfc4f158b2f13c31ecdc4f1dc72713c241cec4f1da72b13c281ccc4f08a72313c21ecf44f16b32d13c5eccd44f15832513c2654e44f1feb2913c2facc44f1f7d2113d326cf84f41e92e13c2a4cd84f1d412613c554ce84f08132a13d809cc84f09432213c750cf04f15df2c13c28bcd04f08312413c59a4e04f0c792813c77642c7160278fff9009e3f467fc7841197f1efe160c32b7e3c20049f8f0c013be3c33c4af8f15ad33e3c7d8c8f8f1fff3de3c5654b78f0b6935e3d6d1c978f08ed39e3d831ca78f174f31e3db01c878f2e213ee3c251cbb8f154736e3c751c9b8f1f1b3ae3c326cab8f169b32e3c766c8b8f1dc73ce3c7d6cb38f097b34e3c241c938f1da738e3c281ca38f08a730e3c560c838f09953f63c7df4bd8f4c9b3763c2a4c9d8f1d413b63c2614ad8f35e53363c2d048d8f1d593d63c7a64b58f0a993563c2a04958f0c913963c5da4a58f0b893163c7abc858f5cb93e63c33c4b98f1f633663cc684998f5a8b3a63c5924a98f68c73263c774c898f15353c63c2454b18f161506105a31e3d7248c786199c31e3c5a15b0a863c5b442f6160c786089031e3f527f4784be97d1e2c326f478b4593d1e3d1677478b5995d1e136667478ec591d1e10967b47848c87c62b68f0c0135a3c7da4968f08e939a3dba64a68f3c4131a3c2244b7d143478fff9f51ebc0e5d47b8499b51e16fe4d47ad239d51e5f7e55478b5e9b01aca8f08f122a3c56b4f28f1fff2ca3c2374d28f1f5d24a3c2054e28f0c1528a3c274cc28f16a520a3c3294fc8f0ac92f23c5b44dc8f17b104865391e100276478ad69591e13a66647851a9191e2eba7a478e9082d92b48f08013523c23c4948f15ad3923c5d8ca48f1fff3123c7f74848f6c073e23c3044b88f1f913623c2dcc988f17733a23c7dcca88f08f33223c5acc888f09b33c23c76ccb08f17b33423c2acc908f1ff33823c762ca08f1f2b3023c7fac808f1e1b3fc3c242cbf0f084b37c3c262c9f0f1ecb3bc3c2464af0f5abd33c3c204c8f0f15533dc3d841cb70f5edd35c3c2974970f155d39c3c2574a70f165d31c3c7974870f6cbd3ec3c7fa4bb0f0a8136c3c28bc9b0f0ba93ac3c2884ab0f6a8732c3de61c8b0f530705af5e61e180259878ed69a61e3ec6498785019c61e2d6a5187b9629861e3b0641878ea09fa1e3b8e5e8785e39ba1e3e364e87864d9da1e128e56878b9399a1e3e8e46878f0e9ea1e15265a8785be93c1ad50f0c012543c76b4e50f17632943c7d8cc50f1fff2143c3114f90f17532e43c2264d90f57072643c59f4e90f0b5f2a43c280cc90f16b52243c7a0cf10f72c52c43c771cd10f0bc72443c7504e10f1f1b2843c326cc10f09472043c5c9cfe0f1f472f83c7874de0f0a932783c7e94ee0f15c3062e55c1e10026707847891c1ec3967b078bea96c1e2e226b07858892c1e3f2a7307b88387822a60f43073183d2df41689430784009f41e11e25d078bb19b41e2b0a4d078f829d41e3da65507844c9941e2e3245078f049e41e2faa5907851a9a41e3f2a490785889c41e149251078ba08f102c20f15ad2083c5474fc0f171d0f8c5781eb0526e07a1039581a9c0f0c0d22f45d81e18461fa2ab03c23c4cc0f0a192303c5a2cf40f32572d03d358cd40f7e392503c5acce40f0af12903d1464c40f1fe12fa25081e16d27406be03c54ccb80f0b3305495b01e3ffe4c07a0ed85d3ae80f08012a03c56b4c80f1dad2203c7d8cf00f1fff2c03cbefcd00f174f2403d5dece00f0a332803c2b14c00f17c52003c3094fff715332ffdc2cccdff70a9327fdc5c9ceff71f272bfdc229ccff71f1b23fdc326cf7f7169b2dfdc336cd7f71dc725fdc256ce7f715bb29fdc2b1cc7f70a9b21fdc751cfbf72e212efdd5becdbf70b5f26fddbaecebf70a032afdc5ad4cbf71e2122fdc23a4f3f709832cfdc5e44d3f77e3924fdc23b4e3f7177d28fdc7dccc3f7161920fdc3274fdf71e1d2f7dc76ccddf708e5277dc5f74edf71deb27ed55bee3ffe66fb866a91beea0ba7afba6b196beee3766afb85b992bee2ee672fb8fb994bee11e662fb8b0c90bee2d667cfb84d9973ee3b666cfb8bd9933ee156674fb8b79953ee3e5664fb8ff5913ee3e1678fb8595963ee3be668fb8ef5923ee3d9670fbb7bd943ee2eee60fbadf5903ee4ba67f7ba37197dee3e061d58b7bdc20049ef708f13bbdd51ecf675) (ReplayFast.packedGroup 6 0x15333f3bc2cccbcef0a93373bc58649cef17693b3bc5c9cacef1f27333bc229c8cef0ca73d3bc2ea4b4ef1eaf353bc7c6c94ef0c9b393bc5a6ca4ef1e9b313bc2aec84ef09073e3bc5e1cb8ef0ac7363bc751c98ef16073a3bc5e64a8ef0995323bc5df488ef1e1d3c3bc2394b0ef1535343bc5f7490ef08a30e965c1de100250778600981de3b5a40778fb19fede3ffe5fb78aca9bede3fba4fb7a0ed9dedeb62657b78a9999ede166647b78f1e9eede15265bb78b939aede3e4e4bb784539cede194e53b78f8d98ede193643b78b4d9f6de3d365db78ee39b6de120e4db78bc39d6de158e55b7854d996de3a8e45b78b039e6de130659b784ca9a6de2efa49b7a64d9c6de3c3a51b78ea0986def4ca41b784729fade16825eb786489bade2a6a4eb785409dade3a5a56b7aa7999ade16d246b78bb49eade2fba5ab7845187abad56f0801255bc23c4e56f0cf1295bc5d8cc56f0c11215bc2644f96f09192e5bc2b64d96f0a03265bd6af4e96f08132a5bde4dcc96f1fdd225bd841cf16f6b372c5bc7fa4d16f17a9245bc2a04e16f1d11285bc7824c16f1789205bc57e4fe6f08992f9bc59f4de6f0983279bc771cee6f1f1b2b9bc576cce6f1f3b239bc26ecf66f0b892d9bc7a14814d6b37840092cde11e273378ad694cde2ffe63378f1090cde2aba7d378674974de3e226d378afe934de3a7a75378582954de144665378f64914de83d209d2bc9bc2004b26f0a19349bc5864926f1e21389bc5ea4788151378400984de113241378b8c9f8de2caa620aaf1bc23b4dc6f264b24e4538de180276378678958de2b5a66378ed6918de3ec67a378fff968de2b2a6a37856c928de868e72378f9a948de116a6237865a908de16be7c378501970ded6ae6c378519930de158a74378612950deb62664378a99910de166678378549960de2e4e68378f93920de114e70378653940de154e6037ac14900de3e367fd7864d97f5e2d366fd78f4d93f5e2b3677d785fd95f5e3b8e67d78add91f5e120e7bd78bc396f5e158e6bd7854d92f5e3a8e73d7865d94f5e2c0e63d78fed90f5e5c427dd784ca9775e13066dd7a64d9375e2cfa75d78ea09575e168265d7bdab9175e2e9e79d78bbe9675e3c3a69d7852e9275ef4ca71d784729475e11da61d78a889075e19227ed78a9a97b5e17126ed78e9693b5e2f1276d7b56b95b5e16d266d78bee91b5e11ea7ad7944f96b5e13821714b56bc200495af08f1396bc2864a5af168b316bc7a2c85af098b3e6bc562cb9af16b3366bc26cc99af1db33a6bc5ecca9af0ab3326bc79cc89af1ff33c6bc772cb1af1feb346bc7d2c91af1d6b386bc7dcca1af16cb306bc2fac81af0a813fabc7824beaf156537abc26449eaf74c33babc7c84aeaf0a5533abc58c48eaf36330b4e5ed5e814e5b57b0638c93ad6af159525abd4434e6af72c529abd6434c6af2fbb21abd3c9cfaaf57672eabd685cdaaf5c9726abdd15ceaaf6e572aabc760ccaaf1dc722abc7c6cf2af0a192cabd831cd2af1d3b24abc201ce2af1e0728abc262cc2af5edd20abc2654fcaf1db32f2bc2974f8ad6e578aca9395e5c4276578b9e9595e2a8e66578ea39195e14327a57864d9695e2d366a5784c59295e1676725784839495e140e62578ed99095e132a7c578fb99715e99366c57a0539315e4b8e7616ba2bc2004a8af0c01322bc23c488af0cf13c2bc5d8cb0af1f63342bc7ffc90af1595382bc5d3ca0af6c07302bc5af480af2e213fcbc2dfcbf2f094737cbc551c9f2f1d473bcbc2864af2f1f1b33cbc326c8f2f169b3dcbc5a2cb72f1e8b35cbc562c972f1dc739cbc241ca72f1da731cbc281c872f08a73ecbc5accbb2f09b336cbc5ecc9b2f15833acbc2654ab2f0ab332cbc7fcc8b2f1feb3ccbc2bccb32f0bf334cbc2fac932f1f7d38cbd326ca32f6e9b30cbd80ec832f41e93f4bc2a4cbd2f1d41374bd466c9d2f0cc53b4bd6a2cad2f1553334bc2d048d2f0b893d4bc5ddcb52f0813354bc2a04952f6027394bc5e24a52f1d43314bc7824852f16d13e4bc58c4ef915c9786009b25e19e24c978fb19d25e3ffe54978aca9925e16d24497b7e39e25e156658978b599a25e16e648978b459c25e2c32509785d49825eec2e40978ba79fc5ed80e5f1797109bc5e128e4f178aa39dc5e3a8e571785a399c5e3e364717864d9ec5e2d365b178f4d9ac5e3b364b17863d9cc5e3b8e53178fad98c5e12f6431784839f45e3b4e5d1785039b45e114e4d17843d9d45e2b06551784ca9945e3efa4517a64d9e45edd365917b01d9a45e152649178ea09c45ea336511786629845e1712411785089f85e2c925e17be639b85e3bb24e178fec828baec2f1d192b0bc3044cc2f1519230bc2644f42f151104ac5685e18026a178ad69285e3b5a72178fff9485e2b2a62178fee9085ed80e7c178ec19705e3a326c1786089305e3b8e74178be39505e2a3264178f8d9105e2d367817ac149605e3a76681784039205e3c0e701785c39405e128e601786139005e2e4e7fe78a9397f9e16fe6fe784ca93f9e993677e78ea095f9e168267e7b9f391f9e16d27be78aae96f9ed5366be7847692f9e123a1e1cb9f3d679ca7cf5edd31f3c297487cf4ee73ef3cf104bbcf0ab336f3c5acc9bcf0b733af3d029cabcf099132f3c32148bcf15113cf3c27a412b159e78ed69a79e123a49e78fd49c79e3c3a51e78ff49879ef4ca41e784c59fb9e2a225ee78ed99bb9e3ee60990a773c56b4edcf1dad2b73c7d8ccdcf0a5d2373c2574f5cf1e1d2d73d739cd5cf0c852573c2614e5cf0a932973c7d0cc5cf0b632173c258cf9cf0c8d0b515739e11e26ce786789339e3ffe74e7a0539539e3cb264e78aac9139e16e678e784f49639e2a2268e786489239e2d6670e785c49439e3ce660e78ff99039e2f127f678f9097d9e3c126f678b1893d9e145e7767ade49ed62aecf080133b3c30048ecf08f13db3c33c4b6cf15ad35b3c7ffc96cf1f4539b3c5b14a6cf6c6731b3c7f7486cf6c073eb3c7464bacf0c1136b3d029c9acf15193ab3c2dccaacf)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ff2237c7e94f0df16c32c37d1e64f6b1686faa57921be1802706f8678941be8f5e606f8f20901be2d127faf8f4497ebe13026faf84eb93ebe136e77af8eab95ebe15b267af8b3c9d63a8f5f53af3dd7c259cb75f080f35d7c7c3c975f1e0f39d7c2b64953953afa1d798ebe15b27524a1d7c2b64fb5f0c012ed7c76b4db5f159526d7c5a44eb5f0b832ad7c771ccb5f0bc722d7c7f1cf35f1f1b2cd7c326cd35f1e9b24d7c5c6ce35f094728d7c2e6cc35f0a5b20d7c7d1cfd5f16472f57c7504dd5f1e1d2757c2444ed5f61992b57c7e94cd5f0c212357c3174f55f33412d57dcabcd55f1ef72557c5b0c2f6d72afb72794abe8d0a7b28b157c5fd4855f178d3e57c2e34b95f1e8d3657d52bc995f1ef73a57d5314187d54af844c992be12fa6e68a257c5b5cf15f0a6f2c57d00f4fe5168af8bff922be8e5e70af8b6b942be14de60af8acf902be173e7f2f862f97cbe19666f2fbf9493cbe2f1a772f85c695cbe2cee672fa4c78597a8e5f15ad3d97c5d8cb65f09193597d6af4965f08993997c5c64a65f08133197c59f4865f097d3e97c2ea4ba5f15533697c23b49a5f0a5d3a97d14bcaa5f0a333297d5e3ce125452f8bff9e4bea05e592f84ff9a4be192e492f8f9b9c4be2b1e512f8ef7984be3b7e412f8fbf9f8be11be5e2fad179b8bedc124e2fab049d8bed45e562f8fe2998be2f52462f96a09e8bee302289ead17c5ffcb71d6a2f8ed6928be2ffe722fab04948be3c3a622f8497908bed85e7c2f8aff970be3f726e68b617c25e4985f16c33a17df0a4a85f0b633217c789c885f15273c17c7c6cb05f169b3417c576c905f0a473817d77e4d125502fa3e7980bed79e402f84b39ff3e14ae5fcf84079bf3e3e1e4fcf8bc79df3e3c1e57cfbec799f3e15b246f4a3e7c76b4f79f17ed2de7c2b6490896bcf8ed692f3e3ec673cfb96794f3e188663cf852190f3e16267dcf8b899773e132e6dcf8b5b9373e2dda75cf85099573e15be65cf99d09173e15b279cfa0ee9673e3b8e69cf8be39273e3e3671cf8b4d9473e2e3661cf8bad9073e2bb67ecf8a9397b3ebbf26ecfab6793b3e2f1a76cfa56796f12ad9f1e633367cbe9c8d9f24bf3d67ce804b59f0bff3567c835c959f498f0b7b5cb3e180252cf867898b3ea09e42cfb0679f33e2bc25ccf8ef09b33e17024ccf8ef39d33e15b254cf85019933e83ba44cfba929e33e5f7658cf84ac9a33e3b8e48cf86429c33e3e3650cf8e9d827a2c19f778f2067c33c4fe9f1f632fa7d1d3cde9f094d27a7c757cee9f0ad92ba7c280cce9f5f0b1d0051d3e18027b4f867896d3eda9e6b4f8b4492d3e1302734f868494d3e13ae634f84db90d3e15b27d4fbac79753e12f21556b6a7de53c9a9f0ad93aa7d9494aa9f5df932a7d9e3c8a9f0bb137275e53e19e2594f8fb19a53e15f2494f8f7c9c53e2e12514f8f099853e3cde414f856c9f93e914a5e4f8bda9eca2dc9f1f632727d19b4ec9f16df2b27c2b64cc9f0b832327dddd4f49f1dc72d27c2f1cd49f17c72527c7f1ce49f1f1b2927c326cc49f169b2127c7a6cf89f0c272e27c5c9cd89f15272627c591ce89f0a932a27c26b4c89f1ead2227c214cf09f6ce92c27dce3cd09f1e632427c20b4e09f16790b515413e2fea604f8bc69013e171a7f8fbbc797e3e3dee6f8fbae293e3e2f7254c4bbc7d07a4af1f1fb905a259e3e4c0a478f8f3b9ee3e18ee466cadc7d1d14d71f178d25c7d263c19ed738f8fb194e3e3ac6638f85b190e3e3ba66f5cbec7c5e34bb1f0b8d36c7c76dc9b1f498f0fc75d63e3b5a558fbfea9963e806a458fa91a9e63e19da7d94acc7c25f4d31f1fa9064c5263e10f2528ab8c7c5ffca31f1fff30c7c79fc831f097f3f47c75fcbd1f15173747c78dc9d1f0c8f3b47c33bcad1f0a9f3347c32fc8d1f7e0f3d47c26e4b51f510f31475aa3e151a1e3ea547df01c3ec5728f84be94a3e18d20c98b147c7ffc851f17b93e47c56e4b91f1fb93647c28bc991f17773a47c7abca91f70933247de23c16fd448fb5cc9ec3af11f0cf12c47d6f24d11f7b592447c789ce11f0b272847c7c6cc11f159b2047c5c6cfe1f15db2f87c276cde1f33412787d6a2cee1f17712b87c7dc4ce1f08b12387c274417117b0f840096c3e3ffe6b0f865a92c3e3f22730fa7ce94c3ecfba630f85b990c3e2ee67d0f8fb99743e2d666d0f84d99343e3b66750f85599543e3b16650f84259143e1756790f848c9643e2e32690f8bd49243e1502710f8f32947e2a21f1fff3087c7ee4821f16bd05bf5f83e3ffe5e0fa71b9b83e2cd64e0f8f359d83e12d6560f8ab59983efafa460f8b599e83e13665a0f8ed99a83e10e64a0f8f9a9c83e116a520f865a9883e16e6420f8b859f03e2d165c0f8fc59b03e2ed64c0f8eb99d03e1916540f8b759903e1236440f86059e03e1716580f840d9a03e3f66480f85af9c03ed56e500f8ba79803e2db2400f84009ffde18025ff78aca9bfde14064ff7b83b9dfde143257f785b499fdea3ee47f797109efde2a8e5bf78ea39afde2e8e4bf7864d9cfde2d3653f78acd98fde2b7643f784839f7de140e5df784cd9b7de132a4df7a64d9d7de3a8255f785a0997de150245f78bb49e7de3c4259f7b74c9a7de132249f786489c7de2fc26cf6a8fbc7d8cc3ef41db20fbc2b14fdef15332f7bc2cccddef0a93277bc5c9cedef1f272b7bc7c6ccdef0c9b237bc771cf5ef15bb2d7bc260cd5ef1e59257bc7564e5ef1e99297bc5444c5ef0c91217bc2644f9ef59772e7bc7f8478816cf78600933de19e274f78fb1953de3ffe64f78aca913de16d278f7acbb963de5c4268f784a3923de2a8e70f78ea3943de2e8e60f78b0c903de2ed27f778f8d97dde19366f778b4d93dde2b36777785d495dde3d5e67778ecd91dde15767b778fad96dde12f66b77848392dde3b4e737785ed94dde140e6377845390dde13367d778642975de17126d7784ca935de3a8275778502955de2f3265778441915de3efa7977a16382a4ab2ef1dad34bbc7d8c92ef1fff38bbc5654a2ef41db30bbc571482ef) (ReplayFast.packedGroup 6 0x9b739f75f6fe9b7e5dbf84db9b6fe3b2e7a3ea6dfc3004eb7f0cf12adfc5af4cb7f56bf22dfc2604f37f0d092cdfd2afc13ad69bf866d926fe2db671bf84ed946fe3e3661bf8b4d906fe2b367ebf8b9397afe148e6ebf859393afe135a76bfb9c787ab2ad7f0c01335fc33c48d7f72bf3d5fc7a04b57f0b09355fc779c957f0ad93ac75cafec5e652bf856c98afed0be42bf8b4d9f2fe2ff65cbf8ea39b2fe2a4e4cbf8eb19d2fe16c654bfa25f992fe2d8617cea25fc3004f17f1dad2c5fc7874d17f09dd245fc7774e17f1d83285fc5c54c17f0a95205fc2704fb297f3f85b997cfe2ee66f3f847993cfe2d66773f84d995cfe2f66673f855991cfe3fe67b3f8ec596cfe3b966b3f8f9592cfe16d6733f8ff594cfe3c36633f848590cfe10965edebe9fc5d8cba7f1feb369fc786ca3394d3f856c9e972ea7f09b92a9fc7714ca7f0bc5229fc7d14f27f693f2c9fd4c7c14fd693f8600924fe3b5a713faf1f944fe3a4a613f8592904fe2dae7e3f853794972bc7f5a3f371fc31fc9c7f09b73b1fc287cac7f1d97331fd30fc8c7f6edb3d1fd8bcc2dbd5a3f84bc9a8fe105e4a3f8aab9c8fe2b9e523fabef988fe97be423f84259f0fe13665c3f8bb99b0feddb67524a61fc2dcce87f17732a1fc23ccc87f16b3221fc26ccf07f17b32c1fc2accd07f1ff3241fc762ce07f1dcb281fc7cacc07f0b6b201fc7facffbf1e1b2fefc242cdfbf084b27efc7b2cefbf0b1b2baf55f7e97be67df842591f7e13667bdf8bb996f7eddb66bdfb17985f3a97bf15ad39efd663ca7bf08ed31efdfc7c87bf08b53eefd4174bbbf6cbd36efc2dcc9bbf17733aefc23ccabbf615932efc5acc8bbf09b33cefc5eccb3bf0ab334efc762c93bf1dcb38efc7caca3bf0b6b30efc7fac83bf1e1b3f6fc242cbdbf1ecb376fc2c6cadbd4edf84789db7e2c125e1cab6fd0314cdbf4cdf236fd5d7cf5bf09672d6fc295cd5bf080f256fc7c3ce5bf1e8f296fc7e3cc5bf16bd216fd737cf9bf09790afb5737e693a6cdf8fe2982d299bf1dad3a6fc7d8ca9bf1595326fc310c89bf0a433c6fc744cb1bf16ed346fc284c91bf0bff386fc5af4a1bf1e63306fc249c81bf15273fafc326cbebf169b37afc271c9ebf17c73bafc2bf47269575fa3e799d7ec6be475f8b6b9ed7e14de5b5f8f8f9ad7e2cbe4b5fbf7a9cd7e2d7a535fb82f9fca2c6bf176321afc5ffcfabf1fff2eafde17cdabf0c4d26afc585ceabf0c372aafc7dbccabf16e322afc778cf2bf0c7f2cafc24ccd2bf16bd24afd457ce2bf097904175457e2b5a615facc79057e11da7e5f852e9797e15b24e5eb72fd8bcc2abd4e5f8ed69d97e3ec6565fad929997ed0be465fbeb69e97e2d365a5f8ebb9a97e3a8e4a5f8a939c97e2f72525f8f0e9897e16c6425f85a29f17eee6a5c5f8fa19b17e3b3a4c5f86829d17e135a545f8f569917e7d3a445fbd4582a4af0bf599f2c2fc22d4e0bd685f86789217e148e556cb82fc2004a0bf15ad302fc5d8c80bf598f3fcfc23b4bf3f431f37cfc79149f3f1d853bcfc2464af3f5abd33cfc5c648f3f08133dcfc5ea4b73f17e935cfc57a4973f1efd39cfc2a04a73f0b1131cfd8c2c873f09653ecfd391cbb3f08d3066e5b67e136e4d9f850f9d67e3b2e559f8f7b9967e3e52459f856c9e67ed1da6662accfc56b4d33f598f24cfc23b4e33f0a5d28cfdac7cc33f7e9f20cfc26dc97dd7e9f867897a7e3ec66e9f8b5e93a7e15b2769fbb8f95a7e853e669f867c91a7e15f27a9f8b7c96a7e3df26a9f867392a7e3cde729fb37894a7ef5de629f8a8893092853f17633e4fdfc7cb93f709f364fc779c993f65253a4fd77e4a93f7d6d324fc2464893f5abd3c4fc2264b13f0813344fc59f4913f155337275c27e19e2509fa3369827effaa409f8584948d2fe3f0bc52f8fc25e4de3f17cf278fc759cc5e5771f860095c7e19e2671f8b4491c7e13027b1f868496c7efa9e09d6b58fc29fc963f0ad9398fde974a63f0979061758c7ebc6e15aca18fc2004fa3f15ad2e8fc5d8cda3f2fbf268fdb2f4ea3f58cb2a8fc5974ca3f0919228fc2a04f23f5abd2c8fc2c44d23f0813248fc28d4e23f61cb288fc7b4c1689611f84c89047e16e67e1f8bb99787e3ee66e1f84799387e2d66761f84d99587e3b66661f8bd99187e15667a1f8ff99687e3b166a1f8b359287e3fd6721f84859487e1096621f84c59087e3bd67c1f8f659707ef5de6c1f8fee9307ecdde741f8bff9507eb03e641f84ff9107e2d7a781fa37782ffab03f5def340fc5af4903f173d380fc32f4a03f4fef300fd1f3c803f63ef3ff7c597cbfdf09b737f7d0314efdd4fefa37787e3aefdf1dad2bf7c7874cfdf094723f7c7c6cf7df08472df7d8664d7df63ef25f7c287ce7df16df29f7c765c8cd963ef848c90fbe11327def84be970babbdf17ff36f7c325c9bdf1f373af7c563cabdf1def32f7c2e7c8bdf1dbf3cf7c7dfcb3df08df34f7d87bc93df560938f7c9c7ca3df598f3e17587be2ffe41ef8bfa9fbbeb45e5eef8f469bbbe8e8a4eef8ec29dbbe2f0a56efa2f485f7acddf70932377d663cb85d7aef840096bbe11e26aef8ad692bbe2ec672ef8bff94bbed15e62ef868290bbe3b0a7cef848c973beb57a6cef844c933be2e3274ef8409953be2cfa64ef84be913be2caa78ef85d4963be2aa668ef8f82923be2e0a70ef8476943be3c1260ef852e903be2f127f6fa89b97dbe14926f6f854093dbe3aa2776f851095dbeb6de676fb0b791dbe3efe7b6f865991f3ab6df0cf135b7c7d8c96df17ff39b7c2c4ca6df171331b7c265c86df16b73eb7c27fcbadf0adf36b7c32cc9adf0ad93ab7d0774aadf62af32b7c771c8adf1fc73cb7c7c6cb2df1e9b34b7c576c92df164738b7c2e24a2df5df91adf585befcde416fb7349c24afcdf44af2f37c3004dcdf1dad2737c5ffcecdf62af2b37da1bcccdf0c972337c7cdcf4df158f2d37c77bcd4df1dbf2537c237ce4df1daf2937da8bcc4df56092137c7874f8df1fc52e37c7714d8df2d412637db9a4e8df1d412a37c24bcc8df)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9418fb9ae5063b66d9418ef9a65062f7217b0f4a0c28a55283092964a0c2e5d1283157978a0c2b64ccc5b1418fffb4507848291418f3fb85063afea1418a8bb05063c6e81418647bf90611debe41854fb7906117e9e4185bfbb906e31eae418b5eb390614528e418f14bd9061252b641bc22b59062eee9641ade4b99063fe6a6418505b19062af286418b59be9062f66ba4185b9b69063f169a418bc5ba907e482aa418f9ab29062d6a8a41a5ff9e563e48325d35920c5a6da48317c74920c2465c48308995120c2b6451adc241d0c0a09062d16fc418f45af1061316dc418b59a71061366ec418ed9ab1063fe6cc418ec5a31061096f4418fb9ad1071082d44184b3a510614aee4418ffba9106101ec4418b87a11063e1ef8418f47ae1062f1ed8418fc7a61068efee841e340aa106ddb6c84184da9f5fb108340c57820f8605608390416820c26d48f9d9041dfc0b81061452a0418f14b01061252fa80c020c21bdff031f1f3c226fe069dbedf818fc8a7e061322ef818f9aabe06116acf81bd3fa3e062a22f781ddc0ade06198ad78184e2a5e06178ae7818fe2a9e063a52c7818b94a1e06f4bafb81b3df9067b77030cf16dc0c7d8d3703850175c0d067d570316bd65c0e960517030bb179c0e540567030c0169c0c33c52703a38171c0e04059b01a3818600b0e0619e283818f40bf6061702bd818584b760611129d81856cbb606ae16ad818fa29d4939b03466d46c0c2465eb0352bf5ac0c2265ab031dc54ac0c25e5cb03167d264e6960619e2c5818fb1a16062d7af981a57fae60619f2d981857ca66063df2e9818673aa6063eaec9818b84a26063c26f1818f37ac6070e020c76e8c0c30052303ab01067878606136a4cded0c0e18058303166b40c0c25adfd0316b35f40c76cdbd030b734f40c302ddd03b8815740c28a59d031e294740c24a5ed035bc95b40f7205ad03c6814b40fea05cd0317ef5340c5efcf089c6818ffba1a062e1e7844fd40ef205750308b56d40c26d535038c817540f32055503c2816540c75e5150308e77940c5d5d650358136940c307d250315797140c2b65450316bd333170a06f08a82818fb7bf20780020c7ede40dd725d901dc818b77a72062d7e7844f640e32055903f4816640dc7fc14fd8c81b1ff8597be903c4815a40de115a9031d794a40c239dc90317575240d8bcc2cddc4818b0ba1206186ef8818fb79b97b71031f916c40c264531031f357440c22d5510315116440ec205a10188818aafbc206818a466cd840d6f1499bdd081a3e7a4206818ae081bd3fa8206d6fec081f180a02070a02ff018678afc063ec6df01fd80a7c0619f2ef01857cabc063df2cf018673a3c063eaef7018b84adc063c26d701850fa5c063cdee701863ba9c062d7ac7018f94a1c062af2687efd80d0efd76030c016d80c33c5360316bd7580e2c04a5fdab018f28b2c0612a21d70c580c2f15e6031fc55980c7ca5a60348ff4980c5e5cc169e30185d8a8c071a02c3018662a0c06138afd0185e2af4063f8add018e94a74062e52ed01af85ab406eeeacd01ac4590efb1a030cf17a80c7d8d6a0385016a80ec4052a030af97280c7be54a031e6f6280c2b64984985018678be4063ec6b9018aa6b64063a9a9901b0ccba4063abea9018423b24063e3689018f03bc40614061734d880c3005a2030cf14880d0efdc20316bd5080fb8058203e6014080c2605fc030d095f00c275dbc034abf4f00c7714ee3dee018600ab80619e2ce018ef0a38063bcef601cb00ad8063b8ad6018fa2930932c030ad9247f798068cdaa601a95fb180612f217cec300c26d5f4037f7f5d00c28a5b4031e294d00c24a5d40316455500d6f2594034cdf4500e4805e4031f8f5900d57e5a40315790edb648068f9ee201da00a88062cbec20184dba080614fefc01850faf0063b2edc01b6cfa70063deeec018ee2ab0063e8acc018b62a30063cf2f401853c8e0e3680316bd6a00ee00528031d797200c239d480317576200c21bd0803176f7c00dbffcb025b801b2ffb6006116a9801b1ffba006e3fea801e000b200619ce88018fabbc00618eeb0018abcb40064ba690018b4db80063ef6a001856c8d98380034fff4000c585cffff0c372fffc75dcdfff157934ff53ffef08a77ff8ff995ffe141667ff8b5991ffe2f667bff85b996ffe3f166bff8bc592ffe3b2273ffb6a294ffe123241b2b1ffc300487ff1dad3effc7494bbff0b2536ffc5b5c9bff0a6f3affc227cabff0ad920ae597feb3fe45ff8b6b9e7fe14de7f28acffdc7fcedfd69ff856c9f5b293ff17972a7f5c7fe19e251ff8fb1987fe192641ff8f0b9fbfe146e5eff85449bbfe16ee4eff8abc8ebe2edff4aff2b7fc339ccdff1f57237fc79bcf5ff0c772d7fc55e4d5ff0ad9167d52bfe180272ff867894bfe99fe62ff8f2890bfe12a27cff8bcb973fe2af26cffb4df875c299ff44ff3a7fc55e4a9ff0c67327fd8bcc3ced44ff856c9e3fe91fe58ffb1799a3fefada1e76a47fc3004e1ff0cf1287fc7a04c1ff0b09207fdd63c3bcd7f7fa76f97dfefe7e6f7f8fc893dfe1322777f845a95dfe2a22677fa0629edfa8eff0b8d0fc75edfe99be5b7fbabf9adfe12ce4b7f852b9cdfe101e537f8f8798dfe3d1e437f8fc79f5fe3c1e5d7f8b5e9b5feb9be4d7f8ee292a72eaff1dad2abfc7d8ccaff5e7f22bfc7ef4f2ff087d2cbfc31f4d2ff16ff24bfc7d7ce2ff16bd28bfc5a0cc2ff1dc720bfc7c6cfcff1e073542579fef4fe6e7f8678939feccfe767f8ec4959feea7e4a7eb33fdd4fc8cff4d3f23df5e9fe2dae5a7f85379a9fefdea165ea53fc33c4e4ff1f63293fd1efcc4ff0cf9213fc2be4f8ff1ef92e3fc339cd8ff1f57263fc5c24e8ff0c892a3fc784cc8ff0a1f223fc79bcf0ff16bd2c3fd9efcd0ff0ad9243fc5654e0ff0a25283fdff54c0ff177b203fc23ecff7f09ad2fdfc326cdf7f1e9b27dfc561cef7f1fc72bdfd2b94139967bf8fe2967ca8f7f7dbf3ddfc3314b77f09c535dfc7f14977f1f2939dfc74a4a77f172931dfdf5d4877f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59c90b8c6f9862b5ade61b5cca7986139eee61aef1ab9863f52ce618bd4a398611daf6619600ad98614bad6618532a59862d66e6618b45a99863f16c6618fe5a19861432fa61844cae986102ada618fb4a69862cfaea618652aa9862e5eca6184b7a2986190af261b5be9698b64c30b736930c7dcd24c316b37130c76cd44c3166b6130c30ad04c36b992af67f18611e2bc618bb1b71863ffe9c61fdd0bb186149aac618b26b31863c9a8c618fb7bd186117eb4618ebbb51862af29461856cb9186adbaa4618aafb118770c284618588be1862ccaa7a0dc30db44db0c3a8614c30dae65d0c360c750306a1861002c8618b35a21862ad6f0618b59ac18610e6d0618e95a41863f66e061a6f68755340c308016030c56b500c36b997fd0c23b57f430a656fd0c20553f4316a577d0c2a055f432c0167d0c7acd1f4316b37bd0c26cd6f43168b6bd0c22ad2f430a1973d0c2d742fa9a7a1a531b1e863faa87a195ce82dcbf7437d7d5dd0dae65b74349633d8c66e862ffeeba18af7aae862b7ecba1ac79a2e86fafaf3a1fed0ace862c8ad3a1bc22a4e863fe6e3a18b59a8e8616e6c3a18ec8a0e8616227b18fed0d3cd4891dbda18bffb76863ffe9da1e160bb68613feada1844bb3686192e8da18b9bbd6863e6eb5a18ac7b56862bde95a18ef7b9686173ea5a18adfb16863b7e85a18fbfbe68612feb9a18affb66868e8a99a1e4d0ba6863e6aa9a1d7509d723934317ff44d0e7a85e3430bc558d0d77e5a34315db48d0c2f6dc3431fdb50d0c7c6d8343169b40d0c566dfd431e275f50c751dbd430aa734a967a872542eea1845aaba869ac6cea1bebea3a86b1e6f6a18588ada868e06d6a1a531a5a8616e6e6a18bb9a9a8611e6c6a18b59a1a861366faa18bd9aea863fe6daa18ec5a6a863b96eaa18f95aaa8616d6caa18ff5a2a863c36f2a18425aca863d96d2a1bc229c17b254315ad7150c5ffd454308df6150db825054356097e50d654d79432d416e50c9c7d3943289f7650ccd0559430cf76650c24a5194317b97a50d847d694315116a50fef0529431ec57250c77154943364f6250f5c8509431f8b7c50c212d7143164b6c50c5acd314309b37450c21cd51430ab36450c7fcd1143162b7850c59ad61431e8b6850c5cad21431e957050e3c85414308ed6050c25f5014364f37f90c7d557e430b4d6f90c26b53e4308477790c291d5e431f1b6790c5a6cce658f218ed6bdc8614bab721db1087873ae4308f14b90c56b5ce431dad5390c5ffd8e43598f4390f5485f6430ab35d90c56cdb6431fb34d90c5acdd6431db35590c21cd964309f34590c2e2de643156b5990c2465a64308ed4990c5c65c6430a5d5190c2ea586431e1d4190e3885fa43092f5e90c5f7dba4316c34e90d5b15da430b635690c23259a4309274690c5ec5ea430c9b5a90c7545fc41d5218600a54862b5ae5218ed6a94862ffec521e210a148611daf921852eae4863c3ad921abb4a64877c42e921d110aa48670eec9218bd4a2486125ef1219150ac4862d86d1218510a448616c6e1218ea0a8486124ec1218b60a04861936fe21853d878e37c43168b6f10c5acd3c431d8b7710c24655c4317196710c5ea4e3018e21bdb4bd886583a5a62db10c2005ac4317ff4b10e8885cc4338775310ef0858c4317a94310c24bdf4431e0b5d10c242db44322a14d10c5b0dd44316b35510c26cd944316214510c2d8de4435f455910c57cda44317b14910c789dc44317517210688861002c2218ad6a08862abafc218f108d8b3784317ff6e10ce1dd384317a97610c24bd584322a16610c5b0d18431d117a10c2d8d68433e016a10c789d284346857210c7c6d484370e50bef71086100284218600be0863b5ab8218bffb60862cd6982184b5ba0862d66a8218ed9b20863c1688218b45bc0862ed6b0218605b408617169021848cb80862e32a0218bd4b0086454280218510bff063c42bfc18e88b7f063a829fc1850cbbf067c02afc184e0b3f063a7a8fc1a342bdf062e2ab7c1852eb5f062fbe97c18fb2b9f063c3aa7c1bdb4b1f06158687c1ae54912a3f783c1c15de0c2005b78308f14de0c56b5d7831dad55e0c5d8d97831fff45e0c7e2de783084b59e0c312da7830a4b49e0c5acdc78309b351e0c76cd878317b341e0c2acdfb8315735ee0c59adbb831e8b4ee0c2b2ddb83167356e0c21ad9b83e1c146e0c23b5eb83091d5ae0c25f5ab831fa94ae0d93cdcb831e1d52e0ce1dd8b8364e942e0c780df38308e55ce0c2da5b3831e214ce0c983dd3831f1154e0c2a0593830d0544e0c2bc5e3830cc158e0c2d15a3831f5148e0c264c1999e1c18ed6a87062ffe92c0e0e0d663d038308017f60c76b57d8317ff6f60e2b053d83166b7760c25ad5d83156b6760c5acd1d831db37b60c21cd6d83168b6b60c5dad2d830b8b7360c7ecd4d8309196360c5c650d8317a97d60c8a857583092f6d60c788535830a197560c74f555830a5d6560db0bc3c398ac18ad6bcb063b5ab2c18bffb4b0611da92c1852eb8b063c3aa2c1b617824bb858308014160c23c5f98315ad5e60c5d8db9831fff4e60ead05d983b1415660c238599830ae14660c5b85e9831ee15a60c3025a9830a094a60c5e9dc98316675260c7d9d898316e74260c285df18309175c60c2c5db18316974c60c565dd18309b55460c2e35918316bd4460f5505e18389415860c219da18309294860c2645c1830b735060c5dcd818308f34060c5acdfe8309b35fa0c5ecdbe831f2b4fa0c59adde831feb57a0c212d9e831ecb47a0d6af5ee8308995ba0c204dae83097d4ba0c23b5ce83c74153a0d19b42bcdc7418bb1a1d06116afb418f7eaed06186adb418f69a6d062ea6eb418bdc82d135683080165a0c23c516831fff79a0c214566830c5169a0c294526831fa771a0c215d46830b5761a0c335d068308377ea0c58dd7a8315376ea0c32dd3a831eb776a0c26d55a830b8d66a0c5af51a83e9417aa0e95056a8395416aa0c2f14d9bd9541c4a0b95078a820b96d2a0d19b43dadc541845aa15063f22) (ReplayFast.packedGroup 6 0x9a518b59ba9462f66aa518ab1b29463a568a518a95bc9463c4eb2518a93b49463d2a92518f8db89462d36a2518aedb09462e4e82518523bf1463d5abc5184d6b714647429c5185a6bb1461712ac518eaab31462d9a8c518652820fbe8a317ff5a28c7ffda8a3e8514a28c2c5dc8a316ef5228c5afd88a31f7f4228c79fdf0a37d7d5c28eb385b0a31f5f4c28c7ad48f9de8518bffaa147bf22c8518b33a21463feef0518b87ac1462b1ed0518fc7a4146fafae051d670a8146d732c051f6f0a01461452ff918494afe47a402629cefc8c20053f2308f177c8c56b55f231dad67c8c5d8d1f2317ff7bc8c7ffd6f2385916bc8c23852f230ae173c8c5b854f231ee163c8c30250f230a097dc8c5e9d77231f676dc8c5b9d37230a1775c8c245d5723089765c8c565d17234a6379c8c2dcd6723177369c8c5acd272309b371c8c7cad4723166b61c8c7fad0723084b7ec8d6af57b2308996ec8c204d3b23167d76c8c25f55b2308ed66c8c29751b23a5917ac8c579d6b231eb56ac8d44d52b231e1d72c8c22f4cf9da5918f7eb164614ca0834c2c8c3005f3231dad5cc8f2a45b3230b254cc8c7c95d323086f54c8c7c7d9323165f44c8df5f5e323fc9158c8f8645fb41d19185d8a4646eeea47f4f0c8c56b543231e2960c8c24a503230b857f48c59157d2380416f48c59dd3d231ff37748c202d5d230c0b6748c55e51d2316b37b48c26cd6d231db36b48c2dcd2d230b4b7348c252d4d231d916348db5150d2364437d48deef575231fdd6d48c557535231ed97548d21b555234c7d0e8f72a462ffe8a918fffbca47ce22b2918626b4a462ede9291865fb8a463b7ea291853fb0a46fafa8291ee48bf247fb42bc918b229ec63b92394e14e48c76b5d92317635648c7e4599230b734648c5dcde92308f35a48c5acda92309b34a48c5ecdc9230ab35248c7fcd89231d8b4248c7cadf1231feb5c48c242db123084b4c48c7b2dd12309195448d9f7591235abd4448c5c65e12308995848c2975a1230a654848c2b65c12308135048d7c2d81231efd4048dcc4dfe2346bd5f88c211dbe230a474f88f3385de231f1b5788c5a6d9e2309b94788c251dee2315275b88c7875ae2308bd4b88dd5d416c5e7118400a9c462ec6c711edf0a1c463fbafb11ef08aec469dbedb118fc8a6c4616e6eb118bb9aac463ee6cb118b59a2c461366f3118ed9acc461566d3118ec5a4c463e56e3118ff5a8c461096c3118595a0c461856fd11f888af446ce26dd11e288a74461232ed11b3eeab446b57acd11844ca344614caf5118409ad446102ad5118f7ea54462d4ae51185caa9446ccb20834e288c20050a2308f17c88c5d8d72230a4d6c88c793532231d557488c5a95522309e56488c2a0512230b1179b07c4463b5ab1118bffb44463ffe9111f6f0b84462c2ea111861bb04463ede8111845fbf8462b7ebe11d7f0831fbbc230a294f08c58a5dc231e295708c59159c23d6114708c31fdec230c1f5b08d910cea31d6118ed6a58463ec6e6118bffa98463ffec611c808a1847b022fa118ebcae84611ceda118baba684611deea118af7aa846b026ca11845ea2846167af2118abcac8463c3ad211d930a4846128ee2118aa3a88463a8ec2118ec8a0846139efc118f8daf0461936dc118b4da70462a22ec118423ab0462d4ecc118adda304617b6f411845dad046114ed4118a8ca504615b2e411b461a9046d126c411b0dea10461526f8118641ae0462e5a7eecec08d910d302308f17408c5d8d50230a4d6408c593510231e4d7808ec98560231d916808c2c4570c190118ed6b80462ffea0118fffb0047efc28011ba8cbff862c2ebfe1861bb7f863ede9fe1845fbbf862b7eafe18aafb3f86117a8fe1859e96a73efc317ff5bf0c7ffdafc308e74bf0c5d5dcfc308ef53f0c57bd8fc3166f43f0c22f5f7c30b3d5df0c7ad47181dbe1d6f0a6f8611ceebe18b0baaf86fafacbe1fed0a2f862c52f3e18f14acf862c8ad3e1bc22a4f8664aee3e18ff9a8f862d66c3e185b9a0f863f96fde18e95af7863b22dde1bd8ca7786a2666d44f6f0d3cd4f61dade18600b378619e28de18bffbd7863ffeb5e1d170b57863ca295e184a8b97862d12a5e18babb1786186e85e18f1bbe7863e6eb9e18684b67863e1299e184dbba786fafaa9e1c370b278613ae89e18f5abc7874dc2b1e18fc8b478616e691e18bb9b87862d66a1e184d9b07862c5681e18425bfb861656bee1b18fb7b8614ba9ee1f370bbb876dc2aee18fe2b3b86d37e8ee1a79abdb87a3021796db70dff54a469d6e1856ca5b86abe656dcf370c26e4aa69a6e18514b1b8612527cfec370c3355f5c3fda15d70c28a5b5c309294d70de115d5c317975570c7fcd95c315794570c75c5e5c316b35970c2dcda5c31d914970c5445c5c30ad930f968b862ffec2e1d270a0b8618fefce1860faf386143edce18affa7386fafaece1f270ab38729c2fda0e670c200519c39b617a70f8d8569c30b116a70c5d04150194e1b5cc9910bc9c30ad934ce693862b5ac4e1cdd0a1387dac2f8e1a76fae3863f22d8e185b9a63862ee6e8e18fb9aa3862d66c8e184d9a23863b66f0e18f95ac3862cd6d0e18425a43861856e0e1b5cca8386b31ec0e197dfa038611daff618bdcafd862b72df61f3b0a3d833ec308f177b0c5d8d5ec30a4d67b0c79342ea98f618fffbdd86f61eb7618fb7b5d86117e9761b9d78557bcec308f153b0c29958ec37b0f43b0c27c5f6c30bf15db0fcd85b6c30b113b7666d862ec6eb618532aad87e6c2cb618409a2d863dfa491ef9b0c23c566c3176369b0c593526c31e4d0fea78d8611e2a3618bb1b0d86102683618f04bf5861492bd618fcab75862faa9d618ba99447bdac308f156b0c5d8d9ac31fff46b0c28a5eac316295ab0c78a5aac309294ab0c5915cac3fc6152b0c75e58ac308f942b0c23bdf2c358135cb0c55e5b2c308014cb0c2b65d2c356dd54b0c59bd92c3b26144b0c7645e2c30b1158b0ef985a2c3166b48b0c55adc2c316b350b0c21cd82c31f8b40b0c7ecdfcc3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4718478ad1c62b5ad471d5d8a51c7a0e2e4718f04a91c63d2ac471d838a11c62d4af8718552ae1c6be8ad8718540a61c611dae8718f32aa1c6182ac8718b2ea21c62abaf0718f2ebeac360e3fbb10ad6741c6100290718478b81c62b5aa0718bffb01c63ffe80718470bfec63dc2bfb18bd3b7ec62cce9fb18fb3bbec62dceafb1850bb3ec6122e8fb1858bbdec6112eb7b18b4bb5ec62b2e97b18af3b9ec63d6aa7b1f5d8b1ec617ce87b18652beec616aabbb18ff2b6ec6142a9bb184be97513d763098d42d86aec62b5acbb18bffa2ec63ffef3b18bfaacec7a362d3b18b52a4ec6154ae3b18652a8ec617cac3b184f2a0ec611dafdb1dcd8af6c611c2ddb18bd3a76c62cceedb18fb3ab6c62dcecdb1850ba36c6122ef5b1858bad6c6112ed5b18b4ba56c62b2ee5b18af3a96c617cec5b18f5aa16c6ac12f9b1ae54a32c3736308016cd8c23c533631e0974d8d7d1553630a8164d8fc6c51363412938fc7c6c62b5ab1b185ae9951ba363080148d8c23c5c36315ad50d8c7ffd8363dab140d8c7825fd6324b75f58c7a55bd630ccd4f58c21d5dd630b555758c25f59d630b194758c23b5ed630cc15b58de9cdad635f454b58c2a05cd631e655358c20558d63165d4358c5575f56309d35d58c2b243e41dab18400a6ac611e2eab18bffaaac63ffecab18470a2ac63dc2f2b18bd3acac62cced2b18fb3a4ac62dcee2b1850ba8ac6122ec2b1858ba0ac6112efcb18b4baf2c62b2edcb18af3a72c63aaaecb18f5aab2c6ac12ccb185a6a32c68412f4b1dde8959a3696308016a58c23c5296315ad7258c5d8d4963e8b16258ec98509630ae17c58c7b8571630a096c58c204d3163a59129f97a2c61002a8b18478b22c63ffe88b18628bc2c614a2b0b18b28b42c6101290b18bd8b82c7de62a0b1a0fcb02c62b5a80b1b5ccbfcc61432bf318b0cb7cc6102a9f31846e9a723de6315ad5798c7ffd9e63a7314798c23b5ee630aa55b98e1cc5ae630a154b98c3335ce631d1d0f3a69cc614cac731b5cc830530e6315ad7d98c7f95766308d56d98c2994a3919b31ded0bacc6196aab31ec18b2cc62fea8b31cc98bccc7b262b331f198b4cc786629331f618831fbc6631fff5198dcc2c122dc3318fffa0cc72a62fd3185bfaf4c6183edd31da98a74c63f22ed318fb9ab4c63b66cd318615a34c6cfbaf5318532ac4c36a6309296a98df44c3ded95318fffb94c7c262a5318f86b14c63f1a8531ac09be4c6d216b931ae06855dbb263fe310f5b664c7a262e9318f5baa4c618fec9318acba24c6183ef131bebebf24362637d450ff2744c7d8629131ff18a04c3c26308ef5098dc63d8263092921ce604c7ac62d230ff18c20057c6308f16f18c7ffd3c630c517718c29455c6316376718c7e351c630b977b18c24a56c6365010fd8758c6100296318478b98c63ffea6318570b18c6122e8631a531be8c6131aba3185b9b68c63ee69a3185f3ba8c62d66aa318ed9b28c6194a8a318b35bc8c61856b231b5cc82853a4631fff4918ff0c5c4631f8d5118c23bd8463718f4118df5f57921fc31fc18af0c6b026dc318b22a70c6fafafda0f618c23c5586317636618c7ffd18630a4d7a18c7935686308bf6a18c263528631f8d7218c277d48631d776218c3295086309291d757e0c6b026b831bebe9ec63b06308f14c18c5ffdd0631fff5418f6545906308514418c5fc5e0631ff15818c2025a0631fa74818c215dc0630b575018c335d806308374018c58ddffa315375fe8c5cddbfa30cb74fe8c7adddfa3f3d157e8c7b5d9fa31eb547e8d5825efa342095be8eef45afa3d5414be8e9f45cfa3097904ab69f46f5d2c7d1b5f4a1f463d5afbd18be682f5b77a36fe90ed676f463ec69bd1ab34baf46f5d2abd18b41b2f4610a68bd18b6199cc3e7a3c1d159e8c7e45a7a30b7349e8c5dcdc7a31f7351e8c23cd87a316b341e8c26cdfba31db35ee8c5ecdbba31d8b4ee8c7caddba3166b56e8c2dad9ba31feb46e8c212deba30c2b5ae8c7b2daba315ad4ae8c5d8dcba36b9952e8d663d8ba308ed42e8c2995f3a308155ce8c2465b3a35abd4ce8c2265d3a3171954e8c204d93a30b9544e8c7bf5e3a317d558e8c234da3a3175348e8c7b4dc3a30cdd50e8c57a41689c1d18ed6a07462ec6fed18514afb461252ded18ea2a7b46170aeed18b22abb46172eced18abca3b47d1a2f6d18b35adb463cd6d6d184b5a5b462d66e6d184d9a9b463b66c6d185b9a1b463f16fad1848daeb461716dad1840da6b463b22ead1848caab4615b2cad1ad5ea2b461132f2d185ebacb461026d2d18b3ea4b462aa6e2d184aba8b47b9a2c2d1e9a8a0b4619dafcd18e91af3468e3a1d62ee68c76b539a31f637668c7f7559a30b3d6668c22f519a393517a68c787569a31dd56a68c2f5529a309477268c751d49a309d36268c7c6d09a3169b7c68c208d71a31e276c68c229d31a35fc90ab17a3462b5aa8d18fffb2346d73288d1b063bc34615b2b0d18476b434612ae90d1852eb834614caa0d1a6f1b03463b5a80d18bb1bfd463ec6bf518ec5b7d463fd69f51848cbbd4726a2af5184d9b3d4610968f51ad5ebdd461132b7518409b5d462cfa97518aa9b9d47a6a2a751845eb1d463c3a875184a3bed463a8ebb518f8db6d462d369b518423bad462d4eab5185edb2d46114e8b51b449bcd46c37ab351dc0882a4ba6a37c2961a864d463ffee3518415a8d463b5651f8e1a8c5d8d06a31f637ea8d6af57aa308996ea8c204d3aa3167d76a8c554d5aa30a9366a8c330d1aa30c057aa8c2d8d6aa309276aa8c549d2aa3471d72a8c326d4aa3169b62a8db0bd0aa31ea77ca8d86f572a3172d04a9765463b5a99518fb1ba5462ffea9518fffb2547e8a289518621bc5461486b1518e89b4546162691518b89b85462d2ea15184cbb05462d6e81518bf7bf9462f7ebe518509b794612269e5184ffbb9463afeae5185ffb3946fafa8e51d670bd94615beb6518f5ab5947fb4296518678b99461452a6518494b1946f08a86518b7bbe9463fe6ba518505b69462af2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6895024c7a95809315a54024ebe25ff1309915fc4d7d15bf1316b34fc4c33cddf1309f328636be262ee6cf898fb9a3e261366f7898ed9ade2615e6d7898ef99431b2f13087173c4c27cd4f131df363c4c5acd0f131db37dc4ea624ddcdbb898ed6b6e263abe9b89b0ccbae26185eab898423b2e26148e8b8984bcbce263e36b3898b4db4e26128e93898bfdb8e262a4ea3898b8ab0e2616c6838984729e0a3fb1315ad5ec4c76b5bb130a5d4ec4c2eb5db13c58956c4d86659b130c2f46c4c211deb130a475ac4c25e5ab131f1b4ac4c5a6dcb13094752c4c549c8851c589c444a1627e112f989d344ae6270312d989d4c4a66262d66e98984f9b06235313080164c4c762d13135f4578c4c23056313091968c4c7c652313084b70c4c26cd431315f360c4c21c5b11181898478bfa261322be8985b9b7a263ee69e898b59bba263b66ae898ff9b3a263be68e898f04bda2610e2b6898fa4b5a2716029689b3c7b9a27921209d6d344c7ffd8d13cc894344c5acdf5131d8b5d44f4a25b51309914d44c7dcdd5131db35544c77cd95130bab4544c5835e513150d5944c31d42f61d2898400a4a263ffee289afa2a8a261182c2898fa0a0a26134afc89848caf2263e32dc898425a72261366ec898af9ab2263b56c488e644c200519131fff7a44c27cd691309cb6a44c56ad291384897244c7d05491309a56244c5ec43a1984898ed2be22618eab8898bd8b622716029889a4ffba2271282a8898abcb222615b228fac444f4225e1131d675844c25e52c01d0898400a422611e2e0898fffa82279612c089e784a02263c12ff098ff9afc262d66df0985b9a7c262b56ef0984c8abc262c42eb08e784c20051e1308f17b84c7ffd6e131f496b84c23252e1309917384c7dcd4e131db36384c2ead0e13c9097d84c275d7613d5416d84d9e3d361316317584c5835561309a5054072c27e6128b098b5ea3423e61308015984c23c5a6131e094984c7fcdc613080b5184c5acd861309b34184c2dcdfa1309f35e84c7bcdba1309914e84c5885da130a815684c7d059a130c710e98634261002f5098478ad4263e92d5098464a54261322e5098fb9a94263b66c5098ef9a14279212f90984ebae427aa82d909c4a0a642693fee9098638aa4263e82490ae484d19b5121315577884c25e5adc1b1098bffb4426189a91098b0bb8426186ea1098b87b04263ede81098f8fbf8262d7ebe098adfb78262f7e8880cf04c7e45dc130b735704c5dcd9c131f734704c5acdec1309b35b04c76cdac130ab34b04c79cdcc1316f35304c7fcd8c130d0b4304c762df4131e4b5d04c752db4131dcb4d04c58add4131f2b5504c32ad9413166b4504c7fade4131e1b5904c29cda4130af34904c212dc41315cb5104c2cad841309ab4104c7eadf8131df35e04c262db8130c2b4e04c2eadd813d5715604fb3c5981340c54a04630263ffef409848bad0262c6ed409845f9c63b281308017204c23c5481315ad6204c5d8d081317ff7c04febc570131ed96c04f57c530130c4d7404c29355013164d6404c793510130c177804c585d60130c376804c5c3d20131f6f7004c7c7d401316bf6004c56fd001317bf7ff8c2fc57fe30c7f6ff8c20bd3fe39f6177f8c75555fe309b567f8c5af51fe309797bf8c59f56fe3097d6bf8f55052fe308ed73f8e25054fe30a5d63f8c75dd0fe39df17df8fafc577e317b16df8c31d537e31f410ed27afc62b5aabf1e9f8b2fc612ca8bf1846ebcfc62ebab3f1859c85cc3a7e3080149f8c5f55c7e31fd551f8c5bf587e3162141f8c5a0dfbe30a815ef8d5195bbe309a504ef677c61002edf18638ab7c610e2cdf18fa0a37c61502f5f18b10ad7c63a42f360eaf8c20052be308f172f8c56b54be3176362f8c204d0be3f1f17cf8c2b8573e316e16cf8c7b8533e389f174f8c23b553e31efd64f8d632c106989f1bf9e856b3e3e3080158f8c23c5a3e315ad48f8c7ffdc3e31e0950f8c773583e3171140f8c5725fde34e475f78c7bf5bde308ed4f78c2465dde3097d5778d64f59de31f194778c2a05ede30c9d5b78c2a75ade316314b78c2355cde308d15378c56d58de3150d4378c79d41999faf18400aebc611e2daf18bffa6bc610a2eaf18628aabc614a2caf18fd3a2bc610aef2f185abacbc619aed2f1841ba4bc62a6ee2f18b9ba8bc6196ec2f18f5ba0bc62f62fcf184daaf3c62d7adcf185cba73c7aa828940f678c5d8d59e31fff6678f75c519e308137a78e13c569e31fa76a78c2d5d29e308377278c58dd49e31eb76278ed5c43dad84f18fffbe3c731e2b8f1a062b63c6122e718ecc78c23c5d1e315ad5478f83c591e31e954478c7825e1e3d7715878c2d55a1e3097d4878eadc411d9e0f18bffa83c63ffec0f18470a03c62f4eff718b33afdc63ecedf718b73a7dc6142eef71848babdc6162ecf71844ba3dc62d2ef7718af3addc6eb92466cebb8c23c52ee31e0973b8eadc54ee315ad63b8c7ffd0ee308ed7db8d557576e3097d6db8c7a9536e31d1175b8c33345e19ab71c5b88befb96e30ce7320462dc61002f3718478acdc62b5ad37184aea4dc62cbae3718aaea8dc63cbac371b65ea0dc613a6fd718540af5c6be8abab0eeb8c7ffd3ae30c4d76b8c585d5ae31f6f66b8c22fd1ae30c7f7ab8c557d6ae30b8d2ca9755c62ffe95718fffb95c76962a571f738b15c6189a85718b0bbe5c6186eb9718b87b65c63ede99718f8fba5c6117ea9718b5fb25c62b7e89718bdfbc5c618feb1718aafb45c6105e9171cfb0b85c72662a1718f5ab05c612f281718b3ebf9c6ac12be71a104b79c777a29e71eaa0b6f43dce308015738c23c59ce317634738c5ffdece31fff5b38c204dace315534b38e31c5cce308515338c31458ce30a514338c5fc5f4e31fa75d38c215db4e30b574d38c335dd4e308375538c58dd94e315374538c5cdde4e30cb75938c7adda4e31ed74938c5ec5c4e31eb55138c2e5d84e3ebb14138c7e35f8e315d75e38d5825b8e342094e38c3295d8e3bbd15638c92dd98e30b4d2b34631c61002) (ReplayFast.packedGroup 6 0x8c9220976ea63f229ba98fb9baea63b66aba98ef9aa6a39753170d051f62ea6134af3a98fa8acea618e2d3a99c9f859d3275308b571d4e0ea54753087948d470ea62f1a1d76c1d4f46a5fb531f915ed4c2dcdbb5317734ed4c7dcddb5316b356d4c26cd9b531db346d4c2acdeb531f2b5ad4c2cadab531df34ad4ec6a5cb53a1a952d4c23c58b53176342d4c5e35f353a9a95cd4c2935b3531e4d4cd4c75ddd3539df10eaa6a6a72352c9a98638a26a6f07af1a98ba892a136353170d0ff3746a6125291a98b86b86a62f1a1576d0d4dd3b4b025c1a98b8682f5b035308f17f54c5d8d7d5317ff6f54dc24d3d539b317754c2de55d5309f96754c7e151d5308457b54c31156d5315856b54c57e52d531df97354e30254d539e096354c7cd50d5308b57d54c32d5755382a96d54e8aa5355308517554c7e9d555308576554c2d5d15530cd77954c20dd655315376954c5cdd25530cb77154f0aa54a81a2a9d884af2a385530b8d0f5b60aa62b2efca985c6b83c3795340c56e54c23c5395317637654c5ffd5953fa296654f1ca519530c977a54c7cdd6953158f6a54c77bd29530b9f7254c76fd49531f7f6254c57fd095308df7c54c24bd715356096c54f68a5315309797454c9c7d5153f3c96454c7acd115315b37854c2ecd615316b36854c26cd21531db37054c5ecd41530b736054c2d2d01530c0b7f94c206d7e53154b6f94c26453e531e097794c204d5e531ed96794c23251e531f497b94c554d6e53f5c96b94c758d2e537b597394c208d4e5317390ed771ca68f9e87298678beca63ec6bb29bd3fb6ca77a529b298ec4baca615f2ab298f7cb2ca619ce8b298fabbcca6101eb3298b84b4ca6191293298f09b8ca6143ea3298f37b0ca62b9e83298b5ebf4a612f2587ede94eb4a5ba5309674e94c295dda531f0f296f6b4a7ca52cd29853fa34a63abef529b0ccad4a6185ed52984bca54a615b27fd4f294c23c54a5317636294d067d0a53d9c97c94c2acd72531eb36c94c56cd32530bb37494c5af5525316b36494c26cd12531db37894c5ecd62530b736894c2d2d22530c0b7094c206d4253154b6094c264502531e097f14c204d7c531ed96f14c7d253c5308c97714c554d5c53ce496714fc2251c53466d7b14fd7256c5317cf6b14c25e52c530ad97314c758d4c537b596314c208d0c5317393a797e8a62ffeba29a66f827fbb45308014d14c5ffdd453d9c95514c325d94531f374514c76fde45308df5914c24bda45356094914db825c45309795114c9c7d8453f3c94114c5acdf8530b735e14c33cdb85309f34e14c5a2dd8531f8b5614c272d98531d2b4614c5dade85309915a14c5445a85387c94a14e9f25c8530cf75214c5ec5885308714214f60a5f05397c95c14d93cdb7e1d8298ed6a60a62ffee8298fa4aa0a63a22c8299150a20a62f52f0298fa8ac0a62c32d0298ff4a40a62fbee02985b4a80a74442c0298f61a00a63a7affc985b1aff26123adfc9ac9ea7f263c4eefc9fae4abf263c3acfc98f0ca3f263e36f7c984c2adf262c06d7c984dd82d632f93080173e4ead2411e1a7c98f94b1f265a826fc8c3e4c2005f79308f15de4c56b5b79316214de4c2325d79322a155e4c7825979317a945e4dd9cc2c31f3c98478acf263b5ad3c98bb1a4f262ffee3c98ff9a8f263fd6c3c98f04a0f261026fdc98fa4af7262aa6ddc9fae4a77263ac6edc985b1ab7262d86cdc98f0ea37263a461d3efae4c789d6b9309276ae4c549d2b931f1b72e4c326d4b93169b62e4c576d0b936ce97ce4c291d73935df904d676726180299c98acaba7262d7aa9c9ce24b27278d9289c98f0bbc726146eb1c98eafb4726c33291c98617b87277712a1c98423b0726188e81c98523bfb2612f2bec98f8db7b2619369ec98b4dbbb262e36aec984a3b3b262df68ec98bfdbdb262a4eb6c9944fb5b2616c696c984e0b9b263d86a6c98b61821938d930c014364c23c5f5930cf15d64c5d8db593f6494d64fdd25d59309915564c2dcd959317734564c7dcde59316b35964c26cda5931db34964c7fcdc5930d0b5164c792d85931d4b4164c58adf993166b5e64c7fadb9930b2b4e64c77cdd9930bab5664c782599931ed94664c7a55e99308135a64c7d25a99315c94a64c554dc99308d35264c5ce5899365294264f4325f19315e15c64c2f85b1931de74c64c759dd1930b675464c205d91937b594464c935de1931e275864c7c6c3c0dd0c98ad6a43263ffee0c9ec44a83261762c0c98bd8a032610e2ff498b06afd2610eadf498faaa7d262cfaef4984beabd2611dacf49852ea3d279c926e4efba4e39256e93f0896ba4f65252e9316b373a4c33cd4e9309f363a4c5a2d0e931d2b7da4c5ec5769308716da4c2005369308f175a4fb52556931e0965a4c202d16930a0b79a4c26cd669317b369a4c75cd2693152b71a4c7c4546931e9561a4c280506931e217ea4c5b457a9308756ea4c7d553a930b191c3b7b5261002ad498fa4b35263a228d49e724bd5261502b549a336b5527aa8295498fa8b95262f9ea5498f2fb152612f28549856cbe52684bab9498f6191723b29308f14ca4c7fcdd2931e4b54a4c752d92931e0944a4c7b65e2931f4958a4f3925a293466d48a4f5505c29317cf50a4c25e582930ad940a4d0975fc93736d5f24c5a6dbc9374f34f24c549ddc9317395724c208c3ac5ce49c4848275b1c938b01257f7d927e112b6498400b592611e29649ec44b99270c92a6498b10b19261192387ac324c23c5f49309915d24c2dcdb49316b34d24c7fcdd4931e095524c7d2594931e314524d94a5e493c9095924c5f3da49309d74924c32bdc493d5415124c2b64e6d9c2498fffa092612fafc498634af1263eaadc4990c683303389308f17624c229558930c556624ff6251893bb897a24fc2256893d8896a24f41252893d8497224c264548930b736224c5acd08931ff37c24d5575709316310f0476126100298498478ba1262b5aa8498b10b2126119288498540bc1263c12b0498ad28e85ba093d8894824e5e25c093))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7352ccc2bcd8b33090b42ccc2cadf3331fab5cccc75adb3331eeb4cccc586dd3331deb54ccc7b2d9333e49944ccc7615e3331f8558ccc2ee5a3331da348ccc2e8dc333869950ccc280583330b1140ccc5995fd330ad15f4cc2055bd330aa54f4cc23b5dd33d699574cdc30d9d33ae19474cc7655ed330b955b4cc5e4c1025d6998478a5a663c12e699a45ea9a661022c6998eca829230d3308017d4cc23c5753315ad6d4cc5d8d35330a81754cc2cc555331fe1654cc5a9515330815794cc29956533419d694cc23b525331e09714cf726545330cc1614cc5a75053308497e4cc79f57933b4990eaa7726610029c998ad6bb2662ec6ac998ba0b3266113a8c99aea5bd26616aab4998409b526615aa94998b6a8274bc9330801524cc23c5893315ad424cc5d8df1331fff5c4ce4c65b1331e094c4cc3345d1331711544cf3c6591330a81444cdb42de1331fe1584cc5a95a1330cc1484cc2995c13308ed504cc227581330c9d404cc2355fe331fa35f8cc3335be330b934f8cc238dde330b45578cc2c142c45cf198478a3c662b5af7198bb1adc662ccad719840aa5c66154ae7198476a9c675c32c7198409a1c679632fb198fd1aec662b26db1985a2a6c661992eb1984e4aac66ad9a630ae58cc23c5163315ad798cc757566331f5d698ceeac4146993198400b8c662b5aa3198bb1b0c6610228319fa8cbf4661502bd198568b746616229d19a13ebb466ba96ad198476b34662e868d19bb038204bea3308f15a8cc56b5aa3317634a8cc5a95ca330815528cc29958a3308ed428cfc465f2330cc15c8cc2125b2331f894c8cc2355d2330b45548cc79f592331f1d448ccfa241025f1198400ac46611e2d1198ad6a44662ec6e1198ba0a8466113ac119864ea0466ba96fe19846aaf8663f46de198409a78661892ee19866982d135c331efd235e7386610028e198fffbd86616e6b6198e95b58662f569619a82eb98662c52a6198f14b1866f08a8619b1acbe8661016ba1984d9b686611569a198535ba866a026aa198540b2866b18a8a198b52bc86698861d90d90cc2005a4330a01490cc5995c4332d5d3f7c6886619e2c2198fb1a0866117afc19859eaf06777a2dc199d04a70663a8eec198f56ab066135acc198b4da306617b6f4198453b6063683317276a0cc7a6d28331fc7209279067d6d216ced20cc2f6d88330a47420cc229df0331ead5c0cc26b5b0337b6d4c0cc20a48ed9e819b42faa0662d36c8198ea3a20662a4ee018f80cc54f560331dff680cc31fd20330c1f47f4780663b5aa01985b1b00663ac68019ddf4bffa7efd2bfe98f56b7fa6135a9fe9b9c7bbfa62e4eafe98f8db3fa63b8e44a4c7f4e87a4d731f7e98fb1adfa6108ed7e98b23a5fa63e36e7e98f4da9fa62e4ec7e98fe3a1fa61526fbe98fc982e0b77d31f636df4c774d37d315d375f4c7ab557d322010ec172fa618028be98ed6bcfa62ffeb3e9866ab4fa7ebd293e98592b8fa62e4aa3e98537b0fa6113e83e98acfbf7a6173ebde9862fb77a615b28de8cef4c33c5dbd31f6356f4c576d9bd317271920637a68b7a1d1efaf4c76b56bd31f636af4c5ffd2bd3c9e972f4c290d4bd3164362f4c27fd0bd31eb57cf4c5cfd73d317cd6cf4d814533d3a3690f567a7a63f72a9e9bef1b8da393d317ff44f4faba5e3d3158f58f4c77bda3d31dbf48f4c7dfdc3d375c94b74687a62ad6c1e9b1be9f5f303d30c017f74c2a6d7dd316db6f74c75053dd31dd10fb87bba62ffeaee9f5b48233b9dd315ad4774c3055edd369135b74c2855add31e65168665ba6e022e6e99d10a9ba65a82dae8e374c5f350dd31f653f707eba63f96bae9b1f193e73b5d3a7c94d74ccd04a3c1eae98600aaba63b5acae98f5aa2ba761d2f2e984d4acba62b52d2e98407a4ba63e1ee2e98f47a8ba6abf2c2e98ee2a0ba63e8afce98501af3a65f4edce98f2ca73a61376ece98addab3a63e36cce9864da33a6108ef4e98f56ad3a6135ad4e986169b3a329d37d7d63b4793a6c332a4e9956db13a6148e84e98ee28e3ebf1d31dc75c74c5f1db1d31f1b4c74c5a6dd1d3171b5474c251d91d317fb4474ccd05e1d32e21144f6c3a619e2d0e9a3e7a43a615b2e0e9930ca83a655b6c0e98f56a03a6135aff69b179afda659f6df699c23a7da62e12ef698f3cabda66682cf698f38a3da646b2f76984cdadda62d36d7698acda5da62f8ee7698ba3a9da65c4241dce3b4dec650ed31fe17db4c204576d30c1133cc76da63fea4718cdb4c753dd6d30c1140d46ada62ffecb698f9ba2da63d6a09d6f9b4c579d66d3086769b4c7f9d26d31f29325e78da63f727518d1b4d9c74108dc3698600a0da619e2fd698f28af5a612a2dd6984eba75a62f2eed698bebab5a62f9acd698f94a35a63ae2f5699d2787ab36ad317f56ab4e15a52ad317ff72b4dd7254ad393a962b4c26d42e6d85698400be5a611e2b969e0d4b65a727529969e734ba5a615c2a9698604b25a6141289698f46bc5a62f1ab16985f3b45a610ce91698494b85a610f2a16984c8b05a616e681698fb9bf9a62d66be698ed9b79a62cd69e698ff5bb9a63bd6ae69a0f498fab9cd3cba94734f46a5ecd34edf5b34e8ea5acd3dba94b34e46a5ccd3ffa95334de0f58cd3a8694334c5acdf4d31ff35d34c58adb4d30cab4d34c59add4d31feb5534c7a5594d315b54534de4a5e4d308f15934c56b5a4d31e094934d2a15c4d309915134d7d1584d308c94134c7b25f8d316c95e34c7d45b8d309a54e34e2ea5d8d308715634c5d3598d315f34634c5fcde8d309b35a34c21cda8d30a734a34c2cadc8d309ab5234c7ead88d317eb4234f0925f0d31e755c34d17a5b0d308ed4c34c268dd0d3165d3e9f6a1a61002c8698478a21a616e6f06984f9ac1a61322d0698638a41a610e2e0698fa8a81a62ea2c0698b10a01a611923900ffd4c20057f5308f16fd4c31153f5341e977d4d847d5f531feb67d4c206d1f530c1b7bd4c5acd6f531db36bd4c21cd2f5309f373d4c56cd4f53160b63d4c31c50f5308717dd4c58857753) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xceb985d4a3ae6159ef6b98ffc820e36d73e4b96b5cc7ab52d7309ad735cc2b654d730c01635cc56550d73b4b97d5cc5a6d75730bdb6d5cc7ded35731d87755cc74bd5573acb9655cc917515733d9d795cc28956573d459695cc273525731ff9715cc2b6d457317d1615cc326d0573153b7e5cc29ed797308876e5cc28e539731775765cc20842ad1acb98678b32e62e8a8cb98414bd2e64a022166da5cc33c5a97320e14a5cc5f244a61e4b98623a92e6148ec4b9864da12e62d36f8b98b7dae2e62db6d8b98bfda62e641c2e8b98fb8aa2e7fbb21d2ee45cc5ffd1173c0b9785cc22d561731f5f685cc787d21731d5f705cc79bd417385d9046f702e619e280b98fb1bfce62ffebf39d39cb7ce619f29f39857cbbce614deaf3984f7b3ce63bde8f39f39cbdce64ba6b7398b4db5ce63ef69739856c82893ce731e790ae769ce7a672c739c59ca1ce75672af58fd9cd167d76731dc56d9cc7d1536731e79759cc29e526b1ab398437b2ce6133e8338c59cc5ffde67315ef599cc5dfd0671d3398bffa4ce619aee339841ba8ce62a6ec339c2ec85cdb067317ff7e9cf57657a731eff6e9cc767d3a730b9f769cc56fd5a731dbf669cc7dfd1a7308df7a9cc927d6a73c2396a9cc57fd2a73d139729cccd054a73171b629cc2a6d0a73099b7c9cc7c6d7273169b6c9cc566d32730847749cc789d527308a7649cc5d1d12731ead789cc26b56273271f39c7744e7827291398f56b84e6135aa139fc1cb78e382730847409ce08e5fc731f1b5f1cc251c4e3dde398678a78e63ec6ee39fd1cab8e61826ce398b16a38e6626ef639f21cad8e63e36d6398aeda58e6128ee63985c4a98e64e3ec6398aa4a18e6d37e1f70fd1cc33c574731f636d1cc2a4d34731ecd751cf48e55473271f651cc751d14732df9791cc5a6d647317c91d2b748e619e29239b9c7b88e6d37ea239c3ecbd72384731fb9581c608e61802fc398523af0e64ec2dc398b4da70e62ff6ec399070ab0e617420a94e61cc7fad18730c1b7a1cc5acd687308736a1cc2dcd2873160b2981790e619b6a43985fdb10e62ee284399f6887dc3f07317275c1cc229db0730aa74c1cc7c6dd073169b541cc566d90730cdb441cc2a6de0731fdb30e46c0e619e2d0398fb1a40e611b2e039f5aca80e6b052c039c5eca00e62d36ffd985edaff66148edfd98453a7f676eb2efd98f56abf66135acfd9ddeca3f662f42f7d9fdecadf661526d7d9f5eca5f663d9ae7d98f8da9f661712c7d9866da1f662f921770fdecc5ffd37b1bbd98bffb6f66aac66e00cdecc7f343a7debd98bffaaf673bd2cbd98416874fb17b317ff79ecc2a6d67b316db69ecc7bed27b317fb71ecc838547b3334161ecc7dc507b3092f7eecc30057bb31dad6eecc56553bb381e976ecc77455bb317d166ecc2e851bb31f157aecc2a556bb3099d043275767d3b295d9db6cb97662c4aa5d98b8fb17663d3e85d9a2cfbe7663b8ab9d98fa2b67663cf299d9853cb6563d3b3085f54ecc7efd93b30cff44ecd167de3b31dc558ecc7d15a3b31e7948ecc29e5c3b3261950ecc7ab583b309ad40eccaa5dfdb32d975f6cc5a6dbdb30bdb4f6cc76edddb31f87576cc229d9db3ac59476ccee75edb3173d40ac6db661802d6d98ed6a5b675eb2e6d98e92a9b66164ac6d98f8fa1b66113efad98acfaeb663b02dad98420a6b663c3eead9846caab67d6b2cad9856ca2b6765b2f2d98f3c82f3b65b31f63696cc5a4525b37df5716cedd6545b3165f616cc5a6d05b31fb97e6cd60a579b317fb6e6cc5c5539b31f15766cc5e8559b34d63666cc586519b355637a6cc286569b30ba96a6cc793d29b30bcf726cc2da549b39759626cc7fe509b308af7c6cc321571b30a256c6cc2ded31b3177b746cc33ed51b31f1b646cc326d11b3159b786cc796d61b309bb686cc296d21b316bb706cc791d41b31ead606cc26b501b363497facc5e657eb30d036facc294d3eb31d5977acc96941521af59e3acb3d668f9e8f59f2749167beeb3a219740c6dd6619e2d759d20c87d8b2eb351db73acdc6ed4eb31e2931ac71d663b8a87598fa2bed663cf2bb59853cb6d66908a9b59956db6563d6b3156b55acdf5f596b3087345acc7ecc8d91f359e9acacd6772b22ce6e9acc5e8526b3261971acc7ab546b309ad61accaa5d06b32d977eacc5a6d7ab30bdb6eacc76ed3ab31f8776acc229d5ab3ac5966acc5cf51ab32e217aacc251d6ab315476aacc7c6d2ab30c9b72acc556d4ab30cdb62acc2fed0ab31f5b7cacc57edccb1b959a6b18e0e3b2b326194cacc7ab5d2b309ad54accaa5d92b32d9744acc5a6de2b30bdb58acc76eda2b31f8748acc229dc2b3ac5950acc5cf582b32e2140acc251dfcb315475f2cc5d1dbcb31f1b4f2cc326ddcb3159b572cc556d9cb30cdb472cc2fedecb31f5b5b2cc57edacb3099b4b2cccd05ccb30c01532cc33c58cb31f63432cdf9f5f4b3f2595d2cc2e25b4b30b2d4d2cc5525d4b317d3552cc55c594b31db1452cc76845631f2598600ac96619e2d2598fb1a49661212e2598b16a89662f92c2598549a09662ae2fc598566af1661862dc598b40a71663f82ec598b7287c5358b31f63662cd87d456418c598a9ebd16611b2b4598eb0bee63a8b30cf14a2cc2424fdc5e459f5b48595b48b3082d622cc7f34648184598400be1662b5ab8598fffb61662c5298598f14ba166108aa859bc22b2166c6b288598ff9bc1661016b0598b59b4166136690598639b816616e6a0598fc5b01663a5680598ad5bfe662f56bf998475b7e6726a29f998b32bbe6613caaf998532b3e6615028f99ac62bde6611dab7998486b5e663b229799b947b9e663daaa7998eaab1e66c23a8799b5e29f473f73308015dccc56b5b73317634dcce87a5d733fae955ccd9c4d9733db6945ccf3865e73316b359ccc2acda7331e7349ccc5bcdc7331ff351ccc342d87331f2b41ccc31adfb3309eb5eccc7fadbb331e1b4eccde115db3341e956ccdbb6d9b33177346ccc7dcdeb3308f35accc26cdab331db34accc5ecdcb33) (ReplayFast.packedGroup 6 0xc28585b9a0a163c16fc858fc5af2161996dc858e95a72161616ec8585a5ab2161796cc858455a32161236f4858605ad2161716d485840da52162a96e485bc22a9217f9f2c485e042a12161232f8858fc2ae2163f72d8858adca621617d2e885b849aa2162bfec8858497a22163b5ef0858642ac217210ad085a2468233b210b4ad97042c7fe5410b2f33138f702162ec680858bffbfc161232bf05ca02b7c162fc29f058608bbc16f286af05ac62b3c16119e8f058fa4bdc17d20ab705f582b5c163e0a97058582b9c161026a7058ed7b1c162d268705c082bec162d36bb059070b6c1615629b05c0f4824bbd60b0cf15582c7d8d960b17ff4582c2d15e60b0a335982d07a5a60b15ff4982e3415c60b169b5182c2f6d860b0a474182c229dfa0b31a15e82c2e25ba0b0c134e82d81f5da0b58e35682c336d9a0bfe39503c634163b5af5058bffad4162ff6d5058ea3a54162a4ee5059070a94164e3ec50585b1a14163ac6f9058e9fae4163dead905a7aea64163f3a0c94f482c5d8d520b17ff6482c27e5120b0c457882c5615620bbe056882c204d220b16937082c24bd420b81056082c5a6d000981058453bf8175ef231a0df02c33c5bc0b15ad4f02c76b5dc0b15955702c554d9c0b1dcd4702c5725ec0b0a315b02d391dac0b17714b02cb7e5cc0b20e15302c7bf58c0b0cdb4302c2b6df40b1edb5d02c5a6db40b08ed4d02c7c6dd40b0c9b5502c7a6d940b0bdb4502c28ede40b08a75902c2475a40b0b074902c2a1dc40b9de95102c5bed840b1ffb4102c2e25f80baf795e02c7875b80b17494e02c7b45d80b58e35602c2b95980b15d14602c2195e80b1db55a02c3255a80b16dd0efa6501611e2e4058bb1a90162ffec40585c8a10162a22f8058b88ae0163c12d8058bc4a6017bff2e8058afcaa01617f2c8058467a2016125ef0058409ac0162aa6d005e002a40162d36e0058453a80175ef2abf8e002c5ffd000b20e17ffce07a57ff316b10e9f77fe62ec69ff98bffbbfe785f2aff98467b3fe743f28ff985a2bdfe61466b7f9a0f4b5fe62bfe97f9c9fcb9fe61026a7f98aa9b1fe63aa687f9d5fcbefe62d36bbf99070b6fe7b5f29bf98518bafe658fe1daed5fcc7d8d97f31f7b45fcc229de7f357bd59fcc2a4da7f354933d4e64fe61802e3f98678a8fe62ec6c3f98fb1a0fe62d26fdf9aea5af7e6119addf98f49a77e63aa2edf9846aab7e63ee2cdf9af64a37e6114af5f9866dad7e63db6d5f984eda57e61712e5f98f8da97e63d36c5f98acda17e63d0af9f9a301ae7e613f6d9f984a3a67e62e4ee9f98ffdaa7e6164ec9f9938fa27e61526f1f98eb1ac7e6192ad1f9e33ca47e63c46e1f985d085b9343f3176360fcc5ffd03f30d057f7cfdbe57df308136f7cd752d3df31d51777cc7dc55df316db677cc5a6d1df357bd0e9f7dbe63ec6b6f98bffb5be62aa696f98b82b9be63b5ea6f9ed7cb1be62d3686f98fbdbebe6114ebaf9d7bc9fe73b5f30c014d7cc5ffdd5f30a9b557cc5b6d95f320e1457cc7dc5e5f30ab1597cc7545a5f31d41497cc2925c5f30bd1517cc7d342fbdc2f98bb1a0be62ffee4f8fe7cc23c579f317636e7cc5ffd39f3e0f9767cd75cd59f30b91667cc5c4519f31e097a7cc246569f30cd96a7cc233d29f315f9727cc5c6549f35abd627cc77a509f308137c7cc7b6571f398f96c7cc5c15e1f198f98bb1ba3e62ffea8f985a2b23e63aa688f9859cbc3e63b5eb0f98e9fb43e6af7a90f98f588f013c1f317ff507cc7e1581f30be9407cdb5cdfef317ff5fbcc2465bef30cd94fbcc5c64119def798b86874fb5ef31f6367bcc74cd1ef3173305497dde718b2b779846cb5de63ac29779ac79b9de7b6f2a779d0f4b1de7f5d28779b5ccbede6ce26bb79c22c9774bb6f30a454dbcc5915d6f3a1e955bcfeba596f34d6345bce8de5e6f3505d59bcc5dcda6f309b349bcc7c2dc6f36b99590c68de63a32eb68e1bcc200506f3be797ebcf65e57af316b36ebcc2acd3af31ff376bcde1155af36edb66bcc5dcd1af309b37abcc2cad6af3c5796abcc20d52af3166572bcc2a054af31fe160bc715e6100285798588be5e6f286b979e0bc82a03b2f30b734cbcc74add2f3505d54bcc58a592f31e2944bcde115e2f3080b58bcc26cda2f30a6b48bce05e5c2f3794350bcdb51582f316a505aa605e63ffefe7985e6830d37cf31f2b6f3cc22ad3cf316b3773cc26cd5cf30b73673cc202d1cf37845282e7d9e743d287b8db3cc7d65acf30c1105c8659e63da2e679850885d234cf309d10fb8719e619e286798bb8be9e619b6ba798f8db69e62bb69a798b1dba9e61712aa798fa4b29e62c5a8a798614bc9e6b18ab2798a8882e43a4f31669493cc77443fb1e2798feaa89e63e56c2798455a09e62d66fc7984d9af1e616e6dc798405a71e6f08a1790f63cc33c558f3847905c4731e768f28c798512bd1e6100a152eda3cc7d8da8f317454a3cc20cdc8f30a93523cc254d88f30cc30a97611e62bb6f8798eedae1e617b6d8798feda61e63e36e879864daa1e62d36c8798acda21e63c4ef0798bc3ac1e63a8ed0798553a41e63ac6e079a49ea5ee340f30cdb603cc276d00f31f1b7fdcc566d7f730947397977ee62ec69fb98b14bbee62e22afb9b6e2b3ee798728fb985b9bdee61026b7b98b59b5ee63b9a6744cbdcc7d8dcf731dd3059669ee62ffec7b984da8563b0f7377e97dcc7eee75772bbb98f47b6ee62f1e9bb98f07baee6116a6ac8d5dcc5ffd9773a3b945dcc5fdde7730c0f59dcc2c3da7730a8f49dcc263dc7731d8f42ec68ee63b5ac3b98fb1a0ee62ffefdb9e45caf6e6183addb98bc1a76e61886edb98521ab6e62c86cdb98f21a36e61626f5b98b89ad6e6196ed5b98bf7a56e63f3ee5b98bdfa96e611fec5b98b76a16e63bdaf9b98509ae6e613fed9b9856fa66e6116ae9b9846caa6e7d6b2c9b99ad3a26e76d72f1b98bd0ac6e66682d1b9a6b1a46e62e36e1b98f8da86e618f6c1b98f13a06e62ac6feb985ffafae63f72deb9ac14a7ae62c32eeb9aab1abae63a5e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8a58addaa296120ec8a5854da22963a8ef0a58b03ac2963fb6d0a584caa4297964ae0a5f792833db414b0c016052c33c5014b0cb17f92c5ac57e4b0b896f92c75053e4b15494b3c7bc961802af258ed6b3c96eb928f2599a0bdc96513eb7258fb8b5c970e4a97258ea0b9c969936a7258672b1c97704a6608c392c33c5f64b15955d92c7b45b64b0bd14d92c2e25d64b09cd5592c28b41959cb258600a2c9610f2f32584b0acc97678ad3258f9aa4c9611b2e325c712a8c961442c3258ea0a0c976a4afd258bffaf4962cd6dd258b59a749616e6ed258e9fab4963ecacd258be6a349649aef5259b67b78936a4b0c016a92c56b52a4b1dad7292c5ffd4a4b58296292c24bd0a4b16697c92f4495724b0a196c92c23a5324bc9c57492c23b5524b0ac16492c2f05124b091d7892ca27d624b46e90f8a744962ffe912584c5b84963b66a1258fb9b04963a7e81258fb2bf8962f9abe25926bb78962a6a9e258a88bb89614b2ae2584c8b38962fc20998c712c3005ec4b17ff5b12f6095ac4b58294b12e2095cc4b1daf5312ea8958c4b1d414312c2d05f44b22a15d12c2acdb44b16b34d12c5a2dd44bca25050c6a89615d2cc24e512c3005144b15ad7912c2da5644bcc256912c7505244b0b417112c8a85444b0ab36112c7acd044b16b37e12c26cd784b170b6e12c5a2d384b0c8b7612c5865584b681906747309618028c258ed6bd0969936b4258672b509611229425b304b90963c06a425926bb1096e9d284258650be096513eb82584ce87c53b04b0c014c12c5ffdd04b156b5412c21cd904b1fb35fe2620962ffef025ac14ac097c04ad025850ca40979f8a092ef012c3005404b17ff6012c5a2d004b16b37fe2c2acd7f8b22a16fe2c2d053f8b1d4177e2c74fd5f8b0891126b73f1618028fc58678bdf162b5ab7c58ed6b5f1616d297c58fb4b9f1611daa7c5848eb1f163c3a87c5b304bef1611cabbc58eacb6f1699369bc58a9abaf161922abc58ea0b2f163e5a8bc585c4bcf163fa2e678d9e2c2365a78beb5949e2d60a5c78b751951e2d581d878b17e141e2c7f85fb8b08115ee2f5715bb8b22a14ee2d51b5db8be5c556e2c2acd9b8b1e3146e2c5acdeb8b0cf35ae2c27ccc681d5c58bffa5717938a092ef2e2c8a854b8b0ab362e2c7acd0b8b16b37ce2c26cd738b170b6ce2c5a2d338b0c8b74e2c5865538b70a7067472716180289c58ad6bc7161442b1c58474b47163a8291c58476b87162cd2a1c5848e8950b838b77e967746071619aafec5845aafb163dcadec5846ca7b162ffeeec5f342abb169ac6cec5df3ca3b16fafaf6c5b76dadb1616e6d6c58bb9a5b163ee6e6c58479a9b162d66c6c584d9a1b163b66fac58bd9aeb162de6dac58ff9a6b161a16eac58f25aab163a96cac58465a2b163b96f2c584f5acb163fd6d2c58f0da4b1615e6e2c58485a8b163dd6c2c58ef9a0b163bd6fcc58f65af3172c8adcc5867ba7317868aecc58bdcab3162ffeccc5cfa2a33161a0af4c58ac2ad3162f0ad4c5da22a53162d36e4c58ea3a93162a4ec4c5f862a13167c02f8c58582ae3163b5ed8c58bffa6316125ee8c5c842aa3162bfec8c5ac14a2317128a1618f862c5ffd618b46856862c5f7d218b092f7062f7d15418b15ff6062d60a5018b16197fa2c28657e8b975944a277d164e3e6412cfa2c5ffdde8bcb4557a2c57fd9e8b4a7347a2fe115ee8b17695ba2c24c5ae8b1ed90e9c65d163b5ae7458efda9d162ff6c7458ea3a1d162a4efb458eb1aed1616c6db458591a6d162e46eb458b72aad17320a1e1ce5a2c2005168b08f179a2d07a5668b498f69a2d60a5268b161971a2c2865468b97595aa270d16100283458478bf5161466bd45b849b751610f29d45ac14bb5162c32ad45850cb35172eb28d45c4a2bd516168ab545e2a2b55163c1295458fc4b9516ef92a5458a9085cc38a8b08f142a2c56b5f28b17635ca2c2bc5b28b4cc14ca2c238dd28b159354a2c7e8d928b1f5d0b11625161002f1458478ac5162b0ad145df22a451615e2e1458664a8516dc4ac1458bd8a0516181afe458ba085b437c8b08f16f22c56b53c8b17637722c78255c8b08856722d1a151c8b08e37b22c334d6c8b1fa36b22c32742e859645c2c2b9917288aa645f422b19161a0a8645f022be9162ffeba45da22b69162d369a45854dba9162db6aa458efdb29162ff68a458ea3bc9162a4eb2459070b49163ee29245d5c2b89161802a2458ed6b09162ffe82458affbf11694e6bc45938fb71163ac69c458510bb1163a82ac458fe0b3116192a8c458f7abd1163bba16e4da22c5ffda88b1f7b3ac9651162ffee445cc22a91163f72c4458adca11162bfef8458497ae1163b5ed8458642a4213308b1fb938497a117908aa845f022a3e13908b17e14422c2045e08b79435822cf805a08b1f494822fa415d609e0458bffa8116e126c045d7bca0116b052ff858453afe162c32df85850ca7e16125eef858b4dabe172eb2cf85e9c2883831f0b17ff7bc2e1e156f0b0b456bc2d07a52f0b15ff73c2e34154f0b169b63c2d564d870987858bffbee1613f2bb85e1c2b6e162d369b859070bae17c70aab85ac14b2e162c328b85850cbce16125eb385cbacb4e1703d293858558876bbc70b17ff51c2e34142bfdc3858678a0e162ffefd8585edaf6163ef6dd85ba31a7616144aed858b49ab6163d0acd858642a36161712f5858ed7ad6162f12d5859f00a56169982e585efdca96162a62c585a539857fb0b0b17ff7cc2ccd05730b171b6cc2c2a6d330b099b74c2c7c6d530b169b64c2c566d130b0b7b78c2c789d630b08a768c2c5d1d230baf7970c2f02e5430b1d1560c2f5a15030bf6857f42d07a57d0b1fb96f42d60a53d0b0b457742c58655d0b0a196742c27e51d0b97592c497da162ffeb685bc49857fbad0b17ff4b42c3414eb25e6858bffa9a162f42c68584b0a1a1610c2fa85f5acaea168d92da85867ba6a161566ea858f59aaa162b66ca8585d9a2a163e52f285924faca162f1ad2858b59a4a161366e2858ed9a8a162f66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff7b8ac33dd6e2b20e16b8accd05570997158bffb9c57fbcaa715e28ab1c56145287158494bec56128abb15bc22b6c5619ee9b15d952bac561816ab15fddcb2c5611be8b158ed9bcc563e6ab315a6b1b4c5612d69315d48ab8c57402aa315ac14b0c56143283158b0cbf4572eb2bd158467b7456125e9d158ed7bb4563ff2ad158642b3456144a8d1585bdbd4563ef6b5158f8db54562d3695158b8db945641c2a51599a0b61938a2b08d9428aeef95f22bd1155c8ac7f15b22bc9154c8ac22d5d22b7d7d548ad60a577b1c9158bffa245611bef1158bffac456eb92cfe4e88ac5ffd222b1595708af6055422b5df9608ac576d022b1ddb7f0ac2f6d7c2b17db6f0ac7c6d3c2b0c9b770ac5a6d5c2b1e9b670ac2fed1c2b09077b0ac2a6d6c2b1d476b0ac581d2c2b0995730afa8554c2b1f35630ac22d50c2b08df7d0aca27d742b1d3f6d0ac3005342ba7e5126b7a8562ffeaa15bebeb2857a42a8a15846fbc856b2a6b215bbf4b0b93a42b4d63490adbb6dc42b0b73510ac5dcd842b1f73410ac23cdf82b16b35e0ac26cdb82b1db34e0ac5ecdd82b16f3560ac7fcd982b08cb460ac27ade82b1feb5a0ac2bcda82b090b4a0ac7badc82b1df3520ac77ad882b1ecb420ad07a5f02ba0155c0ad60a521c9d8158bffa60563dcae815fff2aa056119ec815e00aa205611bef015845aac056fafaa014e80ac2c45202b1711700ac5cc4dfe5a015ac149558b802b17ff400ac2ad59fc9ffe58bffaff963a32dfe5e3f2a7f963e6aefe5845aabf9611becfe59d10a3f96e022f7e596a0adf96513ed7e58e9fa5f961802e7e5d6b2a9f963eca3d3ee3f2c5ffd0fcb59537df2e7b1411bdbbe58bffb6f9619ee9be58f94baf9797d2abe5fddcb2f9611be8be58f9abcf97eef2b3e5bebeb4f96b05293e5ddecb8f962ffea3e5c1f2b0f96aac608cec1f2c74653d89fde58bffaf7962b2adde58feea779781caede58514ab796138acde58fe2a37963e52f5e58b94ad796bbf2d5e5867ba57962bb6e5e58eeda979617b6c5e58beda17963e36f9e5864dae7962d36d9e58f4da679618b6e9e5855daa796120ec9e58ea3a27962c0ef1e584caac79611b2d1e58400a47963b5ae1e58bffa8797b9cac1e5846fa079785cafee58f9aafb9735cadee58467a7b961822eee58e9fabb962f9acee58fb2a3b9649aef6e58a9aadb962a22d6e5856ea5b961322e6e58f0ea9b963ee6c6e5848ea1b963b66fae59927aeb961316dae58500945a335cb17ff7572c74fd55cb1dad6572c5f3515cb1f657972c935d65cb15356972c2b7525cb0a597172c787545cb1e9d393a70b96fafa82e5fd74bf396b2a6bce58506b3ba3b9cb08b54e72d358dd9cb6edb5672df5f599cb0b734672c5dcde9cb1f735a72c23cda9cb16b34a72c26cdc9cb1db35272c5ecd89cb16f34272c7fcdf1cb08cb5c72c27adb1cb1feb4c72c2bcdd1cb090b5472c7bad91cb1df34472c77ade1cb1ecb5872d07a5a1cb2fbf4872d581dc1cbcb455072dc6ed1189c0e58bffa039611b2ff65e932afd9611bedf65bae4a7d97654aef65b808abd965a82cf65ab04a3d961252f765e3b2add963a7ed7658be6a5d963ecae765d6b2a9d963f32347ee3b2edd650ecb169b7db2c7a1d76cb16c76db2c589d66c99b658bffbad96119eab658608b2d9613228b658e9fbcd962a22ad64d9b2c3005a6cb17ff49b2e9595c6cb08cf51b2c304586cb60c741b2c74fdfacbad655eb2c5445bacb08914eb2c2645dacb5b510ea06b5962b2acd658be6a35963d5af5658423ad5963e36d5658403a55963c0ee56584ca8935b4acb0c0162b2c5ffd0acbae657cb2c750572cb1d3f6cb2c5f3532cb1f6574b2f1ba552cb36cf64b2c2b0512cb1dad78b2c7d8d62cb1ead68b2cd1fd22cb084770b2c311d42cb090360b2c780d02cb1f1b7f32c326d7ccb1ebd6f32c5c9d3ccb16bb7732c7a748771ae658600b39962ffe8e658672bd9961122b6659b27b59963a7e9665e374b99961942a6658be6b19963d5a86659a3fbe99617eaba658423b69963c8e9a658f01ba9961546aa658f8db29962b368a658642bc9962bb6b265867d9ae33a4cb0cd54932c22d5c4cb4d635132df5f584cb17ff4132d558df8cb0a195e32c5865b8cbbbd94e32c24bdd8cb08cf5632e5d6598cb1ff94632c76bde8cb0c855a32efb15a8cb0a254a32c24a5c8cb1f7b5232c33dd88cba3b94232c5a6df0cb1d155c32c8385b0cb0ab140f4661962ffee865b849aa1962bfec865dad2a21963a32f065ced2ac19619eed0658f94a419797d2e065846fa8196116ac065ac79a01961622ffa5eed2afe962c52dfa584a2a7e96f08aefa5992babe977cf2cfa5bebea3e961016f7a584d9ade9614d6d7a5866ca5e97974ae7a58b4da9e961536c7a58b6da1e963bf6fba58bfdaee963a8edba58a93a6e9641c2eba599a0aae97c48a1f70e5d2c5ffd174bb3a579d2c5da5f089b3a58ad6b4e963ffe93a5850cb8e963fd2a3a58b8eb0e9611da83a5ac65bf6962cbabda5b13196353bb4b0cd940e2676961252f5a4f6d2c7d8d5b4b0b6366d2c758d1b4b085337ce7d69619b2e5a4dad2c5ffdab4beee94ad2c7d64119de5a5846ca9697ddd2c5a5d1bca1697534af9a58bffae6963dcad9a5aca9a669611bee9a5d8d0afb13534b0c0164d2c5ffd134b1f3578d2c22d5634b08df68d2d5825234b6e0970d2c9c7d434bdaa560d2d77e5034bb7597f52cb5057d4b169b6f52ca27d3d4b1efb7752c549d5d4b0b636752dba051d4b0c017b52c76b56d4b1d416b52c33952d4b17157352c7e754d4b1e1d6352d3a850d4b1e037d52c230d754b48193db476a962ffe9aa58aedbaa963fb6aaa58f8db2a962b368aa58f13bca96154e7892d952c5ffda54bcbe9067b64a962ffee2a58acaa8a96158ac2a58ae2a0a96e126fca58e99af2962e66dca58459a72975ef2eca58b93ab2963e4ecca58453a3296194ef4a58553ad2963e36d4a5864da52962d36e4a58f4da92962b36c4a5866da12961076f8a5855dae29617f6d8a584c3a6296108e) (ReplayFast.packedGroup 6 0x1e255e9ac2495ba6b15254e9ac7b9dda6b0ad7569ac283d9a6b0c6f469ac5c7dea6b169f5a9ac7a7daa6b179f4a9ac7e7dca6b0901529ac5c058a6b086d429ac59b5f26bb8355c9ac21e5b26b08d94c9afa8d5d26b5953549ac587d926b4d63449aec4d55469f135aefc87ab3626b08f1689ac5d8d226b0c11709ac7e45426b0b73609ac5dcd026b08f37f1ac5acd7c6b09b36f1ac5ecd3c6b1ff3771ac7cad5c6b1feb671ac242d1c6b0b2b7b1ac7b2d6c6b4abd6b1ac75552c6b0b55731ad84754c6b573d631ac204d0c6b664d7d1ac2125746b15f96d1af8d85346b16d324c77a8d6141ad5d4d51ae20d5946b0c0d451adb895e46bbbd5591adc835a46b1f91491ad4835c46b080b511ac582d846b0811411ac5acdf86b09b35e1ac21cdb86b170b4e1ac5d2dd86b0ccb561ac57ad986b0c8b461ac306de86b41e95a1ac29a5a86b1fe94a1ac33a5c86b1539521ac24e5886b0863421ac2d15f06b1d430bfc6e0d614bed835bb85a60d6136ae8358b5eaa0d7d032c83584bc8773b106b1763781ac5ffd606b1fff681aeef55206b720d701ac5e45406b1f91601ad4835006b080b7feac5c457fab08116feac5acd3fab09b377eac74ad5fab17ab67eac23ad1fab08ab7beac29ad6fab16eb6beaf1f552fab08e373eac2f354fab09fd0bea71f562ffe87d58fffbef563afa6c9cddeac23c5b7ab17ff4deac2dcdd7ab177355eac5acd97ab09b345eac7fcde7ab1f2b59eac2bada7ab0b2b49eac33adc7abfdd551eac5c4587ab1e0941eac20449079fdd58bffaf757c4f2ddd5a431a7756b1860834f6eac7ad55babebb166ead08251bab56097aeac200d6babbbd10ec17575611e295d58ff2b97563f96a5d58615b1756145685d58b59be7563b66b9d58bd9b67562ae699d58ff9ba7563ee6a9d585f9b2756e41a89d58bc8bc75610e2b1d5846487c43a3ab0cf148eac7d8dc3ab0acd50eac5b3583ab0a9340eac58b41711fed58acaafb562d22ded58aeda7b56b2faeed58f8dabb561606ced5862da3b5615765574fb6ac7f1cd915b6d584da9d973adab1f2965f465b57aa82e818f36ac7ffd4dab157f38c771b562ffe86d58f7fbeb5613febad5864bb6b563e6e9ad58ac7bab563bdeaad585cfb2b563b7e8ad58bbfbcb563efeb2d58affb4b576b4a92d5fe6ab8b5619eea2d5c16ab0b562f72b794c16ac5ffca6e5fcd58f94af3562af2dcd5dbcaa735619b29444f66ac5ffd59ab0a29666ac24a519ab16457a6ac251569aba4d56a6aede5529ab15ff726ac55e419eda4d58600b135619e284d5c6aabe357d6aab8d58f9ab63578eaa98d5ceaaba35786aaa8d5c06ab2357baaa88d58f28bc35612a2b0d58b44b43563d1290d5859bb83562d6ea0d584dbb03562d7aa6e0c06ac3005feab0cf15faac5905beab09894faac5625deab1f1757aac265d9eab1e8147aac2c25eeab1d975baac779daeab9a554baac5af5ceab157953aac5b64eb1dc7558b7ba1d5618eefb55847baed562ceedb5585bba6d563b6e49fef5aaef55556ab16f765aac31dd16ab08f779aac59dd66ab0c6769aac2ddd26ab1db771aac5e5d46ab52f30f3b70d5612ce8355852bbf55797d21e0edeaadd724602ddd55e5f4a8ee33aab171776aac74dd5aab099f66aafd7a42ebd8d55866abd556116ab555e2aab55562e2e95558e9bb95562d1ea555f82a87ddb8aabe65542aac2bddf2ab1ef75caac5bddb2ab0c774caac23ddd2ab167754aac319d92ab0b7744aac76dde2ab179758aae8de5a2ab16bd48aac26d5c2ab0bb750aac5b6582ab7fdd40aac5a6dfcab1d475f2adb22dbcab1dc74f2ac7f1ddcab1f1b572ac7a6d9cab1647472ac26b5ecab1ead5b2ac55ddacab1fcd4b2ac20b53bd1e655d82aa9956bcbac655dd2aa1956132efa558b5bbc15374abaa556d2ac2b6544a99a558f4bba95746f21566d52ac33c594ab1689452ac7a25e4ab0b37592ac26dda4abd181492ac26d5c4ab16bd34df6895704aac2558f8bbc15304ab0c017e2ac33c578ab7a5d6e2afc15538ab1641762ac278558ab15e1662ac778518ab09897a2ac7a5d68ab0b816a2ac2c2528ab0889722ac765d48aba379622ac26d508ab16bd7c2ac559d70ab4bb56c2ac5d1530ab79f3742add09550ab169b642ac7ff510ab1527346a7c156136aabb8d82ac7715a0ab1f45482ac5b15c0ab1579502ac79e580ab0a79402ac7e3dff2b09b75fcac765dbf2b0a1f4fcac2ffddf2b0a7f57cac5bfd9f2b165f47cac26d5e6b1f795e8c88597b6f2b17ff6bcac7ffd2f2b1eff73cac27fd4f2b0c9763cac7cdd0f2b158f7dcac57bd772b1def6dcac767d372b0b9f75cac56fd572b1dbf65cac5dfd172b1f7f79cac25fd672b939571ca74e56111a1d3ec9cac5ffddef1e3958bffa8e562b2ac395cc32a0e563d46fd95cb8aaf6562b8add958412a7656184aed958e99ab6562e66cd95d7bca36562e4ef5958f93ad656114ed5958653a5656154ee5958f8da96561936c5958b4da16563d36f9958acdae65619b6d995855da665617f6e99584c3aa656108ec9958483a26561536f1958ea3ac6562c0ed1958feda4656132ae195ef4aa86563eb2c19584a2a0656119efe95c0e2afa57254a08deef4ac5ffd3d2bc495774ac237d5d2bcc95674ac7cd51d2bef257b4ac33dd6d2b09296b4ac30052d2b0cf1734ac5ffd4d2b1d3f634ac5f350d2b24d77d4ac7d95752b0cad6d4ac3245352b0891754ac54d5552b0b89654ac9b5d152b1d41794ac2965652b1789694ac7525252b17df714acdb3d452b0c0d614ad2a15052b09997e4ac233d792b17ff6e4ac3045392b0991764ac74fd592b1511126b732562ffe8c95bebebd257a92ab4958494b8293a92b17ff4a4ad60a5c92b2fbf524ae4a94119dc495845aa12569ac6f895bebeae2571e2ad8958494a6256ddb6e89585b9aa2562ee6c8958fb9a225611e6f0958b59ac2561366d0958ed9a42562f66e0958b79a82563fe6c0958465a025613d6ff158579afc561216df158f75a7c563be6ef158ef5abc563d96cf15d00ab0d131e2b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe0d8e95b78362b669e0d8a95bb8363d2aae0dd106b38362afe8e0d8a8bbd8363c6eb60d8647b5836153e960d865fb983616bea60d8bbbb18378ed2860db962be8368562ba0d99a0b6837f1d29a0df906ba8363fbaaa0d850cb28362c328a0da8ed8a95be41b6c075906c5a55a41b0b834906c3045c41b08a5377668837041ac20de1aa876db041b940d6e067f0362daebc0dddfa8787bb81b0cf14e06e3035d81b1e895606c2add981be3f504eb630374deaf40de5f4ad036fc12d40d857bb1da3281b0c017206c33c5481b0c416206c562583e9840d8600be03619e2b80dcefab60375bea980de006ba0361482a80d8b20b20362bc2880d85f0bc0363bceb00d9710b4036102e900d8aa3b803649aea00d864d8241b801b0c014006edfd5ffeb15415ffac295dbfeb1f0f4ffac2e3ddfeb8ff557fac76dd9feb1f2961aa63fd611b2f7f58bdca23d36febdbf56bfac5b5d2feb085f73fac787d4feb7e0963faeefd50feb17b97dfac236529d1bbf5eb6a859dbb7ebabf54dfad8665d7eb49db04236afd717eacbf58fdcb1dd317eb08d979fadf5f567ebbdf569fae8fd527eb0ab771faf1da4b2a5a3f5ab048b88387eb275d41fac57adfbeb16a51aed6f7d619beddf584ebadbd33beba2f576faf37d55beb08d9736a737d7cbea8df58eafbd7d6c332b5f58b23b57d63d3695f58fe390773cbeb08d952fadf5f58bebd9f542fac279df3eb16d75cfad2a743c3dd9f58600a67d7fdeae9f58620aa7d61482c9f58f40a27d61702f1f58ef3ac7d6fa62d1f5a158a47d783eae1f585d8a87d68f4a0816e0fac319d03eb1f2914137fbd79deabef584ebb7bd6b2a69ef5e3b4bbbd61372aef58bdcb0da39debc8f5477af6bd5edeb86f55b7ae9bd5adeb0bb14e7a65bd63b66e6f58ef9b22d34deb1e77637ac7ca5baa986f584dcbebd72daabaf58fdc85b7bb5eb1f634d7ad0825d5eb5609557ac760d95eb3b7f457ac200de5eb0a93597ac2a9da5eb159b497ac7f6dc5eb5df9317968bd63ffec2f58f4ba0bd6156efcf58fdfaf3d62afedcf5a54e8337b39eb88f5767ae33d559eb1e6f667af1da596e18cf5e47abd3d6953ab4f5fc7ab53d746f294f5a1dfb93d6129ea4f5bbbab13d7b4ea095ec27ac5accbe89f8f5ac14ae3d65f7ed8f584a7a63d612bee8f5b292aa3d6bbf2da74e47ad2a743c1d88f58feebc3d70eeab0f5e07ab43d63c1e90f5a28cb83d65f7ea0f5bb7a9f82381eb4519407acbefdfeeb76f55fbadf825beeb0cf14fbac7d8ddeeb095f57bac5cf59eeb0cbd47bacb885eeeb590d5bbace825aeeb1d474bbad77e5ceeb09ad53bad69f43d59c7758b5e90efb0eeb41357dbaf2dc43cddbb758678b6dd63ec69b75866abadd69ac6ab75b76db2dd616e68b758bb9bcdd63ee6b3758479b4dd62d66937584d9b8dd63b66a3758bd9b0dd62de683758ff9bf5d61116bd758465b75d63fd69d758579bb5d61216ad758595b35d63dd68d758ef9bd5d63bd6b5758f65b55d7fcea9575867cb95d615f2a5758b7cb15d63df285758407be5d63fdeb9758b84b65d6191299758f09ba5d62a26a975f73ab25d6143e89758b5ebc5d6143eb175bbbab45d616de9175d0bab85d612f215ced0bad545582eb0a2540bad5d64ace5fe75da3aaf9d7a4eade75e39aa79d7eceaee75ac14ab9d61432ce758b0ca39d72eb2c7b4fb3ae8de56ceb5dd56b3af19d52ceb1f3f733afa0654ceb09790fe7719d7b4ea8675f20cbe9d7d032ba7584bc8213bb4eb628b4d3afdcd5d4eb1dc7553ac7f1d94eb1f1b453ac7a6de4eb1647593af59543d59d27585c7a49d7f8eae2758effa89d6eeeac275f40ca09d612f2152efe3ac2cfd78ebc8b56e3ac7f7d38eb5dd5763adbd3558eb5bad663ac7c6d18eb16477a3ac251d6831b4758ad6b51d62ec694758feeb91d780eaa4758fc1b11d61086847585c7be1d6773ab8758b5eb61d62e7a9875865eba1d63a8ea8758effb21d6741288758b4dbc1d618c6b0758606b41d617b69075859fb81d63fbea075aefc96eb380ebc735403ad581dff6b2fbf5fdac5865bf6b71bb4fdaf1ed5df6b16bd57dac2cbd9f6b16cf47dac5ebdef6b1ff95bdad4435af6b590d4bdac31e5cf6b0c8553dad77e41449c7b58ad6a1ed62ec6fbb5a0f4aeed7a02adbb5c4a2a6ed6168aebb5d9daaaed6175acbb58faea2ed63f46f3b5b11d8298b676b080169dac23c5276b0ce971dacbacd476b1521371d70ed63b5a83b58fb1bf6d6183abdb58bc1b76d618869db58521bb6d63c86adb58589b36d62e268db58b5bbd6d611feb5b58b76b56d6142695b58bdcb96d6136aa5b5ccdab16d69ac685b5d4dabe6d63fbab9b5ab03b66d65f7ed1b4ccdac2b7dd36bc7693f046a6d69ac6c9b5d75aa26d6b052f1b5d00aac6d61432d1b58b0ca46d63a5ee1b58567a86d616d2c1b5b8dda06d61752feb58ffcafad6175edeb5863ca7ad6190aeeb5a85482ae35d6b0bff675aec2051d6b1e637b5ac789d6d6b09276b5ac549d2d6b1d27735ac7c6d4d6b0c9b635ac5a6d0d6b1e9b7d5ac576d756b16fb6d5ac561d356b1f7b755ac291d556b17c7655ac7fed156b5df9795ac26b5656b1ead695ac760d256b15cd715ac5bf5456b33a1615ac33c5056b6edb7e5aef9e5796b0b736e5ac5acd396b1ff3765ae52d5596b16cd665ac2e25196b1e857a5ac74bd696b1ff96a5ac25e4144994b58600b92d611e2a4b58acab12d6139a84b58bc4be2d63c12b8b58b88b62d6146a98b58632ba2d62e2aa8b59b9182a53916b0c0d445ad62149509f0b58506b0713616b1dad685ac5875216b09e7705ac29bd416b159f605ac317def2980b584da92113fe6b16b35f9ac74adbe6b17ab2a2167cd6108eef358b23abcd63e36cf358f4da3cd6128ef6d4fb9ad94956e6b5df96b9ace8052e6b09ad739ac300d4e6b1ffd2dc671cd6180287358ed6becd63d52bb3584d4b6cd62b529b3584b3bacd614aeab358407b2cd63e1e8b358f47bccd6171eb3358bc7b4cd63f02933584f6b8cd6136a5f48d19ac2005866b15ad419ac5895fa6b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc2d8aa8b70b613029c2d8bc0bb0b61a12ac2d8f84b30b6136e8c2d8b5ebd0b6ba9eb6d4da16c2d3da85b0a7f4a16d8665c85b16bd4f9a690b619e2c42d8ec4a10b63eaebb74fc16f1a35705bfb754206760b743d2982d8ab0ba0b76f9aa82db76db20b62f72b260c416c5e5de05b1f295816c55e554a9d02d8494a40b743d2c02cf016c5ffd405bbfcd067b700b62ac28fccc016c7ab5ff9bd65504d66ff363e52ebccefe6c2234167d9fcddc86bbf363ac26408d7e6c5c342a3dcfcd8b8685cfb1f9bfae97be6c21e58389b7cd8bdcb1da3af9ba1e94be6c55858769e7cd8eb0ae4334f9baa550bcb71f36156e87cdf5e682bdbf79b0cb55de6c54f5b79b1d614de6fd9e5d3d1ebcde5f4beee3579b1fff354772f363e528bcd8bc6b7553e79b0bb159e6c24a5a79b087974e664f36116ae3cda6b1a8f36ddb6c3cdbebea0f3616e6fdcd8bb9af7363ee6ddcd8479a77362d66edcd84d9ab7363b66cdcd8bd9a37362de6f5cd8ff9ad7361116d5cd8465a57363fd6e5cd8579a97361216c5cd8595a17363dd6f9cd8ef9ae7363bd6d9cd8f65bb9d3339bb1a970787a73619e2a9cd8fb1b273615b289cdc066bc7374e9ab1cd867cb473615f291cd8b7cb87363df2a1cd8fb3b07362e1281cd8644bfb363c26becd8a89b7b3611b29ecd8600bbb362b2aaecd8b48b3b37e59a8ecd865ebdb365c42b6cd858ab5b36128e96cdcd26b9b363e36a6cd8f37b1b362f3686cd855dbeb363d8ebacd8ee3b6b3614069acda612bab362b06aacd8450b2b3615fa8acd9d5f87d83e59b0c015966e9335a59b1e8d4966e6935c59b1e6f5166c280d859b41dd4166d3095f99b2fbb5e66c92fdb99b1dc74e66c7f1dd99b08a15666c2395999b1f1b4666c7a6de99b175b5a66c74eda99b1e7b4a66c309dc99b16473638693361802c4cdd066a13363cdef8cda0eeae336914ad8cda612a63363b8ee8cd85e3aa337691ac8cd8450a23363e36f0cd864dac336149ed0cd8b8da43362d76e0cd9d5f87503419b9a4d6066c5c3416dd80cd850bbfd36f116bf4d846cb7d36108e9f4d8b23bbd363e36af4d8f4db3d36128e8f4d8fe3bdd365c42b74da0eeb5d36d916974d8eafb9d37e02a0b4ed3a6c20058e9b08f143a6d1eb5f69b590d5da6d77e5b69bf54d4da6c3385d69b0ae155a6c5805969b16f145a6c2365e69b099159a6c2dcda69b177349a6c7dcdc69b16b351a6c26cd869b1db341a6c59adfa9b1feb5ea6c2bcdba9b1df34ea6c77adda9b582956a6d07a59a9b0c7146a6d17a42da1f54d8600ad53619e2d54d8ed6a55363ec6e54d8acaa9537549ac54d8b86a1536c97af94d8f56ae536135ad94dadd6a65363f9ae94d8416aa5373bd2c94d85c4a25363e36f14d8bc4ac5363d9ad14d85fda45363d8ee14d8ee3a85361526c14d8453a05362d36fe4d854daf9363a8ede4d9710a7937b4eaee4d85c1ab93615face4d85cea39362e2af64d8b50ad9363a82d64d85a0a593611b2e64dcd26a99363cbec64d84a7a1936950afa4d8608ae9361322da4dc27aaa1a3349b08b57526df5f576e9aa4dfe26b29363d1a8a4df7c6bc936f6d2b24d8ea8b493612be924d8638b8936116aa24d8ef9b093611b2824d928294173f89b1edf5e26e5135b89b1fdd4e26cb885d89b0b155626d5825989bdf754626c2365e89b08b55a26d8035a89b6b19424665137fd1ae44d846ca9137d09ac44d845aa1137011af84db76dae136c01ad84db58ca6136b052b08cf426c3005509b15956426c257d109b0a037826d19b5609b41dd6826ed235209b1dc77026c553d409b1f1b6026f7c35009b08077fc6c781d7f1b0ac16fc6c26553f1b4c9b0ea07be363b5aaf8d8acab3e363d1a8f8d8f56bde36135ab78de8eab5e36159a978d8b93b9e36114ea78d8f8db1e362d36878d8f83bee363d8ebb8d8ee3b6e362e0e9b8d8ea3bae36176aab8d9710b2e36d9168b8d85c1bce3615fab38d85d2b4e363b3a1774c9c6c2005c71b08f151c6c7ffd871b088141c6c3205fb1b0c515ec6c2945bb1b17f14ec6c7fc5db1b080956c6c7e9d9b1b0b5746c6c335deb1b08375ac6c58ddab1b09374ac6c54ddcb1b08b752c6c32dd8b1b0cb342c6c2b65f31be68d5cc6d6435b31b09294cc6c21e5d31b1fb154c6d77e5931b09f344c6c5fcde31b16b358c6c21cda31b166b48c6c7fadc31b17eb50c6d07a5831b47ad40c6eda3417adfe8d8b8dafa361536de8d84cda7a363e36ee8d8b4daba362b36ce8d8ee3a3a36114ef68d8ba3904936d1b170d6b46d6eb52d1b63eb0aeb79a36172ea68dfa46b1bd38d1b17ff4346c7ffdf51b75c95d46de565b51b16b504bf66a362bb6ea8d85edaaa363fb6ca8d8f8da2a362d36f28d8acdaca363b8ed28d8ea3a4a36154e7f90f146c5ffd451bfc8d0fbf70a363ffe828dc05a879fbf91b0cb324226f23614eedc8d84468547b391b088d04877b23611b2ac8dfd74b3237e0320a14c646c2234127df48d8bc682e5b691b1d196a46c30456ad1948d8b14b92369526a48d992bb12368fd22a56c246e0235f11bb08d5c46d4175b11b78454c46c7fcdd11b160b5446c5acd911b08734446c57ade11b0c1b22f46c23616e6d08d8fb9a42362d66e08d8ed9a82363fd6c08d8ef5917a3011b1d457f86d07a57e1bbd0d376d77c3618029f0d8678bbc362b2aaf0dbfeeb3c36c5168f0d8b4dbdc363b8eb70d85e3b5c36104e970d8f8db9c361936a70d8403b1c363c0e870d8b93bec361876bb0d8b5db6c363d4e9b0d84cabac36dd36ab0da64db2c369f8a8b0d8ea0bcc361712b30da4cdb4c36c162930d8fbeb8c363d9aa30d84a9b0c362f32830d8ba4bf4362fb21fc2de86dd9a43fd5dd0d8400a743611e2ed0d8b35ab43612d6cd0d8ab5a34362d66f50d8ed9ad43610e6d50dbc1ea543613e6e50d8f05a94361816c50d8fd9a14368d0a7484fc86d12143c11b90d8fffb6437081a990d8514ba4362c52a90d8494b24362c8a890d84a2bc436f08ab10d992bb4436fafa910d8ff9b84361816a10d8505b04362d66810d8ed9bf8362f66) (ReplayFast.packedGroup 6 0xb01d780ee805546f1b01d8fffb4076d80e901d8ba7b80763fba77dad00ec26d5d799c01da364a0077d9aaffedac14affb7402adfed850ca7fb62c32efeda8edabfb76fdacfed851ba3fb616eef7ed84dab93a36fdb09b56bf6fafb52fdbfbed73f6f75554fdb17b763f6c2edd0fdb9bed0fdb7efb63caebbed8eabb6fb62aae9beda8869d0cbd7db8bed55f6faf3597db0a790eab62fb62f6ef3ed863c87edb67db0c0169f6c33c527db17ff71f6c7ffd47db0c4161f6c290507db16417ef6c27857bdb15e16ef6c77853bdb098976f6c56255bdb151766f6c7c5d1bdb0c977af6c7a5d6bdb09976af6c2e052bdb0b0972f6c22254bdb0c6762f6c32cd0bdb1f297cf6fad6573dbf6ed6cf6c591533db784574f6c7fcd53db0c0b64f6c5acd13db1db378f6c5a2d63db15b368f6d1b2523dbecd570f6fef3543db582960f6e523503db55637f76c28657ddb16196f76c26d53ddb0ad97776c559d5ddb1d676776d476d1ddb510d70b67dbb7cddab6ed8ef3b5bb63d6a96ed856cb07d3cddb0cd55376e53b58ddb1d974376c55e5f5db0ad95d76c26d5b5db16bd4d76da6fdd5dbcaed5576ee15534a9caed8478a2bb62f42f2eda364acbb63ee2d2ed8559a4bb62b66e2ed8ea8a8bb62d66c2ed8ed9a0bb616e6fced8f05af3b61816dceda3d6a73b6135aeced8f56ab3b6169accedc6b6a33b62acef4ed8608ad3b76cf2d4ed8b888e81329db1fb97276d60a549db09b56276c2b6509db1f637c76d443571db47ad6c76c26b531db1ead7476c2d3551db896d6476c5e8511db16617876d1b2561db0ab36876c56cd21db16b37076c76cd41db0cf36076c782d01db1f8b7fb6c332d7edb15eb6fb6c302d3edb0b8b77b6c206d5edb091967b6d07a51edbf36d7bb6c559d6edb8d6d6bb6cb8852edb094773b6c551d4edb1d4763b6c7c6d0edb0c9b7db6c5a6d76db0abb6db6c56ed36db08a775b6de7cd56db68c365b6c2a4d16db16c530627cdb611e2b36d8bb1b4db61822936da97eb8db6b57aa36d8b88b0db61026836d8f04bf5b62bf2bd6d8524b75b6168a9d6d8669bb5b63f46ad6d8531b35b614ea0ad0c6b6c7d8deadb628b5ab6dff75aadb1dc74ab6c5a6dcadb1f1b52b6c5fed8adb09bb42b6c2e1df2db17275cb6c2a55b2db68c34cb6c2cb5d2db0a9354b6c2b9592db160538da625b7402af16dab03ac5b62aced16d8eb3a45b6e376e16d8f3ca85b63ff2c16dbde282d9b02db17ff7f36c7ffd7cdb0bb16f36c24a53cdbd3ad7736c7a8d5cdb08796736e99b51cdb15177b36c7c5d6cdb0c976b36c7a5d2cdb09977336c32cd40d9a66dc336b2cb38cdb5c8b054a619b734dafa6d8be2ae9b61966da6d84b0ade5334db1f637536e49b554db17836536c2c4d14db17137936f61b564db59536936eceb415bd926d8fb1b89b738daa26d8f89b09b61126826d867fbf1b7b0dabc6daca9b71b7675a1f5ece36c5ffdd8db946d5636c76fd98db1fbf4636f61b5e8db09b55a36df825a8dbb3ad0eaf651b62ffee46dc836a91b63dfec46d8f9ba11b62b1ef86d8ef7ae1b6173e986cec36c2835a059986d8bffba1b612c2a86df5acb21b6b052886dcb8abc1b785cab06d9c17b41b6ddb608dec836efeb5c0db0ab75036c2b6580db09614036fad65ff5bfae967d66feb615b2dfad84b0a7eb6fafaefadfd74abeb7af5acfadf85aa3eb7f05af7adb76dadeb69ac683ccebd6c56b52f5b176373d6c7e0d4f5b084363d6c217d0f5b9f2d7dd6c2005775b0a0d6dd6c54f5375bec8d75d6c318d575bc3f5060a72eb610028bad8530bceb63f420a80d9d6c25852799d3ad8ad6a4eb62ec6e3ad8bffa8eb63ffec3adb849a0eb75e5afdad8bc1af6b63d2eddad855ba76b6171eedad8ff7ab6b610becdad8fdfa36b619fef5ad8fd6ad6b614dad5ad8671a56b613c6e5ad8f7fa96b62afec5ad8effa16b615b2f9ad8678ae6b612c2d9adf5aca66b62f72e9adbbbaaa6b73e5ac9adef96a26b63d6af1ad866fac6b6ddb6d1ad85b9a46b62ee6e1ad8b59a86b61366c1ad859fa06b61566fead8ff9afab61216dead8595a7ab63f56eead8675abab704eaceadd556a3ab777a2f6ad8641adab6128ed6ad8ea3a5ab63e36e6ad8b4da9ab616f6c6ad8b53a1ab617b6faad8453aeab6d3e6daad8b96a6ab6105aeaade63c82e23555b17ff6556e8ab5155b1d7d7956c333d655b4e0b6956c7f7d255b080d7156c3294ece9a2ad8400b0ab611e282ad8fb1bf2b63ffebcad8608b72b7a15a9cad8f04bb2b63e92acad8b88b32b7225a8cadd856bd2b63fbeb4ad8666b52b62d9a94adab39b92b62d36a4ad8453b12b6134e84adb4f9be2b62b9ab8ad8fe6b62b660ba98ad8549ba2b62ccaa8ad8461b22b63c0a88ad8540bc2b6d6da0952d856c20349509d0ad8bc4a42b62bf2e0ada342a82b7225ac0ad8fefa02b6105aff2dab39afcb62d3669f2ef96eedd508199f2dfc16bbcb6136abb74d796c5ffd9e5b1fff4796eacb5ee5b09ff5b96c325dae5b1f374b96c563dce5b1def5396c2e7d8e5b1dbf4396c7dfdf65b097f5d96f1b55b65b15614d96d654dd65be685046f6acb7165acb2d84b0b9b53165b1dad7996c7d8d665b852d6996c3075265b0c437196c290d465b1e436196c2c4d065b17137e96c265d7a5b16b76e96c5bb53a5b0a137696c2ffd5a5b8d2d6696c5b65c3018d2debe6bd4b6b2a6b52d84dab54b62d7a952d856fb94b612c2a52df5acb14b62f72a9b4c296f60b5f25b09615c96df5f5b25ba3794c96c2b65d25bb0b55496f0a35925bf82d4496c3355e25bc7355896c5ee5a25b09b56716644b619e2e12d85c4a84b7d8f2c12d8aeda04b63fb6fe2d8f8daf8b62b36de2d8423a78b63c4eee2d8553ab8b7db4a0aace716c30051c5b0cf17b16ed0b56c5be22d6b16c27852c5b15e17316c77854c5b09896316c7a050c5b0b817d16c2c25745b08896d16c765d345b15677516ddc2d545b16bd6516d5c2d145b628b7916c7d15645b16c56916dc6d5245b1ffd3a12788b61802a22d8678b08b7485a822dddbabf0b612a2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7b53eec2fed8fbb1dc743eec789df7bb16a75deec256db7bb15bb4deec25edd7bb15fb55eec2b1d97bb0a9b45eec7eede7bb1d4759eec32eda7bb0aa749eecb65dc7bb2e2151eec246587bbc5dd41eec2dfdfbbb1d635eeee11e5bbbbeddd4eeedb1d4dae9eddd8ed6ab7763ffecddd8ba7a37762a32f5dddb3cad7762a22d5dd8aaca5776acc6e5dd8581a9776caea1e1ce2eec23c50bbb1dad7ceec7d8d73bb1fff6ceed60a533bb41e974eef3b7553bb174f64eec546513bbb67978eefcdb563bb151168eec5c4523bb0b4d70eec556543bb68c360eec782503bb0b037f6ec7ff57dbb0a936f6ec7d353dbb0953776ec78755dbb09c30aef73b7618028edd8478bdb762b2ab6dd8b48b5b763a3296ddc26eb9b763c12a6ddac62b1b768e0686dd8a88beb77a5babaddebaeb6b762c229add85e0bab762d02aadd8ae0b2b76192a8add85b8bcb763d62b2ddceae85b93a5bb0c01496ec76b5c5bb1fff516ec7abd85bb1dd9416ec28bdf9bb1ed95e6ef49e5b9bb1d414e6efd375d9bb5c63566ec2dc599bb1e69466ec7684ceb1f4dd8bb1ad3763aa2d4ddaea5a53761026e4dd8511a93762e0ac4dd8e9885ce309bb08f17c6ec7ffd71bb0af16c6ec5c4531bb4703746ec5f8551bbd75d646ec7abd11bb1dd9786ec2c1561bb0b45686ec28bd21bb0c01706ec76b541bb1763606ec7d8d01bbd2797faec5fe57ebb1d416faec5a4d3ebb159377aec2a4d5ebb1fa367aec300d1ebb08237baec7a0d6ebb57b53af975d761802975d8bb1b9d763ffea75df1aeb1d762d02875d8558bed7615d2bb5d8f5cb6d7616e29b5d865cbad761046ab5d8aecb2d763f468b5d8be8bcd7617b2b35d8aefb4d77fdaa935d8ea19ef23c6bb0c0151aec76b586bb169141aec7505fabb0a915eaed266dbabb1e1d4eaec7ff5dabb16e90eac6b5771cbacd5d8fffa35764ba6f55d8b4dad57617b6d55de2aea5577ccbae55d85bfa9576b052819ce2aec33c50abb1fff7caec32f572bb2e216caec251d32bb174774aecb7e552bb1f1b64aec566d12bb0cdb78aec2bed62bb0bfb68aec266d22bb1f7170aec78fd42bb25d160aec32c41711815d8fffbf9761372be5d8fdcb79762b729e5d85bfbb9763d5eae5d8517b39762d7a788ec72ec7ffdecbbb39d5b2ec2dfdacbb16bd4b2ec55e5ccbb08f1532ec56b58cbb1763432ec7d8df4bb1fff5d2ec2465b4bbdc5d4d2ec5d3dd4bb0c11552eed9e594bb5abd452ec5c45e4bb0813592ec7825a4bb1553492ec57e5c4bb598f512ec5c6584bb08ed412ec2ea5f8bb0a5d5e2edacac145ddc5dfa2ea7176190aec5ddf4eab1762d36cc5d9070a317615629744fa2ee7e7568bb15db6a2ec776d28bb0bdb722ec5f6d48bb1fdb622ec7c6d08bb0c9b7c2ec5a6d70bb1e9b6c2ec566d30bb0cdb742ec2ded50bb1dc7642ec789d10bb095b782ec56ed60bb0a27682ec2a6d20bb1d47702ec32ed40bb0aa7602ed1b8d00bb1d637fced24f57f3b41636fced142c2d459f9d8fffbbe76145eaf9d8478b3e7619e28f9dedcebde768e06b79d8b88b5e763c12979d8bc4b9e761712a79d8f42b1e777d3a879d8b4dbee7641c2bb9d8f98a07a3b73b0cf14dced6315d73b745d55cec7d25973b169b45cec2e25e73b16db533c6ce763ffed39d8f51a4e76b052e39de0cea8e77033ac39d9710a0e762e7afd9d8b81af676128edd9d8aa3a76763a8eed9d8ba3ab6765bf2cd9d8f8da36761936f59d8b4dad6762b36d59d866da56761076e59d84ada96761676c59d8adda167617b6f99d845dae6761336d99d8fb8a66768dc6e99dd8ceaa6762a32c99d8517a26763ff2f19dd052878fb633b0c0168cec5565233b095970cec3215433b1da104f4706763ffe495ac0cec7ffdfd3b52630f1f6fa763ec6de9d845da7a763b76ee9d8fbdaba762f8ece9d8453a3a76e8baf69d8512ada768e06d69d8b02a5a762a22548af34efea754d3b0b37634ec23dd0d3b1f29500e7ea77353aba9d863bb6a763e52c41ccd4ec33c5d53bc29d554ec7f15953b1f29454ec74a5e53b1729594ec5e5da53b1677494ec2dddc53b0b89514ec26d4b219c29d8600a0a7619e2fc9d84daaf2778f9adc9d856ca72770e3aec9d84a0ab2763d12cc9df5aca32774e3af49df38ead276b052d49da3d6a5276135ae49d85a6a9277713ac49da364a12769ac6f89df80eb0473713b0ab36c4ec56cd313b16b3744ec76cd513b0b73644ec33cd113b1e0b784ec7e2d613b0ccb684ec57ad213b0c0b704ec2e2d413b081b604edbb6d013b09197f8ed07a57e3b17a16f8ec59853e3b4ae1778efcdb55e3b0cdb678ec5b6d1e3b1e577b8ec7c6d6e3b169b6b8ec251d2e3b2e213fee79c77105a09b6d38ec26e58e3b1fb953e661c777f9afb1d8b3baec7616eedb1df5aca6c77e63aeb1d84dcaac763f72cb1d8f7ba2c762d7a96d4f98ec23c5663b0cf1698efc475263b0ab3718ec56cd463b16b3618ec76cd063b0b737e8ec302d7a3b951d6e8eed9e53a3b1711768ec78255a3b590d668ed1eb51a3b17897a8ec7ab56a3b0b896a8ec20b42aed951d85dbb9476b21aa51da3d6b1476135a851d8f56be47619e2b91d8fb1b647782aa991d9710ba4763a8ea91d8b4db2476114e891dd22c855dbe23b46c9588ed358da23bf01d488ec2eddc23bfe1d508ed60a5823bb7ed408edc6ec1431fe1d8f7baf8762d7ac154ef0ec7ffd3c3b0a57770ec323d5c3b1db7670ee9ee57f998e1d8fffbd8761452b61d8b22b5876f08a961d8ff9b98761816a61d8b59b18763b66861d8b45be8762b66ba1d84b5b6877443a9a1df90eba87614aeaa1d8647b28763b6e8a1dd3dcbaf33e43b1fff590eef075a43b0b37490ec79fdc43ba01d047b688762ffec21d867ba0876493efc1da364ade53783b1fff6e0eeb075383b157f760ec26d58f99ac1d8fffb3077883a8c1dea0ebd076153eb41d856cb6073a83b0ad94a0ef6075c83b16d7520ee80742cedc41d8fffa10763eaef81d8677ae077e0aa0c76ec0ec7ffd303bc01d740ec78dd503b0cbf640ed1b25103b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdfd41fed77e5fbfb0a031a3f6f7f62b2addfd8aeda77f63bb6edfd8bedab7f63e36cdfd864da37f63d36f5fd8423ad7f6120ed5fd8b03a57f6115ae5fd84caa97f6b952c5fd8401854d30bfb17f57cfed031573fb08796cfee07f533fbcbad74fec2acd53fb15b364fec7ecd13fb16b378fec76cd63fb087368fec57ad23fb081b70fec55ad43fb783d60fed60a511f981fdda46bfbf6f07abefdc67eb7bf683d29efdfd7ebbbf6b052aefd8b35b3bf612d68efd8ab5bdbf62d66b6fd8ed9b5bf610e696fd84f9b9bf61816a6fd8fd9b1bf6100286fdc97e823c3f5fb08015d7ec23c5b5fbc2fd4d7ec5acdd5fb0ab3557ec7fcd95fb166b457ee23f5e5fb17eb597ec21cda5fb17f3497ec21c5c5fb0c71517ec5d45f219c2fd8bb1a0bf62e96fcfd8af5af3f750d2dcfdc47ea73f62cc6ecfd8408ab3f7ba1accfd8ac985fe319fb08017a7ec23c569fb1feb6a7ec206d29fb0c1b727ec5acd49fb1db3627ec21cd09fb09f37c7eea1a571fb15b36c7ec582d31fb0871747ec7f8551fb0811647eee124150188fda0f49381be1fb17ff587efbdf5a1fb0c97487ec7cddc1fb0cf7507ec7ca581fbd395407ec5ffdfefbb2a55fbef80b5befb08df4fbec7cd5b979ef7dc8d4abdf71efacf7dd3dcaf5f31efba37d7bbef21f56efb1f356bbec22d52efb47cf73bef1df54efb09e77e0671df7bafa877d8f94bedf6550ebb7df5beb6df619ce9b7d8fabaff33d6fbf37d55beeff3596fb09d745bed1eb4462df37d8600acdf619e2d37d8af0a4df63bc2e37d85f08bc1b46fb099761bec5add06fb82bd7ebec22d5b979bd7d84b3a35f3bafb17974ebec2ddddafb0c7756bec319d9afb466d0f3b635f614aef57ddfe6876db6afb17ff6abec7ffd2afb167f72bec79fd4afb097f62bec55fd0afb1d7f7cbec245d72fb15176cbec58dd32fb1e3774bec223d52fb0c8f64bec23bd12fb0cef78bec327d62fb0a9f68bec22fd22fb0cbf70beff1f542fb1fff60bec5e8502fb987d7f3ec2ec57cfb46c96f3ec2acd3cfb15b3773ec7ecd5cfb815d673ec5acd1cfb1db37b3ec21cd6cfb15eb6b3ec206d2cfb156b733ef19f54cfb08b5743e719f63ffe867d85afbe9f78d1aba7dcd46b69f685629a7db962ba9f6b516aa7df93eb29f63ffe8a7dd5e6b19b3e4fb1fff593ec5af5a4fb2e21493ec2dfdc4fb0947513ed07a584fb1f1b413ed6fad5779fc7d8ad6af1f6e31edc7d8422a71f62c8aec7dbc22ab1f7603acc7d8ff9a31f61816f47d8608ad1f746f2d47d8b59a51f63b66e47d8b45a91f63f16c47d84b5a11f6a2d2f87dacc7ae1f6b052d87d93ad823b330fb09610bbb7a1f63ffea87db547b72f390fb17ff443ec7ffde0fbb3ed583ef72f5a0fbddbd483ec79fdc0fb097f503ec75fd80fb1e37403ec323dff7b0cef5fdec2a7dbf7b0cbf4fdec5ddddf7b0b5f57dee8ef59f7b1fff47def1a35ef7b0ad95bdee6a35af7bf8e94bded0ac5cf7b72c553ded6a2d8f7b2d9743deccd05f77b169b5ddec229db77b7f914ddec251dd77b1f1b55dec336d977b495b45dec3005e77bc55d59dec7dc5a77b0a9549dec5a55c77b0ce5186b68ef62f8ac3bd8612a0ef6951efdbd8453af6f78d1a38faeedec5ffd3b7b159576def9af55b7b09ff66dec7cdd1b7b158f7adec77bd6b7b0b9f6adec76fd2b7b1f7f72dec33dd4b7b08df62dec7ca50b7bb2a57cdec5f15737b70936cdeebde5337b173374dec7ee5537b172764dec7c9d137b08a778dec329d637b0aa768deede55237bc68d70dec7c6d437b0c9b60dec5a6d037b1e9b7f5ec566d7d7b17a16f5ede3853d7b0cdb775ec2fed5d7b0987675ec211d1d7b09077b5ec2a6d6d7b16076b5ec7f6d2d7b0995779279af619e2a6bd8659b1af7157a86bd8b44beaf63d12babd859bb6af62d6e9abd84ebbaaf756d2aabdaca9b2af615b2e7ccc55ee0af5e57bc2bd595ec23dda57b0c77495ec79ddc57b1eb5515ec2b653f99c2bde346aff33057b16f77e5ec2b7d797b1eb55fe6772f62ffe9cbd8fffbb2f619aaacbdca5eb32f62d6e8cbd84ffbd2f63afeb4bd8b7bb52f61966869cca5ec7d8dc97b1fff525ee04f5897b0ac5425ec5715f17b17c55c5ec2095b17b0c254c5edc24dd17bd93d545ec32cd917b1533445ec2ccde17b1e7f585ec55fda17b1e37485ec323dc17b0cef505ec2a7d817b0cbf405ec5dddfe7b0a935f9efad65be7b1fb94f9ed60a5de7b1727579ec7c9d9e7b08a7479ec329dee7b1f1b5b9ec326dae7b169b4b9ec7a6dce7b20e1539ec974d8e7b0cdb439ec2aedf67b095b5d9ec56edb67b0a9b4d9ec32edd67b0a83559ec7c0d967b46e3459eccd05e67b1f71599ee74f5a67b7845499ec7fcdc67b0c0b519ec5acd867b1db3419ec5a2dfa7b15b35e9ed1b25ba7b5d75050c674f61802ed3df36aab4f68d92cd3d8559a34f62d66f53d8b45ad4f63ab2d53d8aaca54f616d2e53d8ed0a94f62a32c53d840ca14f63a82f93d85d4ae4f62b821798ec9ec5ffd327b1fff749ec7bfd527b1f37649ec563d127b1def789ec2e7d627b1dbf689ec7dfd227b097f709ec7ee5427bb795609ec7585cd09813d8bffbf8f63ffebe3dc70eb78f7bc3a9e3ddd1ebb8f63dfeae3d8f9bb38f63bde8e3d85cfbd8f63b7eb63d8fbfb58f612fe963d867bb98f6493ea63dfbbcb18f7cd0a863de36abe8f63f72b794dd1ec76b5b47b1fff4d1ef9a75d47b1e7f551ec55fd947b1e37451ec33bde47b0a9f591ec32fda47b1777491ef9b55c47beb59511ec5e85847b0861411ec5985f87b46c95e1ec2acdb87b1eb34e1ec56cdd87b0bb3561ec5acd987b09b3461ec76cde87b17b35a1ec2dcda87b0cf34a1ec782dc87b1f8b521ec5d2d887b0ccb421ec57adf07b1ef35c1ec2d2db07b0c0b4c1ec2e2dd07b081b541ec552d907b815d441ef0675e07b0ad9581eeb575a07b0cc5481ec2715c07b5a8b501ec2ca5807b1529401ec576dffbb1ddb5feec2f6dbfbb17db4feec7f6ddfbb1f1b57eec326d9fbb169b47eec7a6defbb159b5beec316dafbb0cdb4beec2aedcfbb) (ReplayFast.packedGroup 6 0xccc34ce1c558410cde9c38eb0aa70e94c6c9c38bb9a270e1366f1c38595ac70f0386d1c38af3a470f9186e1c38433a870e3e52c1c38abcbdd63038756097f61d08257d87bbd1380c77b0f9d869ec38bfabbb0e141aaec3c961bcda39d871d614761d298ded870b735b61c5acdad87166b4b61ddfa5cd871fb95361c56b58d874a634361c2dcdf5871f735d61d7535b58716b34d61c76cdd5871dcb5561c7fad95870c2b4561c77ade58741e95961c3055a5877c6d053164b0e3ffee2c38ffaa8b0fb986c2c3a531a0b0e3bcafcc38bf2af30ffe6a4862ee61c2dcd398717737661c5acd598709b322317330e94c68cc3d1bcbd30e16e6b4c38bb9b530e3ee694c38b59b930e1366a4c38ed9b130e2cd684c38f85be30e1316b8c38615b630ed73298c3850aba30e182aa8c385529e7e3918709294461c55848e15f0c38400ac30e11e2d0c38bffa430fd286e0c38428a830e18a2c0c38528a030e3f4eff43842bafd0e16aedf43866ba7d0e106eef438a9babd0e2e6ecf43865ba3d0f8352f74384daadd0f7686d743eda1a5d0e3d6ee7438b5ea9d0faa82c74384b0a1d0fc8b2fb43ed3a82f5b7687bfcd05cb76d0fcd1a9b438494bad0e10f2ab43d2a1b2d0e3fba8b43865ebcd0e2e7ab3439710b4d0e741293438ea3b8d0eef92a3438b4db0d0e13e683438bf9bf50e17b6bd438453b750e2d669d438439bb50ebbf2ad438b35b350e3fd68d438bf5bd50e3d5ab54384d6b550e83d29543a703b950fa3aa15d6d2a1ee50d8a870c0d42a1c2f5df2879ffd0aeb6e50f3286d943e40182f5b328717a149c67a50e3b5aa9438fb1b250e2ffe8943f87ebc50e1762b1438494b450fcc8691438521b850e2c86a1438589b050e2e26814384cbbf90e2d6ebe4384ffb790e136a9e43e7e6bb90f02daae43845ab390e15be8e43fcf4bd90ebbf2b6438eedb590e193696438b4394143cc8717ff5321e17f58c87816d4321c7cd5f48708b55d21f8a35b4878c834d21e910dd48708df5521c779d94871e0f4521c787de48709d75921c5b7da4871e6f4921c757dc48716bd5121f5505848709614121e8de5f887094f5e21f910db8871f1b4e21c251dd88717275621d509598871fc74621c7a6de88716475a21c7ab5a88709ad4a21f595412bde4438ee398a2b48870c016221c33c508871dad7c21c7d8d708717ff6c21f9e0d308715417421c259d50870a576421c203d10871f0f7821c563d608715816821c27b520871f8f7021d5825408742096021c5af500871d837fc1c2e0d7f0756696fc1f55053f07080377c1c294d5f075ca967c1c2a4d1f073bd77bc1c5c9d6f0709096bc1c28b52f071f1b34d279e0e19e2a7838fb1b1e0f99068783bd3fbee0ffb06bb8384a6b6e0e14fe9b83bd2ebae0ec332ab838b5eb2e0e178a8b838b23bce0e7402b3838f4db4e0e12c293838bfeb8e0e3f8ea383d1bcb0e0e74128383b8cc82d3bfb070c015ec1c33c5bb07419f4ec1c5af5db07d58356c1c26259b071e8146c1c2e05eb0742b15ac1df4c543e9d5838678a560e3ec6e583fe41a960e19f2c583857ca160e3df2f9838fabae60e2e12d9838f09a660e12c2e983d1bcaa60eeeeac9838527a260e90fef18384bcac60fdd06d183a59aa460f4306e183e3419229343071dad60c1c2fed030717fb7f41c7c6d7d07169b6f41c251d3d0717c726f97ba0e1802ae838ed6b3a0e11ca8e838672bda0e457eb6838f8db5a0e2e36968384a3b9a0e3a82a683bc9a878738d070c014341c5655f5070a955d41c5c55b50717a54d41c2e95d507a2835541c7c6d9507171b4541c201de5071e075941c251da5071d414941c2655c50708a11c1b68a0e18b6c283849da0a0e15762b96fe41c300579070cf16e41d19b53907ae037641c2545590715516f017320e12c2c6d4c641c3005e9071dad5a41c5ffda90716914a41c7a8dc90708795241e4c0d89070c974241c7cddf107158f5c41c77bdb1070b9f4c41c76fdd10708df5441d582591076e094441c2585e107b7955841c2f15a10716c54841cb505c1071d3f5041c5f3581071f654041eb595fe071ead5f81cd1fdbe0716354f81c211dde070c475781c291d9e071f1b4781c326dee07169b5b81c781dae0716bb4b81c7e6dce0716c75381f4c0d8e071fdd4381f1ba5f6070add5d81c2285b6071f614d81c7af5d6070b415581cdb3d96070ac14581c7a75e6072acf5981c5e6536c9d303ed0a8a27b26070c017181c33c54607affd6181f540d060716417e81c57857a070be16e81c26253a0715897681c7a055a070b816681c779d1a077d317a81d0ac56a07b00d50fa7540f620695038b6bb940e14dea503844fb140e3c3e8503b704be40ed3a2b9038bcdb640e3f3699038e8fba40e3e36a9038b4db240e2f9a89038aedbc40e148ef134d881c3005a2070cf14881f980dc20709515081c5545820716894081c7a25fc0709d75f01eb80dbc0717d74f01c5f35dc071f650afa6b80e150ece038b43a380e3e36f603864dad80e3b8ed6038aa3a580e3e4e7f90f301c33c54c071f636301e880d0c071d4d7d01c757d740761996d01c211d34070a477501c7c6d5407169b6501c5c6d14071e077901c251d640717fb6901cb8852407289f7101f68542c7da203e201b080e3cde820385b7bf00e3ecabc038be6b700f58069c03a0eebb00e140624bed601c565598072e214601c551de8071d475a01c326da807169b4a01c241dc8070a075201c2654f339c403a336a100fbffaf8038f2fae00e181ad803efbaa600e12bee80384b0aa00fe79ac803fb9aa200eb21af003a3d6ac00ebbf2d0038f56a400eca5ae003eb2aa800e2d36c0038f8da000e2ff6fffd8ea3afff63b8e7fe2effec257d3ffb590d77fed1eb540e9affd8600b3ff63b5a8ffd8aa0bdff612ceb7fd852bb5ff6101e97fd8f87b9ff62b02a7fd8fc0b1ff613da87fd8f07beff6dc12bbfd8a87b6ff63eca9bfd8be6baff787faabfd8acab2ff62d228bfdfefebcff6bbf2b3fd8aedb4ff63e3693fd8bcdb8ff615f6a3fd843297b4387fb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6e38fb1a9b8e3ffec6e385d8a1b8e11b2fae3e271aeb8e2f8adae38612a6b8e1966eae38a99aab8e1666cae38b3fa2b8e3cfef2e38ebfacb8e122ed2e38a8ba4b8e2c6ee2e38f1ba8b8e111ec2e38647a0b8e11defce38677af38e193edce3854fa738e117eece3865fab38e1526cce38453a338e2d36f4e38fffad38fc9c6d4e38f9aa538ed51e25d2f271c7ffd49c76a8f643e7138f6afa84e3856cbe38f91c6b8e3860bb638e2c2e98e3861bba38e3aeea8e3e1d4a1a7391c78ba34471c5d9de1c708e75871c5d5da1c708774871dd3b50d39e0e385d8a838e1252c0e384b0a038e2ffeff638fffafd8fb6c6df63844ba7d8e2e6eef6384c7abd8e2bdecf638ecfa3d8e2b7ef76384bfadd8f4ec6d7638be2a5d8ee126e763843cade534ec78ba363b1c77150ec7b7957db1c21e576c747c5636a76d8e10029b638478bad8e3ffeab63e1b1b2d8e3e028b638604bcd8e1412b363848bb4d8e3a2e9363854bb8d8e1966a363856cbf08b86c7176341b1c7ffdfac7ad635eb1c5f8dbac71fe34eb1c59fddac70cb36cb16b58e3ffecd63f2b1a358e2afef5638b1bad58e111ed5638477a558e193ed408f2b1c32cd4ac7996362b1c23c50ac7b9637cb1c7fc5b2c5b963ac09b658e15b28ba2ccb1c23c5d2c7176354b1c313592c70a4d44b1c7935e2c7161758b1c7f5da2c70c3748b1c743dc2c7170f50b1c7dbd82c70b1f40b1c7c7dfcc716bf5f31c2efdbcc717bf4f31c27c5dcc70bf15731c5b8d9cc71de34731c2b65ecc717b95b31f2ea5acc708014b31ebe8dccc709b55331d19b58cc7155f4331c22d5f4c79fa35d31c21c5b4c7ffa34d31f318dd4c71f915531c5e4594c77a0d4531c7f85e4c70c115931c2c45a4c716b34931c753dc4c70a815131d643584c71eb34131d77e5f8c709b35e31c7bcdb8c70a3f4e31c5cc5d8c7da755631c7f74cbc5cc638ad6a318e2ffef46385b9ad18e2ee6d4638fb9a518e2d66e46384d9a918e3b66c4638559a118e3e56f86384f5ae18e1656d8638675a618e3bd6e863cef8aa18e3aaac8638aaaa218e3fc2f0638608ac18e3afad0638f8ea418e5802e06385d6a818e2a3ac0638631a018e12621622ffd1c31fd7f4716bd6fd1dc57d2da99fa384f9bbe8eac1a1df2d7d1c26d59f47d7a347d1c3035ef470a3f5bd1e7ff413bdd7a3863fa5e8f36d2e7a3bbbaa9e8e2d7ac7a3f221a1e8e3e36fba384a3aee8e2e4edba3851fa6e8ea84aeba38fe3aae8e3d36cba38b23a00b3174715ad79d1c5d8d674717ff69d1fbc8d2747096d71d1c55b547471d6d61d1c26f5074715bd7ed1c76f57b470bbd6ed1c745d3b47171776d1c24dd5b471d3766d1c5a3d1b471eef7ad1c267d6b471ebf6ad1c5dfd2b4708ff72d1c5eb54b470c6d62d1c2b8d0b4715e37cd1f7c8d734709296cd1e8a8d334717f574d1c2585534717b964d1fc68d134709b540d17c68e196ab1a38506b468f86f291a38406b868e15fea1a38bafb068fdbaa1ddec0d1c2005fd4717ff5f51d19b5bd47175f4f51c22d5dd474d635751dbb6d9d477d7d4751c2dcded4717735b51c7dcdad4716b34b51c26cdcd471db35351c2acd8d470b2b4351c7dadf547d2a35d51c2bfdb5471d3d4d51c5af5d54796d55551c59e595470a194551c5865e54709af5951c5da4cab5d2a3df91a4a8e3bbee2a3fc51824fb4547eca36151c2bfd054709b57e51d0315794716bd6e51e5b55394709790b177b28e10f2aca3ca51b328e3e6a8ca3845abd28e2ebeb4a3a336b528e2e1a093eca51c24fdc94709615251ee28d89471ddf4251c2c35f14709b54ffe6e28e1002d8a38478a628f7e46e8a38fc8aa28e2f22c8a38ff0a228e1022f0a38608ac28ebe8ad0a38b59a428e13e6e0a38ba5a828e10e2c0a38bfca028e2c42ff2384649e7137e4796f50fb977c8e3eee9f23c646a1a73de4715ad5791c5ffd9e47a3234791c2db5ee47176d5b91c5e0dae470a974b91c7a5dce4708b75391c2add8e470b8f4391c7fbdf647085f5d91c7efdb6470cff4d91c7bfdd6478b235591c2bdd9647dfcd434e62c8f6646f3238b8682cfb6647816d6991c7cd5264708b57191d19b419bda3238400b0c8e2b5a83238bffbf48ff846bd238b12b748e3c4a9d238492bb48e2a4aad238fb6b348e15ce8d238f73bd48e11aeb523856bb548e141e95238637b948e2e3ea5238f4fb148e3b3e85238fcfbe48e1202b9238b80b648e10da99238b36ba48f7446a923db11b248fec46892385d8bc48e1252b123843cb448f024691238f9ab848e116aa1238b0fb048f5f9a466cc091e388dfc4709b55f11d6435bc475df94f11f388ddc47161f5711ebf3487c1ce23b3f1b24d31c4715616aea7d88f791a8222db11c297dac47a6234b11c29ddcc471f8d41116988e1762c6238494a188ecfc6fa23a062aa88b744717f56d11e088d34470bb17511c24a5a445aa23d19ab288eeeea8a238f9abc88e116ab223b1798587ba44767e34911e8cd5c44709b55111c22d58447466d0b0f6088f0d3a0a76fe11c2005784715ad6e11c5ffd3847a0237611c22a558470aa96611c5aa518470a677a11c799d68471f976a11c315d284717f77211c303d48470b0f6211c2a3d0847098f7c11c763d704709b56c11ea08d304715b77411e72357f99a823e811b208e2c1e8823845abc08e12c2b023a6b1b808ba047466d4811c5c34121de02384b08e1db404708016011c23c5004717ff7fe1fc30d7f8708e16fe1c33853f870ae177e1c7b855f8717a767e1c599d1f871f677be1c5b9d6f870a176be1c2c5d2f87089773e1c5a5d4f87160163e1c34050f8716f17de1c57c5778709b56de1f970d3787abc375e1c22d53399abc3d8d4b2f0fc1e28bc3a336bcf0feb86b3c3a531b4f0e16e693c38fb9b8f0e2d66a3c38ed9b0f0e3b9683c38f95bf70e18d6bdc384c5b770f5b869dc38433bb70e2f72cdc2d6e1c7ca50bb1cdc3a45ea370eb1960b64fae1c5e856b8795c36ae1c258410cd95c38f94bece3cb870cb552e1f7b0d8b87159742e1fa70df38717f55ce1c7e35b387) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87e38bbfbef8e3efebbe384bfb6f8e19ee9be38f94baf8e2ffeabe38acab2f8f13c68be3846cbcf8e2f8ab3e38b99b4f8f5ef293e38b93b8f8e3e4ea3e38453b0f8e194e83e38553bf78e2f1abde38f8db778e19369de38b4dbb78e3d36ade38acdb378f90fa8de3866dbd78e17f6b5e384c3b578e108e95e38483b978e1536a5e38ea3b178e2c0e85e38fedbe78e116ab9e384cab678fde4a08deccf1c2b6583c5e9e3e0f1aa78e1966c9e38baca138b13c717ff78f1c5dfd63c70cf768f1c236523c7178d70f1f2f3543c71f35643e7078fcdc681e3df71bfb8e11b2e0e2df71c7ffdbdc71f774f71c75ddddc715b75771c21dd9dc70b974771c219dedc717775b71c29ddadc70cb34b71c2365e1f9) (ReplayFast.packedGroup 2 0x2a04f33c6c8138bffa204f0026f013ff71ac04e112ed013864ba404e2e6ee01384c7a804e3b3ec0138adfb3f8b002717ff7ff1c7ffd7fc708ef6ff1c57bd3fc7c1e377f1fa78d5fc71759707173f8e2ffe8fe38fffbdf8f33c6b7e384ffb5f8e3e6e97e38ac7b9f8e3bdea7e385cfb1f8e3b7e)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| neg 100 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| neg 100) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 4 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| neg 100)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b87 : f 87 = true) (b96 : f 96 = true) (b100 : f 100 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 46, 52, 65, 77, 86, 168, 175, 193, 201] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| neg 100).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 46 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 168 ||| 2 ^ 175 ||| 2 ^ 193 ||| 2 ^ 201).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h46, h52, h65, h77, h86, h168, h175, h193, h201]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b26 b32 b38 b43 b84 b87 b96 b100
