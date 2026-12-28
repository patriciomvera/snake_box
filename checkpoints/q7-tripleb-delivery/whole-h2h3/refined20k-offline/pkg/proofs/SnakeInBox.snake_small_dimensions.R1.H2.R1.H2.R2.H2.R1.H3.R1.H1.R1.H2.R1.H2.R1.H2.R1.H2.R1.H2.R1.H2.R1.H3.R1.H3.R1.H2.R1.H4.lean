import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold near at edge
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb0d5a2b2)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11b62f26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x129822)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1468dc)) (leaf 0x1ea3cc5a875)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd0d9a244)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x137e6827e)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x103e00260)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1508f0)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x11e80c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13c848)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf85e925a)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14b8e6)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12681c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14267d4f8)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1348b8)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1578fe)) (leaf 0xf61cc2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12363f272)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12b8a6)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x157ea8290)) (leaf 0x1fa3ec798eb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xd7da8248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1418d2)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x109e0c416)) (leaf 0x1da374668c5)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x17def42a6)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x120810)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x132e5e27c)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xfedf625e)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x14d86a)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xe35bf37c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x148689510)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x114e2226a)) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2b44680d) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 43 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xb4d62234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11f637270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12a8a4)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd45a1246)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13a66d4d8)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x106e06262)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1776e72a2)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x11f80e)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13d8ca)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xfbdf025c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14c868)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe05b9370)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x145683504)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x111e1c268)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x2bb)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(start h 5 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xbdd742e6)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x126e46274)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15d6b3294)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xdbdb024a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x142854)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x184f022aa)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x121892)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x134e624c2)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1308b0)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x16c6d129c)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xe65c5250)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x11762744c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1ba354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb2d5e2ba)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xde14427847) (leaf 0x1388c0)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea5cd252)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x150e9a28c)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd259d338)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x140850)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x105603262)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x151872)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xc357f2fc)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12ce52278)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x12e8ac)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x161ebc296)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xdf5b736c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x144681286)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x110e1a268)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x2b3)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xbbd702de)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x125643274)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf1ddc256)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x15a6ad292)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xd9dac248)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13e675282)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x133836)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1816fb2a8)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xcad8e240)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x133e604be)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xffdf825e)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1696cb594)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xe45c1380)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14968b514)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13683c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13e2444788b) (leaf 0x1f63ac5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 7 5 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb6d66234)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12163b272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xee5d5254)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1488e0)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd5da4346)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x108e0a264)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x17a6ed2a4)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xc758723e)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x130e5a27a)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfcdf23e2)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1656c3298)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe25bd24e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x146685508)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x113e2026a)) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 1 7 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 6 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xbfd782ee)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x128e4a276)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf5de4258)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x15e6b5568)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdcdb224a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x14167b4f4)) (leaf 0x1da3ac658ab))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x10de14426)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1568fc)) (leaf 0xa213c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xced96242)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x136e6627e)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x102dfe260)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x16f6d729e)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xe75c7250)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x14ce92522)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13783e)) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x12223c46889) (leaf 0x1ee3cc6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 49 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xb1d5c2b6)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xa213c25847) (leaf 0x11c63126e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe95cb252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14fe9828c)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xd1d9c244)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13866927e)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x131832)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1736df2a0)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xc2d7e23c)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12be50278)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xf95eb25a)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1616bb296)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xdedb624c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x142e7e4fa)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x110619268)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x15224444809) (leaf 0x18c7112ae)) (leaf 0xd219c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 0 4 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a8c4)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf0dda256)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1498e2)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd8daa248)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13de74282)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x10a60d418)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x154878)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13365f4bc)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xff5f725e)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x168eca29a)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe3dc037e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x148e8a512)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11562326a)) (leaf 0x1ea35462855)) (.fork (leaf 0x10e18d) (leaf 0x17e2ec578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 52 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xb5d64234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x139842)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xed5d3254)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1546a128e)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd55a3246)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x132834)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x152874)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xc658523e)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12fe5827a)) (leaf 0x3bc3f8700df1b43384f05e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x164ec2298)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe0dba372)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x145e84506)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x13583a)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x2bf)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 36 4 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(start h 7 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11d88a)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xb615429843) (leaf 0x13b8c6)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf4de2258)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x15deb4566)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xdc5b124a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x140e7a284)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x10d613424)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x185703604)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xcdd94242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13f8ce)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1025fd260)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14f86e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xe6dc6250)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14c691520)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x11018f) (leaf 0x1f63ac6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 49 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11a804)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e635270)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xeb5cf252)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1478de)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x123816)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x105e04406)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x176ee62a2)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xc4581300)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12de54278)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1626bd296)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xdfdb836e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x144e82502)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x11161b268)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x2b7)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(start h 3 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xbcd722e2)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12c828)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15b6af292)) (leaf 0x1f63cc758bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x12589a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13f677282)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10c611266)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x15587a)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xcbd9031e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1346614c0)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1005f93f0)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x14e8ec)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1288a0)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x116e2626c)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1ea3cc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12263d272)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xeedd63aa)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x156ea6290)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x124818)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13be704de)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10960b414)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x153876)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xc7d8830e)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13e84c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12f8ae)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x165ec4298)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1448d8)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x11462126a)) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744680d) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 6 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xc0d7a2f2)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x129e4c276)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf75e725a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x15eeb656a)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdd5b324a)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x141e7c4f6)) (leaf 0x1de3ac658ab))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10e615428)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x188f0a2ac)) (leaf 0xbe16c2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x122814)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13766727e)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1035ff260)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1706d929e)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xe7dc8250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x14d693524)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11a62d26e)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0x1ee3cc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 49 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb155b2b4)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11be3026e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14f69728c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd159b244)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x137e684ce)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x103e003fe)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x172ede2a0)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x11e88c)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13c8c8)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf8dea25a)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x160eba296)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12689c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x142e7e284)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x13224444809) (leaf 0x18bf102ae)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a844)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf05d9256)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x149862)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd85a9248)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d673282)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x10a60d264)) (leaf 0x1da3346288d)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x17e6f52a6)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x120890)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13365f27c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xfedf63ea)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1686c929a)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xe3dc024e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x148e8a288)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x114e22442)) (leaf 0x1b235462895)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 52 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xb5563234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11fe38270)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xecdd2254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xd4da2246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x107607262)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1776e75cc)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x11f88e)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12f65727a)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xfbdf03de)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x14c8e8)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xe0dba24c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x145e84286)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x2bd)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(start h 6 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11d80a)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13b846)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xf45e1258)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x15deb4294)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xdbdb035e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1428d4)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10d613266)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x1857032aa)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xcd593242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13f84e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x101dfc260)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x16ced229c)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xe65c5388)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10d18f) (leaf 0x1da3ac668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb355f2bc)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11de34270)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xeadce252)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14785e)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd2d9e33a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1408d0)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x105e04262)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1518f2)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xc3d802fe)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12d653278)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xfadee25c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x161ebc576)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xdfdb824c)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x144e82286)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x110e1a432)) (leaf 0x1e636c6a8d3)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x2b5)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(start h 2 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xbc5712e0)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x125643484)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf25dd256)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x15aeae292)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x12581a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13ee76282)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1338b6)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x181efc2a8)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xcb58f240)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13466127c)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xffdf83ee)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x14e86c)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x128820)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x149e8c288)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1368bc)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11b806)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121e3c272)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xee5d53a8)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1566a5290)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd65a5348)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13be70280)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x10960b264)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x17aeee2a4)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xc758730c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13165b27a)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12f82e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x1656c3584)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe2dbe24e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x144858)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x113e2043e)) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 6 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xc05792f0)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12964b276)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12d82a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x15eeb6294)) (leaf 0x2023fc7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdcdb2362)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x10218428821) (leaf 0x141e7c284)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x10e615266)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1887092ac)) (leaf 0xba16c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xcf597242)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x136e664ca)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x102dfe3fa)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16fed829e)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xe75c738c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1378be)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a224447889) (leaf 0x1de3ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [37, 38, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb255d2b8)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x138840)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe9dcc252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15069928c)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd1d9c336)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1386694d0)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1318b2)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x173ee02a0)) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xc357f23c)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c651278)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x12e82c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1616bb574)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xdf5b724c)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x143856)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x110619430)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x15226444809) (leaf 0x18ff1862e)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 50 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xba56d236)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xe214427849) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf15db256)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x159eac292)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xd95ab248)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13de744e6)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1548f8)) (leaf 0x620bc1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xca58d240)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x133e6027c)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xff5f73ec)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x1696cb29a)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe45c124e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x14968b288)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x115623444)) (leaf 0x1aa3144a855)) (.fork (leaf 0x10f18d) (leaf 0x1de3ac578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xb6565234)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x148860)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd5da4246)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13b66f280)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1328b4)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1528f4)) (leaf 0xbe16c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xc6d8623e)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13065927a)) (leaf 0x1141df))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xfcdf225c)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x164ec2582)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12789e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda19431845) (leaf 0x146685286)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11361f26a)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x63e)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 1 6 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 36 5 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(finish h)⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xbf57723a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x128649276)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xf55e3258)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15e6b5294)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xdc5b1360)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x14167b284)) (leaf 0x1de3b4758ab))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10de14266)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x15687c)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xce595242)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13666527e)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1025fd3f8)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14f8ee)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe6dc638a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x118e2a26c)) (leaf 0x1ee3646b897)) (.fork (leaf 0x11318f) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 49 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xb4561234)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11ee36270)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12a824)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x123896)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13a66d280)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x106605262)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x176ee65ca)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xc4d82302)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13d84a)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1626bd578)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe05b924c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x145683286)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11161b434)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x2b9)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(start h 4 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xbd5732e4)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe214427811) (leaf 0x126645274)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x12c8a8)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14a8e4)) (leaf 0x1f63cc7587b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xdb5af24a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13f6774ec)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10ce12266)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x1558fa)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x121812)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x134e6227c)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x130830)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x16bed029c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb8569236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122e3e272)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12b826)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1576a7290)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x124898)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x141852)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x109e0c264)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1538f6)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xc8589310)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e8cc)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xfe5f525e)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x165ec4586)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe35bf24e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x148689288)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x114621440)) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2744680d) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 47 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 6 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 51 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xc157b2f4)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x12a64d276)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf7de825a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14b866)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdd5b3364)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14267d284)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x134838)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x15787e)) (leaf 0xba16c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x122894)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1376674cc)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1035ff3fc)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x150870)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe7dc838e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14685c)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a224446889) (leaf 0x1f63cc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5a6bcc2af0ead35de03f84270ea135d62748d669ae70ddc3ae4d718ac616a26b7c1db03aa32926b6c07508321d626b5c2eb05e6309c1878ca89ad31d34086834319e5359e3a887130a1d359608682fe9ac71d742708d618dfa1ba26afc5790bf535760a7874c9ab71bf4380824e9ab319d433b8ca69aaf117c3a44d5587320dca6a9c64b0c9e1da26a6c6071a99354612082431949353e64b85ef1a9b182c6554d4b88c61d226a4c751073201f40c14d4787320e6c28a4d45883210543a480bf1a87035406b8ca89a8317042e28ca6992f1d642f58c970bdd34fe11c8235194934f63a482a300ea02da69dc23f047a329269cc21b044232a269bcbc717ad33e667c8a209a6b33e450f4d3399f22872698ccf9143534be67c8a18999b333449c4d2d999a24da695cccd126934a666689329a4f33344984cd999b224aa692ccd91251348e66c89269a4333644924d1f99b2248a665cccb12193476665890a9a37332c4844d199996241a68bcccb1209345667688fc9a27335c4534d1199ae2292687ccd71145343666b88a09a17338c4424cdd99ba21d2684ccdd10e5337e66f886699a7337c4324ce790ae339c66988489a0f339c4224d058e8e0fc2681c74707dd34063a383ec99ff1d0c1f14cfd995e102c2e6840499f728cc2be8a3499f328546598a1699ef243c247891099eb146c28e851f0a4232ac2dc85bb0ed133ce0a5874c99e31b743a6804d0ead31ae33c867b194d2fe63aa81f917f20802667c87d10fe332620b874e99972404658890299b3247c4908cd599aa126424d875102261d6a66ac74d021e04443a8849d0eb5334648787a1122133364968cb9125d336e21f875299d723b447588c10f36230a677c0c311ad33b667688e711ae33846768ce519ae239c6778897114e22e46768cd719c6239c67788e9119e234446088c3116a2294675889499c322ac3cc88ac99df235c446878f111d33b66768cef19ae22a4672889b19c2222c66e887b19b633346688cd519b2332c6648bd517a6202a664ccc91031332e665882699b333644184cd599aa20fa668ccd1109d3336666885e99b7336c4364cef99ae33946718cdd19be22f445f88ab115a229c44b8899111a221c43a886719de334c66788471092210c41b8c6b106933be42b80c510a133b666b8ce519c6234c46a88c1118633a445c88a7113233ae442887d0f1621fa674c8c3118222ac3ca88ac99cf339c4198cad1069339e667883699af227465b889e99cb338c670888899c7338c6728cd719a6333c42c885b10a6211c4248843106e31a441a4ce599be21a2671ccdd10ed33866708cdf19b621aa670ccdd10f1337e4308cb510c533764378caf10e1336e6668cd710b933366688ccd1099334666a8cd11079335666c8cd5105d336666c8cdb17a62f444044cdb9992205a66ccccb1049335e6668cd3109533366688ccd1075334666a8cd11059335666a8cd717a22f3c4034cd79992205266acccb1045334e6668ccf107133366688ccd105533466688cd3179e2f344024cd39992204a668cccb1041333e6668829199e33445e58bc910013346664880e999f332c40e4ccd999a333c5e68bcb1005333e6648810999b207c665c745103533263a0880c998f00243e8800a998b00243e7800a998700243e6800a998300243e5800a997f00243e1800a997b00243d8800a997700143bc8006997300143bb8006996f00143ba8006996b00143b98006996700043b88002996300043b78002995f00043b68002995b00043b5800299571d1c3a1876499531d143a08762994f1d0c3a38760994b1d043a2875e99471cf40054ca18e76002a64fc71d0015327632d800a993719640054c998b0e001a64bc585000d32562c18006992716040034c918afe001a647c5590005323625280069917128c0034c898942001a643c49f000d32162178006990710b40034c818856001a63fc429000d31f6201800298f710040034c7987fe001a63bc3fd000d31d61fd800698e70fe40034c7187aa000a637c3d3000531b61e8800298d70f3c0014c69879a000a633c00707960012632c00707920012631c007078e0012630c007078a001262fc0070786001262ec0030782000262dc003077e000262cc003077a000262bc0030776000262ac00307720002629c003076e0002628c3b30011313e1d78008989b0e940044c4b87460022624c3a10011311e1cf8008988b0aec0044c4385720022620c1d3000930fe0e88004987b073c0024c3b839a001261cc1cb000930de0e48004986b071c0024c33838a0012618c1c3000930be0e08004985b048c0024c2b82420012614c11f0009309e08e8004984b046c0024c2382320012610c1170009307e08a8004983b03d40004c1b81e6000260cc0f10001305e0478004982b02340024c1381160012608c0890009303e0438004981b02140024c0b81060012604c0810009301e0348000980b019c0004c0380ca0002600c06300012ffe02f800497fb01740024bfb80b600125fcc05900092fde02b800497eb01540024bf380a600125f8c05100092fbe0028023000d2fb60028021000d2fae002801f000d2fa6002801d000d2f9e002801b000d2f960028019000d2f8e000801700052f86000801500052f7e000801300052f76000801100052f6e000800f00052f66000800d0005) (q (ReplayFast.packedGroup 6 0x3b6612987589daf095c3ac4ed5997e0af2769c2550eb13b46657806a9d9f02fc3a44ecd816e1d22765c0b90e913b2605e87489d8f07e43aa4ec5995a0092761c1510e993b060fb87549d7f0c043ad4ebd86121d6a75dc3070eb53ae6182875a9d6f32e40924eb599820d42759c14d0e993ac60a1874a9d5f04f43a54ead996a0182755c1390e953aa609f874a9d4f05043a54ea5830a1d42751c1870ea13a8610787569d3f08043aa4e9d83fe1d5274dc1fb0ea93a662d387549d2f16a43aa4e95998a1ce2749c5ad0ea93a4610b87569d1f08343ab4e8d8dd61d72745c6ef0eb9331e663873e9d131b9c3ae4e8789fa1d3a742c6f10eb93a0e376875c9cff1ba43ae4e8186ea1d72670ccaf080938b666383b499bb0c5418c87669ccf00dc01a875507c21d2a68dcd1b1cce23d447688eb19ba399c47a8ceb11d623b447b847511ae236c4638e2d1156336c4564cdd81ba1d22733ce6719ba235c6708e811cce39fc71688c9115e34347088ccf1a12334c7148d0710821dfc4214e819cce1d2446188c71cfe38b2670c8c1118e33847164e7f9156025c4564e7d95b6373c56e4e7b8ea61f942984e7982761d2a73bc1e303d6329273ac0a1013e3292739c7490a7210546ab4e71854218ac1424e6f8e9a04040ac8d849cdb25bc26689709cd72ff46544e299c52215266eccdd11bd363e6c78b9a9cd3363c5cc4e6799ba2382667cccf1101384670888909ccb1d642b786410bd5398e2d587549cbf2dd45bb8e5f06961d6a730c75905360a843aa856f0be5397e5ba86df16ed397654482231515396e4df8523138139663a7851d0912141272bcadb0c1a2b7272ac75503f230dc0fd4e53997632a2728c9fb19d227e2727c9cd139e26fc4e089b30f5e26aa726c50f0ea1392e1408793051539260fe87549c8f1d2405b87910169391608683069c871d54100877d03f939066a8837e9c7f1d440c38e19060e30346f74e3d82a61d3271dcce90a961d341a4804d19e538e608581090ea2152c3a64e378dee1bd43b44e35850e1eec1404dfb8eae075c1578dfa9c67182430287689aab35543ae4e31851e0aa41454e2f8ea210946b34ce7868a04ac1964d15895e12dc6534cef8e6a0f92674c753033e154c3a64cd78eaa31dc63d85a699cb0984306875899c7084c3ab4ced8982130c6534d1186061d6a689c74f0a0a1f7c2804ccb890e13f266cc751092614742894ccd8b9a17246534cd1951208cc5454e2b9c5633446668cd91a3a24746658d131a2233b46718ce519ae23f447588ff115633a467788ad115623b4475887d10fe028c226874899df221444c8cef115623ac060888c99df229c44a88a51176233c67788e29a23344445a8d1519d6232a689cd1519d6344c46788e519da23fa668ce1b128938ae4ac89571c56251c66889489c57347448c8d251a5a337e70d89429a3b347466f8cdd11ca38ac68988d099bf23ec66e88df11ae23e4476879d11d5337671588cd119633a4716cd0f116138ae6878d11116d343e6878e2b1c5a337466f8e2919cd38b666788829c5738444494e2990a237644294e27940e32f45044e25948232ec5214e238eae293c0f48a509c432c2c1598b0c9c3f2dac6ef8b6c9b1f363c5cb838b1729363e6c7875c9a172edc6628bb89c3b2efc6638bc09a27344445d8d131c22339444b4d119a2238746678d0a9c3b384444a4ccf90fa1d3c43f8ccf1ada1d2270dc93b098a1d4a67dc757146a28cc67d81bf0eb538660c187509c2f123427e4e15820605640a94e138e9a05740208d5c9c2322346bb888e9c1f23ac476848108f632aa706c74d029630840a74e0b996e32a2704c63d0c6e1da2703c407081610343a4875907120a5c0d5824e9c0b140c3a74e0396a20c845a94e018bd21d626ffc7e70d8d37f61bc875c9bf71d5c69c8ca9008635f26fcc75d0e1e19b43734df78cce19a46534df5896a1d4a6f9c46f195537c623087489bdf0c3c1888ca89bdb0b541698ca49bd716dc2de8caa9bd317ac3ac4de788fa11fc3b44de58d3a1a6434b869b195611dc23c87689bc72d4434f8b529bc30e3c0db868305d9377e19c86d30ea9360607d8d809bbb0c4407d82f09bb70c243d283029bb3013c3ab4dd7890612143b44dd58812116a6b4c70f0e261d6c6b487509ba7162c6534dd1886a189a6c7cb95172e363c37f87589b9f18543088caa9b9b1e8c0a84dcb8d421a943b44dc99b0e1b9a6cbc0271b2e1d4a6e3c6710cde329a6e2c58d0b51370e10887569b8325d44c54dbf8e1e175c2bc8dbd8c021f6c2fe4dbb8be61d626cdc2bf1b3536e619387669b6f1d346c287a51ab936d63ad870f1ab21a3a6d9cb7f19822e026d8cb5116a61aa43558caa9b5f06640684dad8f1a032a6d5c2850f7e0a026d4caad1585369e58b8cbf163136865d08da09b4b14643a84da3858a0dd26c6cd8d175536866c68ba89b27364c3ac4d9f8d321a5c3b44d9d8e1a1c2c3b44d9b87120df26ccc6910eb5365e259874a9b2b10c42024d9384a61ed412a4d9196a20c4c5a94d8f972a0e3c5cb4d8d974a330c5d34d8b8f820a226c3c5d91b0d32166428caa9aeb33540be8d749b131cbc33686c69b0f175c6534d8582aa1d32641cc83191632aa6c1c57d0eb535d66ba87509b030bbc3da82f09aff12cc3a94d4f9a9e1d626bec7571af61edc1084d7b842a) (ReplayFast.packedGroup 6 0x15a47754fd9865e339a7ebc7590ade1c1c6f44fd58eaa0f6c36b8e969fa710846704fd18e120e3c3ac4fcf98f631e47774fb59f6a1d42732c7590e0e39927e6c099013632927e5c2db05ce3c5a7e4c4931e253f1e33c8cec9f8b1b2c3634c9f993e1da27d5c3891f553f0e3a58eaf0f3e3ac27e0c4bb0972329a7dfc4b1095a329a7dec2c3058232927ddc67d0eba0b44339875a9f733a6c3d98e9c9f0b1d6420587070eb215bc7c24f0d89163c327dbc5651e053ed620d851f1f6736943f18f089f630e3c1c48e829f5f1a6c34e8caa999333243a44fad99d23bb26e6c74d1b9a35727d5c38f1cfd3ea60ca819b0ecd3e9e014809b02523b126cdcd9b0eb93e960b8816f19493e8e3aa802b1f253e860d58ee69f3f064c7764f9d8352329407c82c902de3e6e0838ede9f330b3c1668ca49f2f3aac3d38e789f2b05640ae8ca89f271d540d983371d8d3e461c4837e9bb7376c3ad4f8f888233827c6c2a70c821d627c5c1ed03de32927c4cf890c5e0a943ac4f898c6a1d527c3c1b50ae21d527c2c7590c5637a27c1c4a90ea53e062db82230ea93b3e3a48ecf0f123b2a7bfc0731de93df65988b469ef72cc45a14ccf964e2c0c6674f7995be2bc27bbcab715a13dd655b8aca9ee72a3c5524e239c4629e26c7ca6314f138965318a7e9c4f389c7124cad938a2762797c9c513bd3cde79689ae9a63266c4d74d2f933626d268bcd171315386e70d89669a5725344b34f359c36258279dc94d12c13cfe79e8f3f15c13cf679c8f3d15993ce679c8f3b15713ce67288f39154d394667d8e51152133ee7118cfb14f5388e7118f351a5634bc5154e239c46299279acf351a623cdc4f84f359e663cd44ed4f339e623ccc4e34f319e5a3cc44d84f2d9e5a3cbc4ce4f2d9a2e3cb44c64d179a3e345c4bb4d1f9c36347c4b14e1b9a4e386c4a74bdb97b62f6465680491ade0092685cf270ca936562ec8407195e138c2108d949aeb35dc6748d749c3f1b841fb4d0f8e6e0fd268ecd1d1a1d384668e88db1c22387c4794d279a3a349c68588dc9b6736cc6c74f439b663d0a710ce211e853dc65a78b5e9edf2d345af4f6d969e2d727b5cb4d16b93da65968b3c9ecf2cb459d4f6595f6334a7b1cad915d93d8656b8aec9ebf2b645754f5d95ae2baa7adcaad15893d665578ac29eaf2a1454d4f55950e2a727a9cd1914dd33e64f28cf89ea3279c67c4f4f937a27427a6c9bb13a13d2e4de89d29c5738ac4c14f499c562602687c8db1a4d347668e8d0f1165347645788c89a6f2ebc69b4d1b975a34da692cbaf176534b65d68bb29e8f3d1c4b54cdf9e8e25a2715cf471c5625b2694cd2912a13d1e7a38cdf1a5a349468d8d1d12353d1e69489549e8b34a44a94d37976234da6c6cba31b19363e5c98d8e9e872e446c74e69971e39a27a0cb8d1cd136ce5b48db29c432d9c6d94e2996ca38a2683cb631a0d334e5848cd29a132c1c6844da7960a369c7108b109b4f369c58e4f3f95923cf655a8f3b95463ce65468e5194ee33ee7118a609a3328c468c4d21945e3482691ca2d1a4538965148d2a9c4734bc7118e25144e33ec51b4e259c4a2912711ce2314a533e64fb8cf89a6b27d469a4d3393e634ca713c9ef1a6134be79b8d2f1c4e27b472889fc9c4f389c5054f3793ae3cd64e18f33935a3cc64cc8f2f93123cb64b98d1792be347e70d894a9a4f23c47084e1b9c3e386c6938d1f122623bc68b4e1b9c3624f270fc8d91a1722bc4624d0d9086343270ec8411a1934de69b8e1d1a162ef270ece1d178934de69b8e1f1a162eea70fce1d178536ce6d98b7d1c3e2dca6d9cdb3170d38a67148b7b1c3e2dc2714cdb31709341e6838b791c3e2dba683cdb31705334e6698e211629334e6d38b209a1334247108b129a13369c58f4ccf999e38845874ccf9b4e2c6a68ccd19199e33ec51f4ccf9c4a293268cce2314b534866908d1919f628f268cce25149534867118a589a47348c6908cfb147534867128a489a47388c52b4d2b9a56348c67d8a389a4738945234d2b9c46295267cccf91a5639445024d2b9c4e284a69acd351a5639445014d2b9c4e2842699cd331a5639445004d2b9c4e283a698cd311a5639444ff4d2b9c4e2832694cd291a56346c48b8d229a53386c4a04e119c2234a46908d191229384670d893e9a1b34347088ccf1a12334c6838e289e570f7473387489e532c0414e8afe9e4f0adc3ab4d798b1e16546bc82809cc30a5c7304f2599620b0c07c80f69c0f09047034de5995e024403e806a9b030c446c04de78d2e1a646f38de49e4732cc0d482c1034137563a484371ba9330619d8cc1062a089c1a84cfd8892136c67e4f218e9211743eb8d4a9e3f1d3c28287d90a053c7665c83110206056407d81249e371d741bd87c106ed36b66d680ce9e330dcc3ae4f1786fa1d7278ac2ff0eb53c4e28b87509e23144c3a84f0f8a021d3a786c4ff0e9d3c2e282874e9e1314543a84f078a221d42782c24f0eb13c0e659855a9e031a343ad4eff8d2a1d6a77ec68f0eb5330e661871e9df732ec2c44ef98d161d6a77bc6930eb5331666283b09deb02ec3a44ef388b61d22778c4590e913bbe22e87489ddb14c43a94eeb8be21d62774c5ed0eb13b9e65981a09dcb17bc3ac4cbf997e1972771c5b10ea93b862d787549dbf32c407b4edd849a1d6276dc2510eb1))) (q (ReplayFast.packedGroup 6 0x43de0f48756a1eb3fec07580ef1bdd43ce61e8ca8a1e31d444d48e5b21df26cc4e44ccf8e92230c6675005a12e4012876cb591c51385670a874ca1d742ac7ca5053a0a61d62874cc6b0b2e3c0a72cc74f0a7e39626b3c751084613ac6b350e78ba2175465350e58baa108c6704e3b9c7238ea871c23d034e075482350e181b2036c66e8d429c9f273c72789a9136536e65a88b531c0636e26c1c9bf2116270284ed09d1b0532166438f09190a17f2857cd59215d437e04880931949430e18983290eb632a435490c2a1bb425c59b50db8a761b5474a50d9882232aa86bc31d0d3e1d6a86ac44b0892329a869c7590362432a868c0c70f220322867c4e9219b1c4c37950cb8eb23b5c3c48edaa193153472650c7808636b2664c539082a3bca6b6cd6d199141968328cb51951431626e86fd0de5430e65a8caaa18315e478150bf8df61bca85ec66b1f6d42d62bc90b4a1771d44751878d1d4942e68308caaa16f1d3476187831c793ede2c58fb6a16b15ec78a50b3833233ca858c661215f1c3c37950a98cc242a2856c74b01fa3aa2855c0cb1816031a854c70f1b0e1bca64cc4bd0e993f767718fdd1931429e3aa856f0d9a3b8c7f08c99993232aa852c4431fa530463888e889d9b3b346088ecaa14725bc4b8816b02da32a26f9c46d1be5356e0d98d5a984b39e46128eaea143036406d8766a13f31046544da38eba0e246d1509d837e1d5a667d05f1a4d3ff63a6810302b23b0a610c75b1e2a3af46108ffc9ecb18ec3238768a0a31d648288ee8a0771d4c21e87311cf5397e72f903a9a5334344ae874d0e9625248158d2912ca25e280cce5f20313ffe72f8ffe9e533ca47b24cf799ee3ca46674d079cbe341a6d3cf291b4d3d166868f449c4f404c7134d23a026348a690d0131a413d4e8098f5299bf343466f509b9a1a34a270dd0171a1a386a7a3cd0d1e8d3ce680b90131a1a3ce45654cfb9a1a404c80b8cfa9c47405c68690131c453cde68690171e6d3cc668690171e613cf680b90131a1a3cf2728d0171a1a404c7288aa49e6b405c6868f349e67405c6868f3313b1345e68690171a2d347e68690171a3d349e68690171a4d347668690171a393cb668690171e5a26d2710ce5f1c4136ce72f8db29e87397c7a14e299cbe38a27b4ccf71ed13d9e67b8f669a133ca46844cd39e522bf4669509999ee2ca284bccf71655425621b843b194d424e3238e949f0f3e1c0db8758a12310dc21d8c6aa11f0434751508d9c9e26544cf508b8a4e14946554ef58e9e134c28f8d129d933b243bd8ef4a1133ba43f88ee4987330e465450538c5a414a6b6cd6d0e9d421e3ae84e90e263a22842c759052e364a841c8ed08ea23aa840d0171a1a347c6e08d171cda257283fc21d043e1d9a83ecd3903763a4283dca750eae2a5c54c90799cba29f452e8a66a0ef2a4c54a8e5d14ba363a83ace5f169640e47b88f431c5241be6c68f411b4241ba839cf070fd639327c6c3ad0eba1cb43a94e2b8d3e0c7c3ad506d868a0d3c2c790338d9a1b1a7a4cd0d1e9240cc4ad8e1d20da38aa819ccdf1c553876815894699ef2c8c7dd8b249a1b243c4888d0d19ee1d3a686c0fd0e95397e72f8756a02f405c6868f2b1c39405e3a590171a1a40cc3a483df1c39405e3aa8e1d00723432809d013202e1d62794cb0115fe41c47948f8d0ea941c68228748a0df2ed469b506d9a523d1a7edcfdb0eb141ae221841f19c141a61a0832ca0cf00fc6cb8ec4a0cb1ad43598caaa0c71c4433686f2a0c315742ba8f02a0bf23b406e88eaa0bb12bc6534fe99fd21d4282cc04920b1416e39586650de541660148ec49d1b1d743898e8ca0af1f547774fef8ea2106c7f7505588e211cc3b45053882a37a2828c7d71b75413e70287d51e1941366cb803d1d893c363a7851d1e1938163a7851d09163812825c6c50d863a22824c1ab208d32567318c951d2d322e7438c8b1e1d411e0de8ee6a08b411432482a50ea941163228758a08731041338ca8a0831d443888fc8a07f08a4654500d80f2403281ec4250bf540ee5a58f711ffe40e65ac8b5b1b222cfc5a25037968a2d5281ac96f02d225c2708ce6d12ba3cea675cabb159e2b8a68ecd1d19d63842819ce1d1cce3432818ca93205f299c53e502d92de133c4b8502b92de05844b84ebb8e9632a47ca802d1f8534463ad8d110f6e3aea814cb331689409e6968d1aa04b265c4cf50238cf2407a643cf09190e3932810cdbb190237a280fc5631e0540760f381e11949406e5598abaa0331d6c5a08d911ed62d245ac8ffea02f288c0db8a24a02b37bc75c4f8d95fe3e34580501394463e1c5124ffb861a3fea63fc60118fe17ea717c713084a38bc6438f089d1b3a0c3ff8e8ca023146c8084fc98ea214747e450118a421da2807cad315cd40360368ed0a0172b9c57b500980963e9a803c2970505401659b900396922d62800c2af1c9533966728ca89fff38847148d8d1e8234b46d08d1a9ffb33746544ffb86161d9a7fcc51f19553fae7f5875a9fef0a1c3de82829feb267c4d94ff39cc61fc47494ff1881633827f7c51f1e113fb620985f49fd70c2c19e8eba9fd3147c20e8f089f9f1d243aa83d91cc63f3c63d87d51be13f9e2038ce09fcb1d44248851d1e253f8e6468c891e253f863aa86cd1fbf15bc7eece9718f23b8a7edcd4d1956) (q (ReplayFast.packedGroup 6 0x3b7a5edc02b01422f6a8f0c02b2309477e73a82809ca347048e991a314ea3942837d1d51e8641ba8eeccb71bd5476e8e091a31e6a370470e8d169e5f3cbc6994e798e9600cc73c4ec18f723b0273cc74b01f20cdc73c4bfb988230b46544bf397e62fec6db51d98eaa0cdc76051d78eba172c8a451d5a3aa1d6c5ce8719173d47565ce9155173d474e54f91d3153e171c55051d38eb208ec5504e4f9372393a8e8c40f238a472a8e7ccd522aa1a2468851cd99d23bb27d5c3890eba3f447d587fd1d05472e6ab87d31a95472666d82af1b5531ee291818d0ea1335e3aa8cd718f61fcc7704c8389ee39cc7798c771905471e25f812d0e9947167438c831e1d3e6e07c8f9aa3871d642b4919ea38326148b78986a11b1d444d589b7211946fe3ae8389046e3a027c0ca891f022a2a8ccc75d23323c628dec0e5019146ee5fd8ca8a3730a6c8d451b7a1ba2d228daccad1c4d46ce0d991b29e573cac01c874aa3670e2417951b1937e062c4e051af83ae46a28d6cf9501f63aa28d5c2af012a0a128d4c2af012a0a228d3d1a311ae417c68f4f03994e439c78151a5848a0a02667c633208a0a2a693d1a31a4e333a8d1c8ab19b622b286bc9a11366435a8b7d16f0ea5468684c8a80a33f1d6431f84151c01368e1c482c51b461eb478b519d852e0254143519b8b1a164c65351998f8e37f2841c4d909b6329a693cd271a3a420c46b5197884a180a8cac2a905220a128c9c131025e35428c8c74901ae3b3a8c7c7530a7239ea8c6cd3313922772614cc2919513a167428e88a31703e41754c139e0a304c76b51898eb210548c44d339e8e34ca713cf471c4d34d67a38d349ea33d1c7a84cf99e8e33e267dcf4719f5388e7a38e229ca33d1c72851898eb21bf46f44e858fda3a128c3c4350c66189a8c2c0a1008e3b12802c383070e45a2767c749005a3b3a7acca67150641ec7aa8aab1eb22afc7ae8ad31e522b9c7b5913b200a3ffa83dca8320f535863ae85cb1ac140964e68e4f1cb64092640cc810bc6177c7ee508ba1161d3a8c1c96f09a225c286bc9cb132a34c2715ce2b21ad353e7a38b3f0eb634bc4e489dd1a66299c53e8a9315522aec5678ae3223e34645a48f711a6232b47138d8f1ee63dd47bc8b35168a2d6c7148db31b1a409c6d08e691a0e3dee5aa8b571bc62cbc7bd4eb196a22d4c3558eb099a32a245458cd1207d419637c90b0a1b343643ac4cbb997632aa86bd0d720c9309e61382f2a1b343646a750518eb2181c8284bdd97c62f746a8512380f6448a748c7571d221e14671518189c2138c653517f951237ac545517d8eae0d240268e8ea2f7112467651798eb60d246b251778eba176c744517588ee11f46d84f4793d645444f44f699ed23d1c8b989649e8f3d1c4be517392de25c44ae87ab12b53ac65a890c316a5454e8a98756a00f08dc8034bf197e23ac2619cc2f18663b4a61dcc4118763b4a6b2c75b073235928b8c13120b145be26f874ea2db11042228ca6a2d71d5c02682af1d1d45a60af815b0ecd459e2048ce097f31d5414981b317f14596573913b21b9458e4a48d2b0e9625e44bd902b12b63cea8b0c2af203a36aa64fc1d7193d457e2b18ccd1e0545762eb8d5ea2b7395c571515999e233ca828c56d20a1348e6a68cab0aee180264fc29305153f563aa85651fa93d2e65c8df29e9f3d3c7a589bf138226dc4d587af135132866508c9ea12f11042228c6a9c7f38fc3ad4cd399a6425a7b3ccd31ecd34ce6998d2299bf337c4be4f699e8e25fa84bd0971ed1346684b8b389b4f369c56f8af49a4334848098d1914e1455e6908a6ca13334845354da79b4e4262684caf91a11454e8a9875b0dba0d3c3a651558e360e743a8515386961d5a8a8d1510e9e15140c98748a2a31d2c2a0874ea227316c8894ff198b23fc2824c1e1046a41228a1c63f228544ce62d9132a19b170c866505981264162827d04f0e9d38be7178750a04716348114f8f89b6102c7c74e458eb60e6472250e3859a438a852c5d5214942f62ee90bca1870cac8615089a1121d627f9cff30ea93ee67dc87549a573d146954f7f9efe1d22896c4d5225941ce8398750a29f16642cb8ca6a29b1c3c7424c958da232528a5c56f0d9a3a5a8a4c6fd1d05451e3898e82a28b137473f5143882a45062b787070be944fe2b78754a27b1c3c3ad513b95ee34226b1c75d0cf6358a89cc75d0fea16646358e88a26f0ccc18582f2a26b1d742e186fd1d1b135c74651318b8644c2899cc570b8215e48894e958e0a3a52898cc6b219b1bf426b90cc98ab3154653512f858e0b24652512d8816439282ec2af0519315662c8c5520b9336e04e8cdb0e9144ae0668783019d3ca67948f66a25312f43a951279bc61d6a892cd1f1a2e3704815895aa237446c72b8758a24703343c280d0a2432b8c88fd09915e6369a88ec4e709ca329a88dcadb04ce2b7288cc8ed01be23aa805cad32016342288bcd911b621d6a88aca89221e2a2a889cdf72223159c781510f84621d5a7bccf7919ed44363a9910b8b2e33b26e9c5911ba544263a98eed1cf633a42a6874d009a0322883c44b0892371a882c7530a8e14d477651038c5a189a880c0dd08f61d2287fcf090fc23c427e8cfd10e9d43f63ad8311020a344287dc4d508463f9a87cc439080e13548724ec99d921d227f8cd411fe1) (ReplayFast.packedGroup 6 0x49443a9526fa4de1d4a8fec5c523f9472621e91c8a3e347c43a452ad8eae3c9c0268dc2a227315c8894ff198a63fc274ac5431d294a2694487529f370b247cd4cc5874e3312938d2710ea53f5e7eb8758a397472c3a451cd99b6473266bcc7719ad41261609048a047173c8114d039bb2340a5fdcdd90e8e0faa680cdd91a01305e60b8bfa9c4f00b406b815d00823ab2946d28d1c4d4aae19183251a85399614b8e64a523371c9484e99a25e3a628cec2372339488685092210ecd431e06b90c6a553125486452a7846e0a5c7fb4f599eb22d4a864c751084a4322773c1b91dcd4a966a180caa547479465452a1a52e47860ef91e0a53f04a40938ca49e673ccc713529d83ae0a6c8dc929b8f8246aa899d13319d9478609491e0a47f48fc5a84e958c863a528f2c0df23c94a664ea8d329d531d4438b854b1d514a5e12192969d4738646068ea29b170a746c58f3ea52f35448978f9a9e5f272479750d7846e4a02705ce0b21ad4a565638ace9df735347d78efb19553bae2af8eea999333243a44e99871234ec8f74ee19dc21fcc74c5293a25e3a026bdc7571a7232a40dc8d7aa43f194490f5291a3364844653528fa25e47ba8a1cd4d228537066e08d2ea51b26547994c9f846e327a6e8c72b0b1e19446e84cf78c5a10d467b4e699c5239a277dc5770ada3bea945c7510e2e10942ab8ea9892e41ca753cea70ef63aa2694cd2923e9458e8b191f4a3f32a548fc52598d9a1304261919b24b14a26219854d24a14a1e31c8e72a50b1d746359144a3f743748fd527d9ff649f2625cfbb057e4512705ce0b1391313e6278c4b0ecd4a0e3a6895d20563942940c293051149fe89d911f19a64062849c7210d9e150c8494ceb95ce29f489d8a9319a633ac80c50279b1a409a93ed1d524f5368647680e511d539a66d98d071b1a39a46928da11a6d49ee179879f05d949e62a49270a4ef3f441c48de8998b0cd41c2829f032233127d3c2c9225e40747d35275887a49ba80fc4c119da466c80f52739fa20e248f452718fd23bb2937c7e924a1459e8b38ca6a28b1d743969144a4db3ed47e48caaa4d732e46685269a0aa472a705ce5b135536c65a88b531b620cac1948e0aa02f26fc4e0818b202d353e6698d4e9f37049c7cd52678332031a675d1f919d6447a656ce27195a49964df89c11b0606340c58e52a44f2d2483a8f7116662cbc6f192269d5f056c75752639a322d22682cdd91a09498689791bea4bf0bbc3e382e8a4bb297c3aa875714ea39749095201a4023bca861c6ab2185491e4a4874b0e9a25748159246a4b729f492552599bee490a8e9d09923a5495e07690f4a4ab32e4654525393c234d2928c4d30a723bb2927c755006648325ffcbff21e549364bc91f4a4972a4c8fc52498166034a923cf3b1b81491673380331d2d41ae26a906aa4871fa436352418fd23ffa91fd22316a531366268eb6a47b37044d05033a0661b1c6ef82eaa47737046985027a04e48e668392379cd2368291acd31236948ce54991f9157548c65448229151541de83b91f89b3b3674379522f897a1d4a914d0dd171648a2699c9dd1a6548b66e089a1136548ae3aa803104423922914cb49244f2d64912ce2920dd3a7e74f87549fff197c8195031a06247e274fce9f0f023a72801cf6b21ba400c7ff522386520cac6544e6387b2398a757c18f1d5d48562b786cd242948860cb80ca9f3705bc7cd4d0f9a1e0f9a90fc62b0b1e189a640cd510501398614d86cd0e0e3994730840b2336320290ecca71f1f10847c7521b9c4639447b992199cba297290bc66d0e5a1c3c862521589161a12909cd8f1ee548462b190c0a41f182c844520d8eaa0a6c76351458eba1bf48a24da38eba08dc6d14e178e9e1c1c70b4c7b937e31ec4e0520b89661d4a904c7530e5a39ea903c7532106463a700c56f1c01481627391fca40712cc3a9520198ee355a665c4150e0e332a818ca750eae1d5452f8e5d206147fe3168ef2a3fb108c8b351ed887a47b279fd0450c5a0a127ebc4151fad343631f856f1d2d405e63d8ca8a1b31d4c396918ea0cb170c832507794ea1d5c5348a7d20ed331e3298cc6a0a3414486c50138ace37a267bd14f0ca2189a892ccb71955468e37e874ea3c7472c8f18d569d8b170c2bc90229b2f365c7624f598d461a9c3b450538ace414a78bc75d07020e4478b4f7b8eb62cfc5a28f7a9e833d046d051d587020e143b351d3a3a647547ac5019a3aa346480c4d4fa3aa474c6a751c1a382468c8924f47a3a6468c8e08f4719ee404c80b8d0d1e7e2bc272fd1d51cbd41d68ea9074a10347048d19080a3f7475480c4fffa3aa3ffa7b9d1d31ee53d6e8e98f5a9b53474c6d44e1ba346386a79cd1d3234647047a38f3899f7468c8e08cfa9c47468c8e08e229e6f468c8e08f369e63468c8e08f309e7b474c8e091a31e8e3cf279ad1a31e693cce8d191c11e65345e8d191c11a2d347e8d18d1e9a3b468c68e4dc1a3823702796d1c123463cb27a4d1c11e92264c4d34d8da3aa36326d0d1d51b4147e68e98aa8a3ef47044c851f5a382263a8f9d1d3155547c631f83df1de53f5e31f8fd69d8b00ec76251ef8eba3c5c3d68e80a3db0abc14051eb81ba0abc04a8daca3d3325c8e251e785061e5c1454c83992e320a7fcc51d1ff1479603d80c8a3c741147634edf81f2)))) (q (q (ReplayFast.packedGroup 6 0x14e47778d5707b2103c7d7538f99b610f4144538d852e46a267ac7570692013467a917ca71703742354e119c22458a5ffcc1317fe3b5a6f2c0711bc93c8e0de8f22a7134c2c3a953878eb63e649c2c1bb22f14e0e3a8901109a63eca9c0cad51ec63ca47b58e211b1a3d047148b591692437489d937fa52a2ba270bce170e9d3c867908d4b1dde35b48388f049bff1b346ff4d078ea610cc8c75323a49a39b48b14f7d8c1e184c3b44f7b8aca430275ecd4321c23af27a3cf391ef23d1c72b8ab2a6831d6c9a08ca89ad732a40d78d6a9e5b3cb46995237a46e3dec7be93231a0d4df6572911ea17f137485f537b8332448a709ce1326f31d347ca8ca9020642da9bbc74902b23e546a1937580e63b228b8cc01194939de73b9170a6e70cbc8c5537180e23b229b7c07119494db66748f9ea6d71bec2e990b0a6d31d4c29985471dd93dee59f8b35168a3dec5ad8e68a6874d0c3ae53678eae454c6788e8f19eb1ee47505345a68a16cc67a4e119e8a1d344ae89651c214d964cf908d137240929b1c749082a18b46ab536199b60a02705c4150c7e17d2796cd271e8a259492689a11e5a382c3a74eaf9d5e1d2a837ce2920dd4d7e14b92daa6bb136c6704e2f8ea21534717535b9ada01c484453598c820a5c8104f3393563cca7accf5916a1499e03e92669d4f3a9c3a553579aee03229aac1b11f294cae46b905f1e6941be7a1906f1e824c2c6964f858eb217347c24eb5845e3ad2838c2a120e140d6259812d0e954b8e32892e2a14725bc4b890a30e9639b43a6903526554d4e6bb8469018d30463ae84e9182146ee2748e88984b3f0c61291baa6a31d7439585d31bf1374631985d31ba14d3e0ae80451b9945de11b9176a69b37bc7fd8041032e0384065534b83ca4722912cb41244a1d6a9a4cbe517ce2fa46fd5347a336444c6535345a02216d467a5343873235ca9a0cdef1d7b06ec75e533fa08a479a99ec3ab262d40fe119903ea52335049484c1f9846307c92f4c27984e0baa99dcdc318623a3a98ecce926394ce66a891dea66f36a47ae53358536354496d5333833a38b2998c1bb043608627f1cf9502ad45c68b88ca4991b32346d28fe29c2f102c70b4e338a8e38ca968c66325a13f7e7ef8754a65f42748b5532d837632a278fc4891e3d35863ae84dd0e623582984c75d09ba1bf498452ffa3ca4bfa6b4c7131ad206643a851478eba13a48a3532b82ca32a2994c0451b854c9e73a8288a2931d7426e9148a64b058c3b353239b222d52990c4d30ea1419626e9064a25b112489650378eb62d046c89036a43b350490e531f984630ac85b531d99aa13246794c499f062572623cc4718923ada98dc75103324c42708ce1126333874926510f809a443c11692209dab036c76a4f079e0e3c443f78750a62f079480053158e66453c313531381de3ab2988c751073238660868e18a11f1d441cc908e99cf0cc46734e119a56493470891f4986f356486052a59c1a4a92891c0d522454c3e987875a985f30bc61b8ea0a61f040c1888d10a3bf0abc8ef530d8cca433a969c995133e4b4c3a7530b875a1cb43ae53099d061ff473f5307939234d2982cf1d19514c0e68e8d2711ae4a2446153019dfe1f8c6cc52a98ea21c5c95452c5a1324b1268dcc610916346a966c74908764b3297fc0e519514bf6219926ea5f700cc14d8eca9f673ecc3a852f98e5a44c26a7d1f715a62b9c6a751a78e92230c8d352f797ce4bda8cfc7f7233d4bde5f28be91d754bd654b91f2a0332b3c80c52f3a36a396c3a752f18e9e3cdc72d91b4a5df1694363513fa27e3a5a976d19b1af232c473a52eba12a49ba974c29105560a1a973ccd1196e45fa972c2911ff543c64cf90f0a5c710942ff525b8eae29d472e925aa08f07848234d37a12a463a91ac9a9246a1d426c6cd8d1a6d487e3998447243d4b864d9924d133d322e645874ea5bf3f4437e91ee9fcb1d442a584d31fc93f76383920f8826483a810d0211fba36ea96ecae31a11353e89d8d4ea5b7025482e52d9a2ae2a0296bcae51a1149ae935917e9bcb05c46f24c8b882a14e46454fe58ea2124428e8fe49fdb182c7f64da58fba369296ace7520b93c7e2698ff91e3d4b4e6978e0a9e1b381478691511ada391a968c5672181346e2698ff90a0d34b66968d1aa0771d4c26e8539207540665738ae3227640627f2cda50fba3f92967d0f11a654b363a4863f07ae3322740c7c91d014b2e0eb905ca59315cc6554ccb8e9e136429c8ccaa56b0e1c95a52c79a3a3cea962ca8125872a5c8fb52c1958e3dd295fc2370526479a95ecd511aa94aee03e8ed0a57334246695019a23e406291ac74f132a396c91a52b794ba4ac26d8cdb116b13aa66bb8ea8a56b1d24124824b0706428476452b395aa2b9a958ce2523f229d46c74f5b89ba424486c516596922b548b24d4982e23522690c18f1ff535263a881991a91481621b92049c572d447158b52a0b71c4c82d52259a322d246c88b591ee24892823c241208d320e3ac84f11905362e3168d8aa2bf162c62e915ea1d3315c62d90e89ea33d446904cf999f234827a9cf511ea5349667c8f529b1b36346924d2d9b1a34b28f9d1f31eb54abe8f98ac0a3ef47cc55f4cdf99be47da7b4cf6923ed34d64f18d34a3eb25ec8fa5261a4c21d7293ad2750ea547b666d91eca4a3) (q (ReplayFast.packedGroup 6 0x41f61a48cf2a793130c87352bda57a1d72773c1a31dcd34361eb8d0c9ba7329c6e993c8a6531d5c69c8349265241f2686cd0d0ea94f9687b81d727c94fce1cb93f1869a38b274ec21b1d392ffe8028bfea7df3cac7904cc78e2a155436d8cc6a78f4f1c3ae5159a2a645626c1c74f0eb2172c37e93b0a36346c47298d829ae318fc6b853ed881e472a8dec04123794fae0b387669847101c7794fd38cf631ac6c38fd29d173f441c48e8aa3c71d5415180331f253b763ac838d04c63b726a5cd4b23c530ae6158c231c79495e3a6815d24ad4fa620390a4a7cf06947734e3f8ea2043471f53e5a4821d52673c4bd0e9a339c259874a9c2f1d3c29b8e16a31f2b1c72b8acf15ce2b8c98bd13b223e48966699224a1c3438418b831b214137b61d581e5055e469404f80a11bda4c5c9f18fd90e954c5e0f283ab055e176c98b874926c21b8c372874d231e1d3a9f1c4b30ea54f864ca874f136634bc4d593dfa606491a74ec1ad1d394f7655d926b249536066c093c127b72fb49ba53d9a2aa1c3c8cc4f91846e3e42908c66f24214f5e70884ab22c538f63a68e3d0f0e36129eac4b30ea54f4e2598752a7a319bc2cb86c6a24b40b489290a2a6034c043ad53cf9d9a39ac7dc52aba5564282878c74f132a43c29e3c665278d330e38385210c2e1abc66153cd9cfa32d46724c299852040c65453cb9b0e433a834c33120d14f268738f7aa0d3076483451439a82450a9e3c6fb1d154f1614b9374a78701bc03b8ed0a78336047bf53bf9fa20e248a34ef58e9e103c77a53bd91da4bfc475513f8eaa18ac89f53bba38e454c3f3934ea6871d741c482bf26854ee611b8758a1fb1d6c1cc82bf21f941f683e8ca8a76f482c673874aa29b1c3c8a687ed1d114ed688f92c1a5822b929d9cd7719b137f60f28d629d031d747408dfca3fb0afc7bfcca91bde3dfa8f7ccd5021a393288ec0a501563c128f4d1751eb13efe7df874aa253137429c8faca3af482c3a54d63846e4d7a9d8c7590e9210f43168539082a4ec47394ee5833201340ab53758e92350c9ba8ca8a7371d549cd8ee29a97352c8e58c8f9e561d52796c74b01f60564753504da09a32928e0c75d1b0e37e2840d08123821d2a616ce7b1dda1d34674804d19e637d4096874aa2ab455438c875a9e1b0f6c29e846499bf337c4b78f69213625244a387a912e133fe3a48e6719fd3b3e1888ece97e32fc43a5535985364d62730ce610eb130e661c8748990713e46414ccda2163332731ce630ea94cd60eb9334a5ff11d497f504fa09e3c3267bc5bf19ed478e8f18748a1771d6c3a88105217630b46884d179a2e3cb2791cced0ea535a66b4874ca5d74bac3a94d1b98ce346a61bcc5b186d34de69b8752a0b7174c82d52158e0e485268acc5d1a29300e6298ceca69f4d3c3a64f7b8cc63dea646cc8919194bee97d874899cf0764673520fa41e1d627eecfdd0eb13d6e7ad8752a27312f43a94e7f897a1d4a908c5c12421485e2e192169d171d7474587f91cfd43fe87f87509bcb08fc6f24da58ea23694789535399d24d4a804c1e72011424e37b9092a08f0b3482352058b8a48127c7c5c51f1d457e62b915ea1d317748744ce599ca2b6a991d3231c213e8e3aa82931f4545368a6875c9b93315c62e875d0e1e37228c0cbe917ca428a888cbef17d6428a666c4c319da130466691109f8b1b647e251fb965e47ea8c4cf951d4d367671b8d9ca75f1d3c9d7875d0e92189430e862119b646249d791810e9244f43a5861d04e2336c20387530e9214e477990f70b1e1d547958f92a3031d7489e874b0c4a09e4310827121ee163c2cc8597229e1d543ab918118d632c489c8e7f1ab6300c7d18f23194946263ac9189082a1bf46478ee50b32358c8c0914f1fce17dc8eb53af8e9244f43a5861d04e243dc66d8753275e1d643a78539221a163c20387551de63cac7c953afa75e1d248948751227a1d2c13c861d0c4209fc1388cdb0b1e1d542cb85990ea61d2487b874f082a420c29c8e7319924b7c9008f2b1f2647a2894c753227a1d2c312827519b6163c89487550eae1d343a78cf524a206f48e38e3b1ce94ebe3a9874919b64ebc2cc8597223a47bc2cb85990ea61d2413c861d0c4209fc66d874f082a420c29c8e7325be4ec288ec751223a39d465891fd229d4ec690091e8a3df44f43a5861d04e2336c3a9858f0eaa43dc3a78cc91e563e4a9d7ccdb04fe09e49d7875119661874310874f0b321d6c3a98749082a420c90b85391ce6480493991eea75f32cc3a98599223a44343a4840921c93e5e7cb874aa37746ec3ae513d89661d4a791cf23227940f638b903ca75b32e473e4c299c7a2fd461453ab8e1e180286cc75309ba43629d4c75309ba34da690cf8724f53b3e3a4830f1a863b3c0c88d20a74f43d476753a5858a3f62649c5d90bae33b43a94d159a2a1d2a7bfc1b124f5339656e911b19c9495e0228d5ca1eb43d492b80e91bdd3b3e7678f7f1bdd32466488c931d254e8e157804d21554e860848ca498731d6414b8071273a3b2476c8c1518714e7e06a8f7ea73b1d6414b80711e094e6e3e98e9297e33e546548bf11ab94e660d582ec9cc732ac6f58e62a43f16fc90f52fda5fa1d4a9c2d3850eb54c9e1579326a72f427475f4bf59c7a2fd467953959a8606248505393a63a4e463d38eb29aaf) (ReplayFast.packedGroup 6 0x329c6bb8c3726c244aa874c759242e1d3a65ed0bf098231c46c384b30e96471c25e85290a5a38dc6df8c0d0e1e336c224843d2216435465e857921d23e1c336872d0de63f443a585e50e9e505c3a5804d1f4d505e93d94170e9601343368c4120823104026866d1e4e09a415a82ad275631fc9bb8ecf04ce430c77e8eff19aa454c7615041a082454c9218ddf18ee36b48958fe906923bfc60790c2a083310498f92a51a86066489590411aee410c2fe5417846e432a65ec759242e1d3a9f8c19d056a4fc285fc66d0e1e1cb42608c711b0e42fc3a74f33809a1d2c7d3941d254e049c07c935506d63b7c753814527454bce9798f329c6f12f43a64dbf8eae36fc71b875503ae0a6c0198f930eb2485c3a74e3789661d2a6dfc445088213046538dbf1966361c223872d198e19b4606870f19b64a448cd84bd28521d642598fc5186e1d3411b82970e963e1c1c490cb1826097430782650e9e13743798e37197a1d5c953900906ca505c652833326a92f7e5718f752276447c7bc90dd16663dc65a58f70981b30343ac92170e9d2f660269266981b3034396866d00e22f645ef8d3b18b632bc3878cdb21ee401c2e9858f229e1d5427682a30de6356c3a74c0d981a485c3a74c0d995e3034225943717b22f7c69d83891f0e4e72a1bcc3719d9303662d8cdb254e1d5a9d4d0f7271a1d5a770cee10ea9316e3a7921706b20da466d8759273a0a5c0d9875518b643dc2c78289055e1d5a62dcc71273a3e1c6578c3719d94d563a580f9024e462c9aa8ea6a0030e9c14a82869ca744646d08e531c1d3dc67b89237965e2ccc81c8e291b6648dc6c651c5a0e2187c1434c779e5a350a64bd31f06560c448a99300a6c34aac6f04f979eee456a765cecb01f63e5a9c8c74d06920434a1d8199009a4e42700c7071c0130de62e8d87186d46e6254874a97fb109432885faa5832acc7bb92c0a6e31d247e693709de333a46d24cd78eaa0f6466b8ef09f6b1d44269854d1f692fde5fb8bfd1b59385e333874f1bee420c70b4d8fa3f229d46c752bf85364b6a716c2b5068e38b2a1cd03b0e9d50ee3a6804d069242ca9d7c36b275e50eca1c87550ea60dc48b790f7257e1d3c2ec875908161bf48f382af237241c49b087491ce6332464b853918ee4712a1cd43b0bb250e41b893af21ee0dac157936120021d24a1d8d790142316c3a890fb0e9d316e3a9872d22de1d249f1874b18b631641b8836f1f4a1d3c2ec93a9080e14e4670874d239647346bb804d1b0604b460680c9286e06e497f5439a87650e43a48d950e9d50e61b58371200150eea1d875928721d4c39693af21ee1b04976836b06e2477a976c16f0e9e43343a8543ba8724ebc1b590f728760dac1b892eca8774afc3aa54398ea632cc67653af86e20dac2c7875506de45bc87b93af05364b6a6c1c75b037a45e29d7c7530b1e1d549d78d8305264b2aa1bd2171f421d62a1ac4b30ea5465e38b9196a087373c65a90429be3097c12d9168a0af415c6f84fbf98ae314c7df4c4f9e0a3b4c6218c4ea117319c84551498eba170c8a44cf3a72233ca90cca750eae3d547ab921921314f2687b81d71bfe1d52618d1530dba33c46e68e8f0e9a370c6188f94a30f1ccc328858f230e13049e45433a2a635728a5d14b0ea950c67c38e96a85f45ac6188dc2a85b0a6c0eb91aaa7f71d5c15793faa85712f43a94e6d8e9a256c736940ca3ff1d2421e91fe9b8b1b342b28dc4a85316347bd542785c60b9c9065425a0e23fdaa11cfa51aa938ce3a88da50a9e38ca61acc0d0e993c0e2bc8f02a75b4eb46724d658e9a1d6c7228d65186a2fd2a10c33709661d2a7aacf5514ea2a02924d01d1ac541664ca9364a83f507c46b8d1d22c6502492384bd0ea5506e902929099030abc04a8c80a1df05dc0bd80c6a83f507c4618d2722c6502492384bd0ea5507ea0f87530a9a10cc8b7874f0a7249c2a0fc753283e43bc3a984330e9e14e48b7855124e143be3a8874b1a52491c3ab916f02de1d3c3a68d27118204b44ea8d33132a267c87781990ea6506c026905921e232cc92493e919d949266a88095055e49248d4541fa81212f46944f3b9a4e3ceaa0ec237280d41f6086907ca83705bc0b8901c9a3714e420a87071a3550668b783ad1dd9505e1d383a90ecd320680e9009190150569e78758a827013415790d0a8230b741708ea6a81f10f492850c9a2aa4322859c74d021a42ca94cd2a921cd4ff639993fca00343dc2c790010ead355e6f38d56a1e343c494c51038b7e440a875c14721d5495688c8da124aa383a878cfa521e150364b2924ca817275492950ef82f605d44d589bf21dd502696989d51a65501e80e938ca79f2fb45f78be9071247f2765cecb1caa4f3aa02d0e1225547fe8ff8748a5cb0a7c9724c259d963b3461251bb8eba1cb48dd4f0187121d743a784d70cda3a2a77ec75b1dfa1fec7804c958eaa0f6c64a54038ea6153493854018ae6158478153ff936e27329fec58f1bfd48d691a9076a7cb07949f25125a30644926f9cdf327d930a62c78ffe981b04040ac8e3ca11f01140ae815697eb1d440868bf5211e4c446068c28a29b45343ae53ed8a724fb29fdc757037a45f2864ccd502fe432283ed07d0e994fe62b5939aa61b1cb49864ef58a723bd2643c7510a9a109464353f78e9a01349fac74d0212))) (q (ReplayFast.packedGroup 6 0x3dcea148f4523f3235c6f888c29ea33d246978f4f27fe3d4275ecebd0eb538fe71f875a9c3750a470d51f7953247da957ca99255d47ce54c91f29c47388c8fc4cfb99f63dca8abd1571ea933e68ab8a82a13342647aa4d35939634d2699c9cb1a65337e66f89a49ed33da44d14d2f9ed226927a4cf691e9142068408d2e9a6342046984d2ba1022682693cd271a553d166938f449a3b34746954bf197e21d32730c2971cc15006a008ca69acb35943a84bf597ea1d32641c4f719054dc65f0937099af335c3a45423a8461d72875c14921d54ec69d8874e9d671b7475953a98b1e4ea2700ce010eb14f260f293c8a57f075c95f540fa81e1d4a6b8cd710ea9456636e9158a7db4fb43a4539fa73e1d2286dc70321b53046608875c9e4b049c792516389661d4a61bcc57186d3a16742875c9b8b37143aa5057a0ae1d22663c729198d48462c692109807315c6014d1598b23452646cc8d0ea14b462e092d0a11731848454e118eba4a5ca1152478ca2439c3135025a04a230c69392471c2212a48b15247a04a230c6938f451ed226944ea924719f2494c4ca9364a64727546938f451ed2235c6ac905f2646491c67c92532362476c8408f8312913dee2c585d11ef54096969875d204a10f494e8756a04b275429c902527be235c68e8f451ed232142698e7b27c643129efc9d5251232147b48cdf213625742548948990b491c6425025a7c612f4694530393aa494a8edc95d0e9a235c82f91daa3f727544ae8cdf0ea226a48fd930319f2384481252d38ea612cc96987530e5a43164ae8cdf1a52491c4ea8cf924a643149ef91b0a1f7176487d52d3897a1d4a642ccf9218a494a7a8d25319f140968129252a18b269484654299a3a3d128d8c9a51342393a9ffc7511352396c9ff518398f646048c191b09c8706bc72152479e9226947a753d79b0e421a608c72d0cda3042812c9a5136e40926acc8d720be386a6dfc7531be3153497e51fb93521d447a48f4d1e9e396c4cb89a2a5e741247e64bf797ee32a2792c1091e493cc679892f2a0172cbc7af8f29201647ea5ecc2af17b1353e3ab8d4f09661d2aa17c7591f2a06c4a178df104d63b5a759ccf122a61d3475987a722b14e4e3a68ce919aa4e4a6a7cd4f261636fc3a4843d086610dc21d8d591182349c3878cdb0a5a14a425e91c7096633b426093d7248e25242eb9429218a1d3aa14c74d009a175c2bc8cb313aa0eac1d383a906b20d941b482af158e1d6455990d70eaa466ca14906121823e1c93d8f5104d63b5c6098c8517b2310a7a8d27b1a4e3d147b489a51342393c7a48f4f24a63d4415790d714ba42647aa8da9165e1d34815895d16c2235c577874f132a4b4c6998a6720f647dc5698f631e5248d43a6804d17b24e440cc8f9b21563294618906724463bfa91ac751135248d47e48e5b192e2aec70793cd1ca22b3c9bf8bde98873e6c80e4c8598821d343a88c97195232d46428d77083a033c6558c43269a1d4464684931df9435e0eb90d69a9f36fc3a4843709661d2c6a785d719d9353e296870f1b7e1d2421b843b1ab214bc3798fd113aa14a421e8433055e23046938f451ed23d2446b8aef158e336c25e91c7096633b426093d71a9e1d344ae9247129232cc2bc89a506de0dc49d79409205626847a782811c6a430472781e503ce1d5452e8f870aca15749298b611f4a4a447a9909914ce49ec597874f132a1d444d492351f922acc7aa907b192e396c55d8e0f1b5247dc9e68e51159e3d745698f7525822ba47948f791b4e342459a8d191ee1353e296870f1b7e1d2421b843b1ab214bc37989d50a5210f421982af1182349c7a28f691e92235c5778ac719b612f48e384b319da4f5c3a6895d248e25244d2902b13423d3c72792531ea21d3c4ca92d30dfa1bec699875915662cbc8ab8dab2696327c11b8f5521ee2d843aa8a5d1b524184533907b23ee2b4c7b18f291a9e2f649e18751135248d47f48fc91d62396c55d917f1c1e39449bf92c12276447c86e8b331eda2d2c91b8a751e8d353e0f3901d225e3e6c76f875113523fa47e4810901fe29d472d917f279a42647aa8da91eba2a0454b8d4e9b7f36fc1d5875703ca0b146068fd90e9930366df875703ca303476287571b7e0eac66d92a7235641c41578ded19ce31f48d18de89d8b336c6df8c0d0eae4a741d592a70eb21d547628fc0981b30343a5844b089235642e98ce726e631745ee5373894e329a5eec44917b9303622584491ab2174c6738dbf0eae30349b98e7719622f729b9ccb31f812f7686a914f2181339e6df82c50eae0eac6068cdb1f0e339c953933d253a07943ac835b17ba1d542b78fd926e646e43a64ce79f0e36fc1628757181a11242258d5919ce37f46598579217a457c3ac838926e635fc3a54dfd8eae36fc6fe874d0756303486a8cb11f1537f667384491bfa31747e04dfd9b7e0eac60687571bfa11242258d5921aa15e48af92490eb137f6224844b1ab236fc3ab83ab196243542bc915f1bfa1d629b9d3731ced339e6df82c50eae0eac6738754a3470eac8ce91a30eb13f667ec91d69f173e2c1628fd923ad36fe3ab8dbf0e5a19b4606870f19b638dc02684c109661d2c2968c710a52471c6c386f31fa242fc65e82af198a3e9c874941d254e3ccc11b8f9b01f20dac1d4833327523b7c66a8d671c9a) (q (ReplayFast.packedGroup 6 0x13043ab87590e92316c98390649b771d4438b8423202243fa832ccaf20124982624cd7721fd4c763a884d3083a147c98e4d31935248ec6988f3518922522720c4d30e5a130485e52bda6763e527dfc42321ca13cc87f4e9398ea3a4a644c74919123efc95e87511c821d5a95ec4b30e95390679282bf07320d248048e41257a0b7c39690651c893efe644875107321d6415f8f9099131d246448fbf1e4a354480487569f7f12cc3a54c8999123efc15f8dbb200e355474082e7237e3c949fe8756991312cc3a553fd8e92411c9d290091f9a329465793fd1fee50942608c88a0f3299c7ab8da9234241e47ae8ad319d5322614d856f0e0e1b348cd914b18d235049ac8c8924294ff62b786cd0e92487c315858f27fa12cc95f8c6d1a093efe6dd87490eae401c7df86690cce3a0417391b1208e19a479290091f9a32947fb9425195e0a6c6fb919b18d2452a7dfc74b1f7e385a803c72d0cca43326ddc2bf09a61d243ac8237237e0a5c82d80951fee1d5a644cc890d621ab428e856f0e0e134c64685470a9e38246dd90071c653f8e704914aa113102c2e29088a3631b342c7912d194e4afc8d8535f83ca4d7a687d36d232134167ef8e971a0a343c67f4ea39d463f8a976c4b3025a1d2aa1bc1d72391466694b91989ab7376466a84cb1d8534ce6e08d32a00f1c8c86d52e18eae0abc0cc92e0a7871d6403b806f2786364a970cc4317ed363e6c78abaa24b3794a034fc98ea21c5c7e44c578e5a33b462b90bca78f1cb49e34df398ca37ca7c0d2c320f23e04918918d224a4b8262dc65f18da48da69dd1e124cd46ae4d591aaa08734ac70e923ca0f71d540eb822120f531de8049296a4cf3e6c9338ca4a7db4fb48da50c3882a3caa5fccbf90eb14c1e26e873126d534d669a8e5b260d34d691e8d34a74b07941d593a4a30726cc8c15117812a445a8a1ce7517b2329291ad2351ae546ce82493a327ea39d2613c75907120cdc0d98293234642fc0eb8c271a7246cc01882029883310493d51c189824702665cccb1916450a962cda925893b3e8ef8c7f855e407404f8c05018d4eae319941698872f6462150419cde32a49f38e74a82f163c923536199ce45f2650c757249641dc7c08ca09c9b1d741c4928e9acf43a46db4bf7a2a63acc99d8dc302022fda64dc579193645729abd2ff26ad4efe11d82391a7e4efc7de918aa58b4b148054c15982a364a799d30f268143a67ca8e7527453a7e15790d6a1e714246894bf98eaa0a4c0d990bf23462fe48798e9e9de747b47794d35935626cc9f68d34a7df08dc3aa829303660e248f193ef1f25416e37d905aa6670e5415893329dff1d6c38b8d9f0af23bfc65ecefd19aa3aca85fc1b30712304a638cc7d1802031a71bd2d920f1460e8c691831a653fd64d58ff50ea1475e5338be09f17478499a4ef3a67e3bca9f5cadb15ba4eb4132825d27d546ae91e91aa97ff07cc10e8bfea17b1bec8544dfd9eca436a8dccf8f252139de9618be125b2299c53990d714b92f766f780e326993176086834919e54dce88c8cd09943383c97851ffa7da3cba5f0ccf917c13fd64ca8ff523fd4fb64ca923aa3ff34cc8c1918c9e5700cc79591fea20344049f64d998eb63f143638ef91b321b3c6504fc18592462a785d0f9246d42b68568f0aa3471d640d983891dad4bbe2ce92ee98fb1d640d983891e09339e17b82fd19e537b69a9926ea3ef2e2c6a78b88a22f01ec06a80d09c331d440cc8e189a0f341c4618f831292349a95ccac71cae2b3c5738ae325712fde8558bf6a7bb2b9c9bf911b27b945d68ba911708fe3d6283cd2c320f247da8d5c9b31a653b161ca83910ecd48960d98202a4b7496c95b4d0995d22b8c6d38d0924494f864ea874d0e9640ac694923d27c234ca851d119214532663ab8ea106923262606c15d008a3ab27a3d3ff132e4d9277acef50e9d48de65390e70af23eda9e1cc15225537ce6f987489937326c2fe5071a0e20a4c6f44f7194d238927bcc54f24a13a4e6398e929f2f3e5c9604f118eb63afc3e48eb89d3b3a743aa5331869201341579330a7272fb45f7875703ae0abc99450ff9e1243fc9c98f10a2ff45fc3aa8e5d0ead334666887569c6b1d742eb9086a81342cc8f95279886614d493c4e6d9a4e39b44a4507b853641ea8b9ce25256247dc55d91f596824e025f0d1f7216729d453e4ce399c61ef4750527f855e431a6d7c07d009a350c0488dae9c871d5410d8e429c931d5410d81af1c91456e7bb8ae922b649fa98ecf09263a3c1a6fac4a91bea42ca5f1c75717c62f8480e93fa991f0f7c6474cdd98823372693cd27249a47d48b98f3a97bf12f43a953139f2a4c4c6544d6b9bba35aa679ccf30e9934ce4ca874f231a34cc72d89ab247530ce0eb8756987730ec6198ebea447075c3ab50678eb206cc1c4939c9dd31a747d78d4d08263ba291ac393072e41fa83dc02f1f7139ee5698f631e524dfc567938122762d445a992270d56447c9e68ae2990b493470e8d1ca44f34649135269a4d21d229efc6290c4d476e91d8e1d1a613ba63ac87071dd1313e6178c4ea36331a489f4f559a5e423266eccdd187e3b527ebc56f0c563b8a84fc291244146ce8d98c27213d4b4e4d99306a04b409439992d29a3b347492691f522e64b1a969d2d30eba4a743ab519f8eb215bc383919f1fad) (ReplayFast.packedGroup 6 0x2f649c890eb253e3b9275ac3331d6947a68f4847922e946ce0268349279e46cc709526d88a2113c6e253c58982350480f4be5a23236848fe4c738e920f646394d559ada35528d6d1ad19513f0e3a5815b031e3f0a786d0951e19395697892b0a1b71c9486d518389a615347cf4d079a0e34a2821cf4512ca4c6479a904323053de63938f789be7463479a8da11df64992631c7490866318c6f94e438e961d5419b8e431e5a00cc6068d391d7602c47dc531384564c4a8c4c2d905ae462268fcd1f23b542ce85992ae9cf31d243a5875500660cdc73c81d7053639525f6cbed17d62f943a4809527893bee476848111d53c7e9b593789bb30b947964ca193521d4483b924b19424bc46318dd89cbf08847135075a0ea0eb472f4c6783ba4832630c53718c2319c78f4c0d9a723034654520d80660cdc0d4920c9aab472c7c5c47501a53bce2038ef298e7120482b504da03a4132789d2a51d8633a466a8eed09ea3c4a612c67919d93b2e3a587490eaa0a6c0198c331d9539e63a58749053600cc19b8e791f9a3092927cff921fd422e4e0908b137d2fbe5f78bed19a13f2e62f8c6122fd3e166328c6722fd4dae5f28be719a142c60538fc2a60f4c1c9e3c75d09ba4f1a9f6d3ed14d14c6698c8d269faf3f5c3aa4d6fa47a27549674e2594ba4adc71292ae98533f249a98cd8a60f4c1c259874a9db31d648b490051f2a01cc1318ed8a60f1d243ab9307185205c40b78c811ade4c1c614816f02e21d5c858916f0e921ccc8048d511f4a32cc676936b1c9a3e126b7c7570e9235bc8ec87589adf1d5c3aa874921624c1c614816f02e235bc8048d510f5a485c3aa83371f96493a614cc290eae1d246398759012a4a9a639c75118e615348588fb51f161d54260930722de331c6aa8f8f0e2e10948dc8fc91df6466c9368cc31f6631a42da851b1fc530a63ab93a51f161d5439990db18e61d4485884470cbe163c2a684c1185231b47e286db084a491c3149382a1b718c486d4dd9a23249aa639c757274a3e2c3aa86cd21621d4426087570cbe1d2463993070ea21d247c58755216213043ab865f22de37643998fdf20da1d6438b8c5b195e11247df9249183630b2639c2af012a46743ac87070ade31cc38b906518de31a426392412296340436d8637284a387c1228657241e3ba46858d22a113111ca014f8b8ea21d5c8588749253a46fc7c58758a1634c1c3a4875b0eae40248588171211142c685887570e92388c3ac8095254d388e3a48095260e42c43a48757254e388c3a891f322de15347c78e92a0b334bc82c940a9d271d542b786cd18da13046768df71a82466c8898fdd1d2615cc6558c8d991a4852711c75721624a743a451f38ea2396c4d490b10e921d5c804875b14ea4c1c4618f4511ae35645f18095253a321487892a714ba27546979059132a299c5588f51281633e45f08a7d213247cc3a48095254e1d6494e87550d9a2ac44ea8a5d20be235c577902b118631b426384b312ba25249418e23157a2b547b1915b0e9202549538759253a1d542b78371275e5094682515b9716456c9d28b60a5732b1c5f08abb15a64ae480c52618df6361c98650b18eb64c1c3a490b10ea205c49308756a1634c1c39990b1088e1d6c3ab83491a0645bc3a4854d1f3e40d46ec84c71ffa1d5c3a48759052e08dc3ad8349055e02548c89375037630bc7508c3d07123b5a801d13b1716400a858d0b10ea21d6c26393910ead42c63ad8757069242c43aa858f0d9a340c3ac930722de31b426384b3025a2fec9c883f319de4d7c66d844922f614a46fb85651d2633fc6e28f890c363edc84e8c911ff2369466a8d5b1e220c3c9bb535f94ea42c452e93070966507c5338a7d11861d247a28d5911ae32146978e5b20b2502c6818ab323ae1d5c3ad84c7272226a41a48dd9025a3ff44a4895d1e923d3c7a990991b52417c3ac8733205645bc82d8b8b052e08dc04a935f055e2d844ea89952436388c55d8ad51eee3d8c6878be92462339479e8d089a1f1d249528d0f26e942c668187590eae46fc3a44d039a061d6c983874921623334333912d19d942c63a8817124c21d5a681c755243e3f7e3aa858f0d9a44fc634862b1fbe340c1f98cef096633fa930d00921133e646c18fa4a74330149d04ccd8eb61d5c1a4912d03ae45ac84e8ccca60f1d24983875521124a743ab4c8992923e0e7c1895c98eb35dca094f8ba25a44ca844d089260e3e2c63a8c89225a44ca7c5c7490eaa1d5c3a88f9b1f1531d63ad8c750ea21d5c263939098eb1d24983875519121d6c8968c7498a748f46958f3512923e0c4ae4c758b7e1d5c8f082af266a33d4658909d229e444c6765133a21644ca844c4b30e95322664484b30e9532263a493070eb21d5c8ecc75500660a8c0d991e30f7247628dfc237257d4c1e98391bf0ade1d5c366874918e646fc644875b260e1d5c3a48c6d211131ce6398c75253a0abc04a8e931dc243dc7384d5587d246e2691d2151a454226157919d09824196383865f20ca4a447d79089242a3532832cd411fba0abc8ce5307a37e32243a48c6d0eb61304259874b0eae4c1c94890651f0946fe8df87491aaa1d64644875b0eae4a9c04c900918a649847cd84dd0df61cb465290b11966176467651bfa4161d2a629c75109a613049308c5718a639026aacc890eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c9e389d525e238947af92b70982130c6a087e90f7a43dc8038b8b09a61d542b786cd0e0e2d844ca904f25062af456a8cbb227e44b47eb862b19da4d1c63c8fed259132ee577919d17e947767fe8ea123ba40fa97dc7550ade1b343838fe11fda4bec98b904f19754bee8279020a1c31d6c87083491d7a040c68852d994ce4a9c5588aef257140963ad8757204a32fc25e9390a85b32fc9e38d831f363f329cbc4c31bee1d6c80f8def272d43ae04a90eaa04b02543a89025285a32fc96c84472306153409684250eae013432881d700660a6c3ad834925f63b349c5930704e650ac7fe9328a5b31d5c94e93c6a04b4f243a88e5b285a1d5c0eb8e5d204a1d6c1a48cbf11863d1472b902b278e235c6ac905f253a49342df912d1a5e4ffc25989d518a6252492992cf22ae2b1c53a916b25b2427497a8f5d132a34c48da8a6920ee42cc569925d0b1e444c676525d94ea4f243a8905f27ae401c5c58e5b1352395c65f902b16c2297c92e8abd159e342479c84bd12b94cd69e493c7253a44b42df81d70eb60d2465f9009266a32c48a7916b213a444c676542d8eae3e34399942ca1033d146ac924d20be235c6298e5b13aa4634699908119124caa7dbcda91ebd4c560949184a62340ac91e89d5259d4f269e38cbf0eb61d649e487572622384c80493869c2732fc04a8df1097a43e4269843d06924f1c157804d272237b47098c031bee1d54319858f21f2134c21e84c121ce329ca0093151b8a3edc1ec85f9249d4c463ad8757069232fc80493c70eb208dc14b9311285644e49e48757088e01343999035197e460c9e3875b069240243ac8237052e02541578bed23224de45f181bb185e326461f8c3d1e223b4c084936ea6231d446c184bd238e06649885139a2724f1c9e487571fbe3eec6ed875b17c601341a48cbf20121d6486591c7197d432e7fe93169bb7013415780950eb60d243ac823703764cec6178ea104fa30fc1128227187a38b46ed90cb07220e1c9104fdf812a32fc3ab90090eb64f1c5f18fdf21d6450a7efc75b17c629d44618f451e9232fc8158d59249a34bc7a793c927ae4f1c3ab9009270e134c82d8b8b1cb61d645f6804d20be235c1a4873315662d844d493ff1fbe1d5452e858f1bfe3d4c259895d025a252479b8bef1ffa34ac7ab92d3136636a48d08f2f2586299c53e924b15762b547b193171e7a3ddc4ca89d5250543ae16790eaa62f2fb414b8f951a8642dc9b88ca49e7b29d482f8ab320562fa46728d09132a275479e4fdf997e4f1c3ab875917da013415780950eb6075c8df93291afa0e9c1d48103043e0874910839106360afc6885175a7d233b29e4c095279219949e38759046e1d6c65f8757201245d49e387590eae4a9c7ef93c90cd2199c7dd8cbf0ea24c5c8b684c32512460c81a8df7195e0ea41d39009052e1d6c8248ca502123b7c1ae93a6a62f1d4426993c70eb21d5c3ad83491fbe4f243348667046e4c5c29c9095185a33b40848caf280d4e9e9d38d10a62f4f5c9e387590eae275482f8cbf2056235c4618fdf0ea23dcc6ac924d18a64b3c69793ff25a63a7c52e8ab31cb626a47a48f4d1a4a42646d491d7279219945c58aef16c24c5c8da84b31292265468f4d399872501a7efcfdf0ead360e3ad82cd1b053b661058ed91b993abe19b8f2d1d5e34e2930c75b07320d2480482371f3643f48ba82bf1c024d041b5900ca44b0cdc91253c98eae3f7c3ad8cbf20122bbc9eb93c70eb208dc559902b16c202549c68e9f270e12cc9e48a5d1cb625249b5895d218a4e444ea8f731a5e47e44d484c127fe48f42619253259e498484c91d7171636a498b91b5132a48ea7efd3c70eb208dc14b8f8d012a3fda9b5c9491a523474693854b26d6235a8fcd2c723f23cea9b5d2fd11854c3698684c12583130c6c350b7824e042485b4cbf89661d2a7becf7d197d509639385551dd938068048f1ea7af1d5c90593d70e953f7630584131fba38042e39424a62f2acc53a907715762b549bf8f63262e4b04909936b1fbe2b1c5674e2d872a06747164d398eb20a8c0d982031a7241fc0398edca0e727549674ec39d86357466a8ce920e54e1e026875103321d6c9c38751021a35229c3d3870ea21d6c78f810d07320d24093816f1d453c7e3ad8f991b063292606c07b1a8630325f7cbef1e3d2fd63ac8ab11576463a83ec75120fa2fd40258fa498b744b4899506da44e447c9608fdf26d6484a7efd2c115c6484c7e593aca7af4e949e34c3b8ea21cb43618e35210e17646764d65a12243ec635528183ae4a028d6c7550e960cdc72491ac99ef3e3c39984c119ed4b4e3a889a91cb64b4a7f8c4371fe14c463a88399021a3e949888d6517ea3e646008c3aa82b130c26084bd025a50ec3a892610e5a137487d8c6b226243a4a0a93d6a70707840f39142a33346643ae4c6d92ba4a0c94689bf1382422c909852722fd3f8e1a4812d269d31760258c5c98d3130c35e924699873e3c2608cf6a663384c0eb82af0eb24cc420a8707240a43a466d843b1b16130484a8d412025384e14982370a72075c87182af06924cc49c78e13185a04340848751264e43e48744e13a6161ccc64f50e99cfe0d24026853924de30b4674812d19da04246db8cb321d14fc61d4839727e145d63ae90491f4a4d0a875c75b06920abc9c28d83021a) (q (ReplayFast.packedGroup 6 0x1d549709240a53712f40cc8095009a0abc06582970066075c94d8e9d1a8604b461a529b83322fdc9204c5b833208dc892938d024e041c8ac93e4a17b137485e532ba6561d4426093c718b61d5c94d8e6498b74cac81287510eae316c02693d7204a478c65f93c7253a1d5492091530db61d54968875109821c5c269812d098633b498e8d410816108c66c90ff0a42146c70490a722814a6e896914e9ccb43dc94e87550b26466c6a0840b1cca4a6c8d4532b8ea2130465f875926564b6c7da8733088e163c310914f23061d548358033012a34f27dac75925b61d5c87b93c7046e4e3296dd32b204a4f5c3ac84c1278e478c96d83ad1f6a1d4426184d3084a15347d98cc70ca2111c8449247253214ec279935d202233b464e91969f6b025455988c31e8a32fc815902526564a2c4ae8965249a34bc9ff93c70eb24b6c4ea9253075a47ec3a893d3129247e491e92cf22ae36a426987570e2e321c7da917f1cb626a4157929d27da39dc3aa8e41236a265491d51978af2465a96dd02527ae1d5c65f804d25b5478e32f86c90db2490a995d3c70eb208dc65f932b21ee4ea48f1532b91863d1465f902b1ab2493469793ff0eb2417c46b8ab30ea2396c4d48757264612f425989d518a625744a49253259e4bc499593ed22ae33e4a048be123b239069eb90250cbe4f1c65f8759009a4b6c1d684bd055e2fb404a829715661d44260871716c23ffc53a907722a604b42618a7d15764c747208ad524d62e2c7b193dd1f2e09f491b933b08464ddc7614f9794ea0ea41d383ad009a0abc804875917da025411b8ab315de4a749c6913b14ba078466992131f2e447c9138b3f1ffa3c04a179317216e2fa469c52db812a4f1c11b82970ea21304269865f254e4b6c8df873327ca1d547e291530db63dec86d84c321aa33b48738dbb0c964f7a812ccbf0eb6409425e93910ead4f263998cc2a04b40949e4875b197e4f1c3a884d31c260eb43e092890eae4cc43aa856f233e300c9d484c10eaa18fc3838fe11a3635046a68e0a9c271d447098755266a1d5a709d025012a1d6c9e3919f0eae384c9535025a7921d6c65f93d7278e1d5c8048349204a1d5479b810d1b063e948758f8f23321f04a1693c524b146669e393c90eb61d5c1a490250eaa3cdc65f90eb1f1e04341cc91990cca170c80f8ced057e42d29e2c4c1098635043ad8399098633b49dd86bb278a4e5c85a900d1f3146669e3875b0eae3cdc65f90091b063e941cc9198a1d7360c804875b21d6450a79bd3c9204a1d542b786cd0e0e1d442698f371f1e15347f684c31bee32349ac84c123354d662608d4126b13cde79b93d727921d448038b8b11863d147a48e5b13523d34269902514ba1d6c3ab83491cae32fc81593c716c2235c6ac905f012a0abc026924d1a5e4ffc7a98d63075a0e9c1d489d518a6494c967909914ce33e4a048fed052e09bc5588aef23ae3d7c53a8d7d14fa2b1c5698bf524962a2c7e58f85221e3fe41c882bf061a4c3c75e8d11019633547784feda78e358c3e08757009a0abc79b875109a64f2481287550ade1b343ad8349197e402438391a90b7e18ac2c78fed1afa2f8c77192451bd632e47f292fa9ac71d5c15780951e6e1d4426993c9204a1d542b786cd197e4024383875b278e358c738905d1c961d5c15793c9204a1d5479b804d0ea21d6c1a485bf225a3a3c84e84c109864d1a725ce4b234a39846a88de9248a32c4205919a9cc3025415787551ce2358c2b7834920121c1c72591a51aa237a46588e61197238148b591510376351282ec095055e1d547388d630ade1b3482e82850b8e163c922904f20413cde9eb93c90ea2401c5c588c31e8a3d2472d89a91e9a134c81287550d9a29743ad8757069232fc81593c716c243dc3de812d0966130425e84c30fd225244ae8d291a823cec697923d27fe4b4c7a98f371f1e487c2a68df7268e2bbc53a8c8d213a3f741d387c1075209ec4ea8fc31cce3fcc02691dc9f87230c7a28f490ea2396c4d48f4d14ba34a469793ff1ea640ac4a4895d1e7648f4969909914ea46849678a6728121d546468fc314ea29f438390f70eaa1b342b79359213a07843a8875b0692402472b804d1ffa4b9c97d924b21663d7c8ff875b06921ef40268ea103c240242f09317185e33741138c3d1e224ad412c810926b640728ffcab115762b545fa4fdd94ba26a44d9895d1e761d4472d8755012a2bbc72b902b254e2ac47ee917f158e47fc83c4f3791863d147a487511cb626a47a6902514ba4f5c25984bd1a5234bc9ff8f53197e40ac4a4895d1e7648f4969909913664f243f4812d0eae401c5c58e5716c2235c82f8f371e5e299c67c9409197609f44ea8aef25e2389495b8f5f227e1d6c1a4905f12ba230c8158bed17de265467d8abd15aa463a89fcab115762b545fa4cbb91863d147a487511cb626a47a6902514ba4f5c25984bd1a5234bc9ff8f53197e40ac4a4895d1e7648f496990991366235c82f8f371e5e299c67c9409012a1d5c3de90f72792401c5c587550d9a395c9e38b6113aa4bc471292b71ebe32ec52e8a671cce44fc577919d15624ae265dccbb04da4b6265dd3c91cae230c7a28f490ea2396c4d48f4d204a29749eb84b3097a34a469793ff1ea632fc815894912ba3cec91e92d3213226cc46b905f1e6e3cbc5338cf92812) (ReplayFast.packedGroup 6 0x44928c4c1b1231141b6812875720da4e34259874b2012419c52e93a9274a2d844a4909b205627545598aef165e1d444d4928b1cf61d643ab902520da4e34259875127524a2c3a584d30a9a10947d98523251240241a49049279e3c7498b4e7b9cf61d44269854d084a3ecc95484c3171647dc33694029cf7396c9b5895d23f62cfc69791f927fe48f492992cf2132475c5338da91cf62aec95b874b205646d44ca923aa0cf1d6411b8c2720ce44ba73dd38116a22d4c1958e7aa8074f2c27a9402a7531d5c3ac84b30e9640241c482370eb60afc1a4904927520e647cd8fa51c8a3e4470092f324c24e740ae812d28214ea63ab90250eb241b49c684b30e961d6c9e790490ea24a2409684bd21970d24804804d21954e363ab8759046e02549c693a9188612cc3a553a98eb208dc3ab82af012a275446b94291e924a7452e933d16c201349d4906d15661d444d48e5b09a63d346928cbf0e2e12cc3a5894926d640ac69793ff24a642646d48c531cfe300c4ae92c7247a4b3c8eb8f630eae1d6404a92a70ea2314c73f8237197e12cc3a59025055e43441d49001253a0e2415f834917ba1cb433684dd216e12f49c88751242e1d6426e85391a9e49c487d8ce9025a130462b91b2a16f37e46e485d91e452f769e78bdd1f2a33a485b926f283a04b422a8457273a4de47c38e2704663b825eed0490eba4f3c1c482370692013415793a3018e032c67991b31f2a2f74081929f23fa301407180e11ae63ad47624f63967e13047b18b8b23ee19b484990fb1b0e44147bc8ded1f8a3c8c64d8d9c9ec71d2c81587511cb626a47b191b5132a48ea629cab30eae4a7452e8759012a4a9c4ea87511cb6235ca148f4913523d34692906d046e4ea499e8cbf09664dac69793ff24a642646d4874b2056252438b84d3204a0abc86883a916c240049c6804d20be0e244618c53259e475c9bb8b3f025a130425e84c312ba4bc47b18b8b23ee19b41b293cb1e26454c1038d891c4e377c796935518725072789d0d1012a50bc7898c2f188331048694f6394ea29745338ab315de41dc55d8ad51ec62b1c9bf53778e9608dc9c681e703c201341a493cf025a12f48654cbf8ea2134c8128759046e1d5c15790d1253a4ea48368389165e1d6c15f8349197e4f3c9bb8e7f1f2a42dca0e8caf273a43a47c3845508ae3b8474b8ddf1bba40fc9e05377a0561d6c6c882bf253a29743ac8095254e27543a88e5b11ae50a47a489a91e9a34941d48237267a2d84157900120be0a5c5598aef11862fb49bb8d5914ea4c646978c5327fe4b4c967909923ae299c6d48a7d23ea1d6c5448a8b19a2443c98780fb0206311a8fad24b157647d45c5836b06be3c948708cc2a07f40fc71350d1812a1d6406a80732256303c8424cc3a6e2507265fc4b30e9539ee5638e7a9cd32b8c86e911f16922ccc5ac90371cd139960d58fa49acb300c6b2506d9f1a1d6404a92a70ead4096812906d1cca32fc3998757198648148994cc38ea2330c157804d033243446bb8cfd226532fe9e38cbf0eaa4a743ab520d8eaa3e6c9068ca4997f4f1c65f8d0d204a41b48cf8c5b0ead3436732906d204a1d4426092051a1a1d5c94e93c69a1b1d54366919b1a1a506a732d06d197e1d6414b87571cca43dc63e858f0b2e16643aa9083006604b474e93d70ea212f40cc9175282630d460653d7898243e48a74c7d8eae4f1c3ac82371cca43dc9c64e658eae41b4812865f1cca1d5426084c318fa4f5c7bd923708661ccc26093aaa46f48dc8738f0b21063f9c3a8819918e94f5e04a9025197e1d5c9e38759254e316c9eb93c7075241b4732902525361d542608c7d197e04b49209153097a1d5c3ac8237052e1d4438b82af009a1d4494492511bda33a476180cb254a056c0af80ad189d31f622a84571b8a4252732d3c70eb208dc14b906d1cca02a463e4e658eae075c65f929b27ae40943ac906d1cca476421e865f248218cc26084c318d23c2c5fb87509ccb1d5c94e93c6a5371d5c9e38759046e0a5c7c68733012a3fda836d06d204a4a6c3ab8e65242e43dc9e38cbf26564f546288e9a9ccb163c2608e649c37386c9264e659cca4f1a836ccbf0eb21d5c8ec93c725361d6411b93a8a6ff297455992b715762b3c9bf913b19a641b294dc09527ae409425987572536485c9958cbf278e429474d4bf783320abc0268bf69d371d540eb8033053631dc66283371d8e1d540eb803305363a6c804920d284e3b2c16d8fa5031e48d2852d2410982130c8dc8199055e01347598bf7020e4e0a628c7551f3648347e6529b997e4cac812875925361d5c8048c5123b24f1c7bd84c319da420c8528caf1f36381c6524c51997e1d5c81293d7278e4cac6288755248212cc096911d278e32fc99590250dba4eec09691531db1447604c90090eb208dc14b8f9b071244bc7e6901d1dce06ac88e8c131e0a3e548584ed98eb24a9c1d483a7201208dc14b8f9b07123b6461c8dd927393b66897901d194a3b9c1448fa105523b62628d3c7197e4cac8128c510966435c3ab81d70eb24024260812d098642f48f183a707523aba8f1c099046e3932628d0d701321d5c65f93c726561d6480482371f1a1cb472650d7a78e32fc3ac8757254e435c62883a70966075c0968eaf80663aba94dc75927ae4f1c65f932b204a02543ab804d2536))) (q (ReplayFast.packedGroup 6 0x13046a085fc9e1b2ac46d48f5d1e523dac8378b591692437489d8ae715a6475c9678995133d4a9e04a8ac723d629743aa90250eb6364415f8b411cd241cc3a88e5b135241b472b8aef165e1d5c9d29009254e2d845588f0d20e61d442a6906d1f8e4bf48f5875722aa41cc3a884d30a9a321c73490251186448c69384b31291448e7a28fe922fe4a9c55893a516c22b1c52e906d1cae2bbc53a91229e1b4c3c7868d511e4a0dc44ea8df11ee626545c588c31e923da47a693ff1a4a494c8e9909918c236a4973900b258629d48d04f0da54e2ac483987510a9a41b47868f1925fa230a78cc7511cb626a47a28f491e9a40943ad82bf261e39a49d28b6123d629743aa8d91168241b472b8aef165e2e2c78c89951ed24ffc7a991d318c24b9c53a8f571b52402c9619303234130967c7872d184a4332786cfc70ea1474e7a28949283e349c82c91d29f8f3e3c3968fc72199448e5c587511cb626a47a48f4d1a5e4ffc7a98f571b52402c96191a125a626544cf51eba53a1d5a734c4b30e9541ce8398755253a1d5a813ce29166636cc81b9026a0e702548369073033239a49088757055e013406591eb2246105431f80b31e1a310c63b91a89e1b1d2c68a8f0ca24740948398199012a1d5c891927f247e2b1c02682af01964a7452e8bd927e241b473492171716235ca148e5715de2cbc4618d59190a4ba48158cc518863e6c63b93a520123e9c89291a916c2499c55880af01624f9c6a18f95202e040407d8a7527f62cfc4ca8eab11ae50a47a48d2f1e9e27546928d5926ca494c84c91a11b523d747948f6b20de2d645a490dd22762b9c56991d71f0242044d54eab9d560ccc95593951d6d4ba6259874a9cd341cc0cc80950eb60afc1cc875724fe448c7995073a0da1d4483992111cd248146764e699cd22cfc4d488d728523d243a88e5b1e9a4ba452e84b31292347469793ff1ea632043ab89d524a642649c6902b258e4b3c5338cf9281240949d28b6120da41cc90b8b8b1cae2bbc5978d65256e38947af8f29244e40945978aef1352235ca148f490ea2396c7a692e914ba12cc4a48d1d1a5e4ffc7a98c810eae2754929909920564b1c9678a6719f250248368e5720e635947128f5f1e5239a459f8ebd07524e945b082af198a485c5c5809517da380c7b5906f16b22d2486e913b15ce2b1c569522795622aec56a8ae72276489c88f8ae3158e2b3a701c04d16a22d4c701923f064e3e349104e69a0da41cc90887511cd248146764e69a04a2cbc57789a911ae50a47a487511cb63d349748a5d0966252468e8d2f27fe3d4c640875713aa494c84c902b258e4b3c5338cf9281241b472b9073242e39a47af8f29274a2d845c58d65256e4ddc5588abb15aa2b9c89d90dd20ea2ccc88f8ae3158e2b3a75ed025165e2bbc04a8757254e2ac44d488d728523d243a88e5b1e9a4ba452e84b31292347469793ff1ea632044ea9253213236a48368e5720564b1c96791d71ebe3ca45339073242e359404a92a715624e945b08b8b15de2cbc95b8abb15aa2b9c89d90dd20ea2ccc88f8ae3158e2b3a6b2c9d50ea2396c4d491b5132a3c5a640c4b30e9541ce9748a5d271a26a446b94291e921d4472d8f4d20da395c5779025165e1d6c5a08d9120e60eac5b089d51a4a12cc3a5894926d640ac69793ff24a6426496392cf14ce1d5c67c9409190240243ad8349009a0abc1d483a7057e0254866836b06be3594792930f1d7a44ac06581971aea344478a92e5037a45c47644c81971639a47af8f291ed641bc5ac8b4921ba44ec5738ac715a53e361158e269cd329745338cf9205627543a88e5b1352235c71291b5132a3c5a963d2c7247941ce259874b20e64e943ab507396c2409425992e9271a02548368e5715de2cbc3ab92a7156226545638b410eb636444d488d728523d243a88e5b1e9a29744a48d1d1a5e4ffc7a989d524a642646d48f5d1e523dac3a5902b133e3c5c83991b514ce475c95b8ad315762b9c567913b1cd13cce3ad83491e654ba694e87569e2f48ec963d2c71cfe25729c6c9a911ae50a47a487511cb63d3482f906d1cae2bbc8128b2f0e5a2e2c9c68ab11e2e4ba452e875724161d2c4a493a5201234745b08d2f27fe3d4c7c68d51158e32c44ea8c8124a6230c8d39099262236a453391d71eba2b4c7948ae72276437483a8b33223e2b8c5678abb256e46d44ca8d1e9f1b4ba490587570e964e945b082af1e2e4e34558872d17163e3404a906d1cae2bbc7fb89d5132a2b1c8128b2f1352235ca148f490ea2396c7a68a5d1292347469793ff1ea6494c84c8da91eba3ca43a5902b20be267c8398a6723ae2b4c573913b21ba41d4599911f15c62b3c55d92b7236a347c91d88c3258e02cc4ae8ea9225530a63a8871718513206601941aa5d34a743ab4f179e2e090c3ad82bf1f1a02543ab82af009a38b41a492e9198a3204792810906c23fac78a8d11061a5014910909f232a08147138ed5181e37ba974d20b0e953c5e812875b057e3e343968f17012a4ba49c68ab1171626a446b94291e921d4472d8f4d20da395c57789d520ce33149d48a5d1a4a1d5c157804d267a38b49108b61132a44547b493ff158e494c53a921925894ea694e8756a0cf482c3a5538d9f1a02549538756a0db41b43aa929d0ead41b63ab875909661d2c83682371f36) (q (ReplayFast.packedGroup 6 0x42147648f05194a0d3485082dd01fe3132620c759036231025f5c4b30e961d64836875b17d6111c98b8fbb057e1f14161875d0e66174c26e8e85210e455408687570692476475f8dd103760a5c80492f3269e32a47ca8e8b01f60b5c0968ea6a62f12cc3a58757262e1d6c6fc9390a5e71d649798d3f18294c5e83687330eb22fac2598757262e174c14b84dd0eb60d242238751210e1c4c2a6842525ee08dc8f78bfd25c642746c99014a62f1d5c98b87510eba1d6c1cc90fd09661d2c3ac83491bf23f8c9a08297201208dc732531797d61d5c836854d009a1ccc81a84b30e9640943ac875b0eba4f3c1a4940f1bf23ff48249009262d305660a8758a10f13743a887130a9a109484391471e1213ec2618fd2a5ef41b4223874b230640d497b4c1580e630547644beb8eb612cc3a5906d17d63eec15f87c505860b043ae90df0e5a174c8438e850ea24554086875706924dec75f81bb1f2a3b94094914297d70254259874b0eae2fac3ad834921d60abc06b815d009a431c89587511aee471c25e87131d852fae259874b0eae43ac3ad906d17d610f4a0a4beb812a1d6414b875721d6137483685d30e621d6c259874b0eb240945f58f3322aa3ec46c08f7e97d72fac9ed4f7f809a1d6c1a48f7f097a3ff26c0cd810f3e04cc09a939f1c8e37bc0389399253d43ae259874b0eba1d5c875875b069245bc269931b0ea24e1c3c6810d073204a48478e3e9a5734ac96789a90ea241dc92592f11f963e144ae8ff91fca152c8bf92e71b4a3fa418891cea1d741b43ab804d0eb60d24259874b204a1d643ae93cf209208dc6629009012a0abc99990eb270e434478e80d7019633a48e384bd24ea432a78ec04d0eb60d249e783891e664f04654915507220ccc78e90a10a4631248954f839f0640e47148f411c5e363270ece1d28193fbe5978acf1e9a44ec7f791b716663dbc8908e2115ba34b4876c6151d633d0475890eca53b3d046c64e658eb21d741c493431cca304a992d2f123ae299c95b8abb1e2d4fae9f58cb526494e067109380a5033d046964f179ec22b3c7948f4d277d45ce68e8e1d1c354efe7b5913b245149365998fee9b271d6403982671b25400e7ae900f1e52400a9c0d3811a5930ee8768f40a12f437491451af96b236349c0ce291e813fbe5978f83207238a47a08d2d1c5f36cc8bbcf6f21ba364459f4f51a24238a459990389edb2ccc7c1532595b62b74672826504ba4c926d3cae31b4d346668c8b4aa1bb43747b64f83a1ba2d2a7a6cad515d13d865698f609e933d247a64f4f9e923d3a710cb8b1c413d0e5c58f429e832e2c7a04ce19ada338277fc6671dfd41f61a4907c9fc73f8c3a6504b886a4eaa781cf03194d3b0e6e68ec2a3831fa48e04c9389821d4a7f8c4db1fe147e68fc8752a84b50943a94f7389661d4a7bccf790ea542fe85f8758a7e7066c9f9505b89ae416a999c3a926653fd67fa874ea6d74dac3a94dc989821d4a6fcc4bd0ea549e693c8752a2c712f43a94e379c6e1d5a695cd271a5541b6836875d09ba1cb48b1866d1bf237242ec8ceca69f1d2c8e384bd269d458e3ab91631ee612f43ad93910e953a2e3ac8fbb1f7a3a2c11c939ca2931d742e1875b0eba1cb48a48c4b22aa3cca7b9d06d0eba1cb426e8f730cda37e46e485d919d93dce83687511ee61d7438984dd16c2324c8254f73a0da1d4489a8ab313aa3dcc7c1875d22c64dac69793ff24a63d4438984dd084a15347848995133e4b3c8ab8da90e5a130c8bb8e2f204a1d6c3ab8d9116823fbc8bf8759052e2e245778b2f14ea38dc9c08abb249629f453391af14b945de89a87590eba1c4c39684dd047645dc8a3909709f63f4a7c1d06d0eba1cb426e8f830cda37e46e485d919d93e0e3ab906d0eba3e0c2598949187640945978aef13aa235ca14906d0eba1cb43a8902b249a34bc9ff9253258e4b3c89a8ab30eb202543ad82af20124efc52e8f5122ae36a45338cf91b22396c4d48b8916c245cc8da89951e2d4efe0d98337277e4a027c1c4b30e954936926936b1f062592836d06d0eaa4a743ab506da0da41cc9538f8f242233b2953d2a70eb6043415f83991fd641cc83687571a22360c8bc8349270a0c3484e91630e9633147cd8c77201238047e68fa5201a3ccc7ca8045005a41ec70883a921ea3ab41158fa9238e423a708c74b057e3e3c708902319d946e63ad810d1a220c341a48feb043a08847d48e3e9a0f1c8c9a252a7a0e64a9c83680950ea21d5c38b84d32552109468387c1098646e46a0921d0eaa357c14d93d29a0f1d5c7c78d070536075c15782849a0f1d549088ceca7a7075c7938288a54f02543a892a71ee62754269907327a60eb46838f5123d6297469793ff24a642648368c2517160eac5b08ac7204a1d6c6c88b411cae2bbc597906f219240943ad82bf20e61d4495383ad0eae4c3c734900906924a2482493cf097a4c5a837cab11b523d747948f6b20de2d645a490dd22762b9c56991d7259e26544cf50c98ea24a9c7b989d509a641cc9e983ad1a0e3d448f58a5d1a5e4ffc929909920da30945c5928907562d842618ac7204a1d6c6c88b411cd210942a68e5715de2cbc8aa90c91a8e0d7464385231e4a3c743ab834920123c341d487c10eb60afc662829720924f3c652937100e23b4460590f519523ae465a909d1a9a) (ReplayFast.packedGroup 6 0x43745998e211a3246ba8c0cb2f15762b3c96e924d236e369c7b78f751c42484c69691b51e8248ec71491811b614dee5978e571ebe4acc9bd4e1d9c3a349a8edcb611c514a4e1c492929877388461d50a3a476428c8ed4f439e864a026f2c6c30d7e3be261dcd8d24c630ea926cb2f249941b68368de5235a35848d6875724164e943a54d618d8635827c1cb2f1f0546b66f2906d235a487c3aa903519ee319c625935124463e6c6288757201231dc6528fa5201a3dcc9768e429897379483691ad243e1d5467b8033206a0a6c2df875b189641ec8b784dd09a61d74662839918663ee48dc8756a0f73dcc6f2906d0b7e1d6c62591ad243e1d5467b8c67206a3e3c22387330eae41ec80483491cf2379483693c9235939e68e384c31cf24a148a8918307323e947d68e3e99ef12cc3a550359bca41b48d6921f0eaa111c399875109a612cc2a690350e9633dc7cf8c671cf21d5a9bdcf292276425a8d6c757235a03548368733012a4e8c157937b19d244ac3a8940f181212cc3a58ec905361d546c19025165e379472b906d0e6646b43ab809526f61d449d18ce9281e12cc3a58bed1562275446b942920be230c8b98d2f27fe494c99180d5055e44ac6048ec91292469c98891571b520a6c52e91d71ebe2b1c8078f6714ce40ac89684c3226231ec5b0909725ba2b3c55d92b7236a26546985097965e1d6c5a08d91212d46b683687331bca16fc8d6913526121d443ab927f229146b68d6906d1bca2fac8708757033202546218bd92012504c9068d77242233f467651ad97d643843ab8d830eaa41ec0eb8033240604b48d64d838ea23794836912d242233b2870cbeb20da37942df875b189643840cc810d07321d5c1a48d8321fa4e149a08daf253e423a870c75b0eae0d246f2906d0ea244b426985bf18962fac3998cc5012a2f8c80482af266643840cb84c3226234745f38be9005a389c06b822f262644ac8ea8ffb1d8a3c6c9d08d109a3b379472b88d7285212cc4a48d1d1a5e4ffc7a78e5f14ba3d4c8128beb20da16fc3ad8c4b0ea2134c3ab809521c22754929909914ea4684399905f20564b1c9678a67281229f43aa8ce924ea230c69592af1ebe44b4261913106924ccc1578cc51b222d045b08b2f1e3a2b1c5589228a1c31d6c1a49333055e013466287512826032c6bb80d701b2036c870915507223b1487f91690666148c66093049cbf3794812906d0b7e1d6c6258beb0eae397c7998d6b06a60d5495f4d6b866e35aa914cabb201e2b3c7b39228a4ff025493f4beb89661d2a6f2c75920da37945f5935109661d2c3ab91d9046e462460982c9058e0a5c7e68c150c6610cc39984c11806505a8c4c75920da2fac9a884b30e96304c3ab8237206a01348c4875907124e747d34de597d641b49a884b30e96304c6f28757009a0b1c16490df0eb20a5c11b8fa7055e4f0a7a8cabb1e2f3c5c5a88b5306563d426f2cc1320da2fac9a88759071212cc3a582371bca46249ce912f20121d5a8c4d1890e953796259812d0e9548a67b592dd2451304e6098de50eb241b488b844709661d2c3ab91d917d64d4411b8fab052e447460a84c30e6613049d54c1389663eac8368beb26a21d2c6f28759046e04a47cd875907120a5c60981ab1f4a3f34806929ea62732a402293129bcb3eac8368beb26a21d646f281990eae013481284b30e960e2411b8c411f2a3e6c804901d194a37e47d0812d220e373465482091c4d445e2598fab0eae1d2c3ac902517d641b49a88389222e4aa411b8c40a5533eac25992a90ead445e0cc804d222d441e3a584bd18694d463ae84dd26a13d467b08f29159e3d3489d91b71ede3c5c7108b531b1a1aac7a093cd1ea14aa60cc874b012a49fc65492a9025a1d2a954c4bd18693eae3ab87511f5612cc3a5906d09a62fac9d293509f5741b4259874b0eb240943ab91d90ea2134c7d58beb2552441c3998f0126a208dc6208bed20da1ccc7d584470ea240d45f584d326a21d648128f0109664bdc3a5875723b2163c9458f9519523cb42ea90f921c9441e3998c0320953eae7d584b30e9641b43ab8beb220e1d442e993a518213eae5f5875920da441c39890250ea2134c2e98fab09661d2c3ab8c11055e08dc8318c4121a23e52831d06d09661d2c5f587590eae47643a89107025a1cc42e98c111a9e0abc26990630dea1bdc33684bd0b1e3f140268717012a325c3198ded0c4e3c1c28d8d52a20f1d74259874b0eae4e948834f2d897a130c6e38f2c9e0f3c1c7d98cd519d238f275dc3491ff9441e83684b30e961d64812875723b2163c399875d071201343a884d317d60abc04a823721a23104883843d180643e425e812d1b8e3cb475d5107a04a12cc3a587590eba0e2411b8c4117d61d442698757055e013404a8c2921a241b48ec858f0e2e441c259812d0e95441e64b86230896112488384bd1e5a32a46a18cb5019633a48bd8fe921713cb6399874b1e5a377c36384c122a63c0c98f8d20992f40943ac82370eae0abc86884b30e960e246208f95012a41b4399804d09a63aec25e906d0982130c87384b30e961d64812875723b2163c1c48beb21ca33b46e38f030af23e1c64b927a9d77350c75d936d01954396259874b1e5a0ccc07d8759046e331404a9009052e0e240268beb0e2e134c8368caf21ca108c6708e071d86)))) (q (q (ReplayFast.packedGroup 6 0x44bc56393bca6e736b49d18ac719a23c5c5778633087a31cc53a937315763d345678f7518da484c6d08caca57712cc3a54d55897a1d3278bcac7165e297479493bf1e2e368455d8f3125612f7e3a78759046e30bc9a28f9b156629744608f45132a3d447b484bd096634a49b28f5312ba252479d902b133e370469a90991b521d246df84330eaa14e4157804d03322f7c04f807d1aaa4aea9a2d345009a0abc7858c2f205626545598a5d11823d147a8874f1ed24ffc7a984bd096634a44cf92d3213236a43a88e5b12ba252479d8dc1135248ec79791d714ce130c26088d70eb21d243aa823716c227548da92b715763e0c57786330b1e10f4873927521f233a46768dc720c2440404f80a104fe4a4a7c1d1ad165e3d347b38ab311821d2489d8f8316663ddc7289119275a368491f8d19158e2b3a9a2c74f0ea24a243a44f0b8eb230bc1c488c11e8a26547a88f690e9208dc3a78539156629743ad8b4126860afc740875113524ffc78d8ac709a63d4c4ea8dbf1cfe494c46b90991b5201343a482af13aa0d243ac83892056230468b8aef087a09f4616918785f245f2617cc2f230e3c2c3ac82370e9e2acc52e88c11e8a26547a88f690eaa1b3425e895d1c3a4d947a984b312923cec815899f1b8234d484c8da914ea46840cc91c7186a1d2402682af0cbe130c26093251ba64d148f28cd1258646b446b89d527c24dcc55d8f4d13aa1d243aa81990d9a197c26093250966252425e91c7186a4e4459f804d055e257453a84c31bc640ac4ca853916c22974577934522764794669924319a23dac2c68ced1c42420c2038d8d1dda344c7a0850b1c524df45ac908b24c64f3494a91209ba71d2415786cd0cbe130c29c858f1ba6490c2038e6aa30f1d547858c2f0e9e461c3ac82372685461e8e38749230e318c21984c3097a1d6411b8539055e01349f8934508ea11bc2338faf1dda06648e38759046e136c8419259196615e48a991591aba335408383891dfa39d49ec900101a601eca175345833213043a48539239635b42038ced24b232cc8ac81071cea4aec8224f0b8eb208dc61793430eb530be25e895d096634a44a484c309821d4481589950e921d543a78c2f0cbe3c2c5779345185e13043a7875109a61d543668749267610dc294909524b2466c2b286d91b494d1659f934525121d429a2c8d71bfb29744cf88c11e7637043a88e5b135248ec7978a6714ea29f455987550e9227546508abb158e3d826d2c6db0d0e4e6c6d285210a3637f49a24c2f9566297446089950e9e12f42598d29133e40ac4ae89491e7637043a88e5b135248ec7978a670e921d6c5a0928911ae4cec21e8aef13aa46d495b8abb14ea2b1c7b0533b8e921d3c94484d30a724cce1a49333009a0abc25e91c70eb208dc6168eed021233a46db925717c639d49d180cb018e4de40dd933b185e338c80e8c45187a30048028edaa77b0abc3ac88c10e9239d413f8ee715de4ef49468be0a4b723043a4924b24b634b49464bdf965e1d543a4843317be4e4460189d511823d144ae8e1d19be494c59f8199009a0abc815853916c22acc52e91c70966130461a894920963cec57791ab23ae46b4794904508ea119c9389083196639d482680d300f64efa822d01d0e92472c2038ca7196632949939185208a323c82b532599b610dc9d1919b248546be52e88c10e923c5c55d92b1235e4bc2880c75109a6032c614910118e632aa68bcd9112ba2cbc5b08ab30eb229748e384b31ffa25245f28d1726493d865678ab30ea2396c4608f4513523d2452e8d251a5e3d1c92990991b521d2473f895d16c21d548fc923d259e475c7b08f4d2276334c6188adb15ba446c9d6861524d64bc471592131ed63ddc61d4c31a242498c7b78e211b1a3d04714912716b14df64d588d71c4236347a08e2916b2498c5638acf26f9490e25e874d0332490c75991c7020e4e0c1578c309eef3ddc9da4deb9bd64fe47314f4da52a3d328d6cac71ec134667af91211e523462940d29f230936c60d7832924bd3a2627785d91d114b9e9f38ca8a65b471c9bc50ab8eae013467a90ab265943b6259874aa77f2b1c5978ce5277d369e0eb91e12671406e5978f611e522cfc80d52d78986470280dcabb203535c63aa858d1ae13dd659f875b165e3d847ba8f6725ae46dc7c18f6f166638846d38d8d15b643b456e4eb194fa2cfc3ad8a750eae2cbc8018eb116a22d4c925832b25cd46be88c93ad1b424efe807923f277d42368f091429cd747948e5537394ea29745338a7d12ba1d543ab88c10e9232847379372a867377c09b94330d8d4ab6956933b1cd53d467b48f4e97c329a43ae8b2f1566309c5f092b71ea148961109224a5cf1aac973538194ba299c53e9372a0372b3c80d92b327013ce67c38d6d0bce3b6a9bec8c10e9244849be93ad1e713fbe1578e751b554dce95b924b26e63cc280dcb3f0eb62b6c88d8e5720363fba912c031244934b647688eb223211ec9354eb1965e1d645588e3715763d845678f291e9a44ec92691b722423dbc56d8add2236388430c8eb11a594eb66d08efb2759449e6c891269cdb3d147364e838eba1c4c7414cdf99be4232741c5c31d053a163ae87130eba1cac2e98e84a29b1d742e9872b0cda4532746ce8d0eb94e0689d91b71ebe44847948b331ede2d145ad93809a33) (q (ReplayFast.packedGroup 6 0x4e943a64da38e921d3c3a985391aaa45bc93883ab21b2152c6d187509ad31d4c6e48733209546ee3a984bd237635a43ae51bb8ea646ec3a85263a4c63dbc8938e299c4238a47a1930b2539449e8938b589bd737ac3aa4cbd997a1d6a867d1d7235a2aec8674cbd997a4c029a8d3510eae1d6c25e92c19bca4e443a84d558eae1d4c25e8d5499ab01249a94d559aaa1d4c3a787491bca35543ae874f0ea613743a88cd527223a143ad4de58eba37943ae87130e5a3a2471a8cec9bcb424433c90fb19d93356259874aa3771d7438986c3237535a63a6804d03320d140f293e30e964e440958cf31ad233549978de4a3771d748dd84c125813a1660191c098d71d746358e849be723043a48df31a654c568f8931498bf1d2462f8c6523a1355e6ab87489aab1d4c3f48d549bab1d543a4874b07b614e431f92cd1baa34528e1ca5d0eaa1d64558919f1cae475c59790029d632ac453a8a5d0eaa299c8eb8eb0a61b1bec9864fdb8e924b3490292f89aab35543ab4d4d8eb2353431f84151fb632ac12292df238535c6260941a9e372b1c8014d558e9e1d543a48d550c7e1d4c29c92cd1e361d4c3a78d711aaa36cc25e921727221d6a78dc74b07b6375468a4d718eaa35543a78753259a1d2429c863f1ae21d243aa874f1b661d4c6aa92cd0a7218fc20a8f1b2422420c7c782af1fb21f047408c59195e10dc7f88d371ce647c47768d77238e1d346748f9b237a4e0c0269185186a479489792e722853c6e3a787551aaa1d246d98753259a14e431f84150eb60e6415f8f1b1fa20e246f48d550ea617142e08cec9bd337a42b190831e1e3a1c641843719d935c63a583db1baa34563aa874b07b634543688d71194d3f663a4853924224b348418f8f0c7e10547ec8e8118b232bc21b8d371ce647c4900874d24e604b47cd9383230a4a5c9474e81a42233b27c7cf8f19d93f6690885c519d936ce3a487551aaa1d3c6d98753259a1d4490292f89b6736cc3a887490eaa355431f874f082a1d4c29c843d259a134c25e9363240216fc9398fd9055e1d3415f83491e363a041a482af04fa461c6164e819d0230b413b91869fb31d6c6e4941a9b6736cc16283ab03ca1d4c7ec84bd0e9936ce3a98db30ea21d246aa8753240a1d549b4874f0ea21d2473f91fb14ba27544608f450e9a257470e8d2f1e8e494c84c92891aaa1d4c9028755259a2d84694863f082a3de44a48ffd242233b27fec74d069240ac7a2895d1c3a34bc7a39253009a235c5778a5d1e7648f49678a6719f250247a2874d12ba38746978f4724a629745338cf92056395c59789a90ea21d548e384c119da3ff46a0856324ee2b1c7ae8f29212e44ec80791d71c4a2ac45f292f0a6d31d6c9088cec9ef312cc3a94db389661d2a969c4c1212934a63a787511aaa4aee3aa856f0e0e1d2431f84150ea614e49668d1b19ae35342fa84c11a8135566aa8e7f0e9a482c9d2874a9aab35543a94c95992a383a867d00f159e44ec6698c309aab355425e874c9aab1d3c6aa84dd0eb21d243aa8539096612f426084c30e96361c86792bb1f3636549c182af009a06649c8875b1a9e4d5c9d180cb212649c295dc7550e9e1d643a48d552576013446b8ab314ba23047a284bd096634a46978f4f0e9640ac4ae89491e7648f47278f5325a642646d487511cb626a48678389165e471c26184c116c227549678a6723ae46b46d98713071212cc3a591c7098613046c384bd0e9e13743a487550a72336c04f80a1239a43ec7bc93691e4644bc8cd8c6b19664f2c73a86f51e4a03e476f80ff0eb6335461b857920c23f146da8f871bc23be47b286ab05d60ca48a986b71f9e50cc6558cb717e136ce5f9843d1a9e2bbc3ad8b411e520d246c88ffd1ed62f9497892b715763d3489d91b716b238a46d98d8d247240dc5998f77132a3942849c4dd1b0e19b438786f30dea1d2415790930a724d4c7f38ced233630dc8ae8fc52486328c6eb85a30b423bba9abc4b30e9612f48e38e6f055e08dc3a48539013e028473a912f19663b9c67684071fce4d5c8e54d9589661d2c8e384c30982361c25e874909ba14e42198d95225233b48cd8cb30e9236546358389212608dc6df9279284a42bc9e7907ca15f1d6c61b90af1f8a3e1c37a8f650ed241549348f210c9a3ce42cf8f7c97e701343a482af0ea2361c26e90fb24de3de49b48f23233631ac67493cb2746032c37a8bf30eb641847e28f6522012fce1a493cf17e64cb295dc75125121d22867c4b30e96130c2608d87097a137433286fb219e42a43a893910eb535566aa92bb156629744608f45132a3d447b484bd096634a49b28f530e9e40ac4cf895d12923cec6e08d35213236a45ef804d268a06648e38e6f0e921d5415788d70eb208dc6179343167e3c2c5b089d527c2299c8eb91ad26e612f40268199238e39bc2608749046e4d0c6018f9b16c2134c9de86330b1e10f4873927521f24da4313850d19da371c3258cb30af2366473a92e0a77b066411b9343167e2cbc3a4853915de3ca49de8cdb212a2f649d18cb3209a4efa9decaef03320134157823726862cfc9de8199009a0abc9c18389046e1d2404f80a11cea41148978ee725fe3c6c0c080c8a77b2f646d693a3208a03949df5373935648ec9b989ab033201347cd938311ae1d6411b9343167e40ac04f80a11c9a) (ReplayFast.packedGroup 6 0x15946d24d19965e364468c4dfd967e37f459791af9e5246ba6fed1bb0e921d4c3a7874d241635543a88dbf1bca0dac46b906115de4c2c4608f4512ba38744ca8dfc9a2f29746aa87490ea646ec3a7874d0ea2379429c920b1b7e4c2c259941f14ce25246748c9325d650648158ab311823d144ae8e1d1a5e3d3c4ea8d251e8e494c84c8da9009a0d5c1b588d720c22bbc4d4875b16820d245638d1724da23b49788a75256e4f3a905c753097a482c3a984b30e95482e90590ed0e921d543a9874f0e9a1d646aa916f009a502c0b8816f033240748b091c90142300c6ca8d552416502c3a7875322de1d640b8816f2722300c11b875b21da458405090a91c99365674c84c11b2a361c9ab540b8e921d543a991bb0e9e1d34157804d11823d144ae8e1d1a5e3d3c52e89d51a4a40ac3ac920b046e43b45778b61156635548b7875113523d1c72d8dbf2816235c84c8da91fde1d6c98693af19b647248e28d4f1af230a40f381e1192a43c44ca8a6723ae48ec8da92b7158e406a9d7d20b261a1d4c8dd87490e9e1d347f78c030eb62acc4608f4512ba38746978f4f14ba27546928d551e8e502c84c8da90ea236fc02690ed15de14e45b0916f24e233a49d78bf303ce078463f90f11836299c8eb8cf3040e29d45448a7d24962b1c80d4bf3a3761d4c5f9872324163fbc3ad87490e9e1d34601930d275e1d4429c8d5522de49c42a78ce9165e2cfc55988c11e8a257470e8d2f1e9e29744ea8d251e8e502c84c8da91b7e235c4d482af20561d6411b90ed15de2d848f38dab052a301c0508e3119662b1c7798949283e299c8eb901b25624eb49784e319c621d340268aef23be4a7c8788c1b23ae33cc6c2833f069a056c9f58db91e352fce3a9920b1fde1d6c8dd87490e9e1d34601930d275e35545978b3f156623047a2895d1c3a34bc7a78a5d13aa34947a3940b213236a43a88dbf11ae26a481590ed15de2d849f18949283e299c8eb91ad1e522b1c8d74ef38e921d3c29c875507b63bcc62a53afa3761d243a785391aaa45bc9388ce90eb20e243a88dbf0eaa1d349d7872d098219b487d91c71b0e2fcc6538cb321823e1c60c530d9fde2cfc3ad874f0e9246ec3a88dbf11ae1d543a9874d055e40ac3ac920b046e43b457788c11e8a257470e85391aaa45bc366930d2092336c8e491c525a635e49f28fd50aca371436d89492736114c4ca8d131a0e37f2824cfef0eb61d3c3a487511b7e1d4c3a682af009a482c29c87591aaa45bc9388ce920921c8c66793e518fe306c7594ccf8a9e33a43a7875b0982197c3aa874918061c5c11b85391aaa45bc6678d57197a15e49978ca722a6101c8798ef6a0931d4c7f791bb0eaa29d46aa874f0e9a482c3a8930d167e1d246df88d713aa40ac8768aef11823d144ae8e1d156629742598949283e299c53e8ca1158e4f3e55d8f609fdf2acc4608f450e9a257470e8d2f1e9e29744ea8d251aaa482c7a3940b213236a43a7874923761d446df88d71cb626a43aa8753055e1d6411b90ed15de2d848b78fef165e4f3c1c48d9120920afc60e926f19b647248e28d7903ce43c44ca8e5914ce475c85191ad236a3ca495b8abb1e9a44ec86e924d1fde364459790ed15de2acc4608f450e9a257470e8d2f1e9e29744ea8d251aaa482c7a3940b213236a43ac87490eaa1d4c8dd874f20921d446df8c1d24de47240f390f123ae46b47948a671cb6235c4d493cf046e336c6bc82af238a39644ca90a3236a4adc55d8f4d227643741c4804d20562d846bf812d1a9e252475d8b4117ca46dc7288b591eee409a926d24d1c522b1c5ac8acf236e44845a08fc922353076824874d009a08dc6748d67183a3b3a7f7c74d06921d3c3a487511b7e1d543a982af009a1d64905823721da35548b786cd261a3fbc674926f23923bd49608cdb238a43dc7e48deb19c60bec6cd52c18ea62d043f4874f23761d4c3a68751261a1d246df88d7205643b457788c11e8a257470e84b3129226546fe4e598e9e1d246df88d71aaa45bc46091f91e6a32544a488ed089a39627f7c74d069201346798c1b18fe2f8c7f74d958e9e46ec3ac87550e5a3652854c72d0df61304854520ba4161d246aa916f0e9e1d4c9608e850eb5482e905874aa1db23047a2874d12ba387469787490eaa1d4c8dd874f0a722d8455987591aaa45bc52e863321da10f4399858f26a240ac096823713aa37249018eed218a130c4a4941f19d235a48738f3b14ce235c53a8627247a01341578a7d1c9e494c84c91d71b5246b48308751135605bc9f99383287639bc92d89950eb62cfc55d8dd31e9a2cbc7b393571b5a4e8c063828d158e31cc956909319a205e414a9265067e46049f58e3ca0c31d243aa91bb0e9e1d346aa916f098635a4157804d1b92439c21e87330a723bb467490ed025a4d442c786330eb243e46768cb320c243e4676843d0e6644143aa858f0c66372426190e70c4e192c3278d690a723bb4674935121b64ccc77f50618712359c3ad8dc7218241847c38c1921de440260ccc07014239d48978c1918363acc8194d678e9a01346748e3b279e359a88dd11b0eaa4f3473e8be707b24f046f78ddf286249ea9d6c8ed275a47a48014c9591821d2479d8f35192a2522932c74d137e49940b9815d1c7946ee8dd93e30e9546ee3a4875323761d641d5934b1b46))) (q (q (ReplayFast.packedGroup 6 0x48143aa922f242233b2917ca5d24121d246aa8dc90ea61d3c3a8922f0e9a23047a2895d1c3a1d54a0f81e703c243c45338e5b20b233e44ea90f7208a14e49669205075a4a241d592bb252218fc72c89a92056265491d91b51c4a4adc8fd9099281210f45778b6111ae0d741ab836306d61d6c987937b1ef22aec55e894915622f94941541f8e921d546aa90450ea61d3c29c92cd241237243a8922f240a0eb49449291055e0d9c9c7941f242233b2a0fc7490ea61d546aa90450e9e14e496692091b921d449179205075a4a241d592bb252210f45778cdb165e2d841d383a923f629744608f450e9a257470e905921320d5c1b1836b1cae1d6c7bc941f14ce33e4a048f5f055e0a3c123927b226e49f49a6819727453d7e55891d71ebe3ca484b913b158e403a948c74d06ba0d8ca0c8ce9238e1304676929119661d6c1a48e3b24ae39d49d18f329b931d4c25e8755208a37243ad92110ea61d3c90b92091aaa470c0b8874902de407429c84150e9a47c480e874923924c5474c51f1a3e2130484a51f19aaa05c43a4874f0a7210543aa91f119164a047d24c8b8e9e1d2420a87550c7e14e49008d5522de0b1c12092df1916317c6a64dc98ea612f49c891c38ea612f43a487550ea61d44822920523861d243a98dc9087a41149048d550eaa31540f081e719ae2cbc72b88c11e8a1d3c3a88e5b0e9a257470e905921e229745338cf913aa26a47a48d252132502487b863f1cb240ac4ca923b236a38949d28b611fb64b346b891eca3871d6c9088ceca3db36445778b41158e400a62ac7490ea6372421e8aef13aa29744d488c11e8a1d3c3a88e5b1e9234946aa92090e9a257470e905921321d549d28b61208a48147ed8e57259a4724558919f158e36a462a87490ea6372421e8aef0eaa1d3c8e4904513aa29744d488c11e8a1d4472d8f491a4a3554904874d12ba387482c9099156236a466d8ac723da0904121929f06c20db49d28b611b7e013481588d71fb64b346c883491d7635c46aa88c11e8a1d3c90490590e922d048e190f11ade365c79a9119268131563ad921118aa507c7584dc98e921d546aa874f208a1d4c96687510a7245bc9388ce91b7e1d3402682af240a37240968ced252232cc3ad83491c7636dc73a8c7f27464af266bc7550e9e4b343a48539082a18fc6aa916f0ade335c3838ccaa41341143ae85c30e9e1d543a987490a7235548b78fdb242e45143a8875b212248249c85045a08a12f43a950458ea641143a6917d033246ec0968c34a377355455991bb24161d343a9874f261645f49c8875b23820dac4ea88c11e8a257470e8d2f132a4d949298f4f14ba349484c8da909861d6411b817102de35a44cf88d7205641844d589b31be6475c8d6932506c62b1c259894914ce2cfc5b08be1264a482c6aa875313aa23047a2874d12ba3874697917d0e9e46ec02693910eb647044ca936524a62974559899f2616130c3ac823702e205bc6b488d7205641844d589b31be6475c7a78d25213236a41b582af03322d84901827f14ea252406393a327023cec0ba8cd1158e2aec91d89bf159e3d348da92131ee92f865778be11e2e4464798504589661d2a992cab311823d143a6895d1c3a34bc7a78a5d241635543a989d51a4a45f43a487550e9e46ec02693910eb647044ca936524a642646d48759133e130c11b817102de35a446b902b20c226ac4d98df323ae46b41b58b3f055e14e40cc8b610d9a197c8e384b3098229d461a8949264a4e0479d8dd3157648ec57790451e9a479489d8cd119a6498c7bb8c6d24263bec93291b4a0c31d343a9920b1aaa1d243aa874f09861d648be804d27221d6c8e0823702e205bc6b4901d06c60abc29c819920c205ec87780c919b639d48e384c11dce30d497f90449ad31d243aa874f0a7235548b78433025a35a493884c108ce41128e0d16f098647028bec75322fa1d34096874d20562acc4608f4512ba38746978f4f14ba482c6aa875313aa34947a39253213236a43a491bb0e9e1d446f2836b1b7e235c8308aef13524c2c5b08d171c2a4fdc59f8ac7235e1d343a7920b1aaa1d4c3a491bb0ea236fc3aa8de506d6235c8308aef13aa4c2c4608f4512ba38745598a5d09662524a0f8a7514ce29f47b08ca1157546be59784b31292507c53391d7235a46ba8bec4b30e954fde157874d009a4fdc6738c7f22f9385668b874d20562acc4608f4512ba38746978f4f14ba482c6aa875313aa34947a39253213236a43a491bb0e9e1d446df804d1bca0e9c1d4835d06c60dac46b906115de26a49858b610eb62d041a48e151b6e495c6728ac71eba308479a8d6f14ce475c807913b19a6425c25990cf12923952610c15b0eb60d2447688eb2232039c7ca81bb1841345e3a6902b156623047a2895d1c3a34bc7a78a5d241635543a989d51a4a3d1c92990991b521d248dd874f0ea236fc6f2836b11ae418457789a926162d842598949283e299c8eb91ad1a2e2b1c6fe8ac724161d4c98591bb0eaa1d243a6874f1aaa130c29c87511bca33a4a0c84371a2e371c64992eb0b1a3f146df916f239a0abc0268c2913aa23047a2895d1c3a34bc7a3925314ba2acc259941f23ae299c4a4902b1e9e349484c8da906d6235c8308aef13522d8475d93cd1ca6403c978913b256e2aec5678d190eaa16343a886cd24b2) (ReplayFast.packedGroup 6 0x3a1e3a48759240a1054741904509824b447438d41194e43dc8888cb30eae18e432182af009a362c66d809f1cea49bc94f8ce90a96151c2a793f51dfd3c3e25e874c9ea31d4c261875309823d4296fc75904820b1c96f4f518eae0abc4608f451ea241140eb8e5d0ea21d4c7418759242e395c3a48415156227545778d411e1e4c2c84a8cb32422297c692921d0866336c46b8d8b20262cbc8d0804d158e34ec3a589471a4e12f43a94d279a4e257453a8f551e763d5c92991ab266e475c8179176a3431d4c25e874ca43b23047a28f5113aa1d6474187530ea21d5c78790952422297c6928cb30f824c2c6a090451cba485c72b8ab115de48748d084bd0ea546864ae8e1d1eaa494c84c91a1196641140eb87490eb21054383856720e24c9c7cd84b30e9546865978f8b0e96251c79d8a7523424b0c7db8f29158e403c89d8f6d22422b3c9198ff5205d48763a984bd0e993e2e0268199055e41140eb87491f36478473a8ca52286362c03e8f8b1ce542563e0930b1a820abc82281d70e92105429c9083212a48746539167240e44f49388caf1aee33543a6874b2842471c674912f009a3e6c7ce8c350192450c6a593e725fd3c3e3a98751208a1d5c7878cb320861d346d384b30e953bae3ac86071dd5369e7cd8da69e1f1d646a08757208a075c3a887530e92420c84a8ca7208632bc3a68f0f09661d2a7a8c9951ea1410e25e875299ab0abc0508cd49e1f1d6482291e1254244bc96fd2df1e1d44462609013194d4b4626092d1194d46ae4d58751118238743a491ab2222410a8bbd00f1e5248cc567913b22423db67b691771c4236347a08e4f23b6364459f90289cff1d4c259874aa2cb393c91991649cdb130c260904a9c3b3d1470e8e6ca3b72d6c8ed4e4f96b2476a710cb611c4148f691e8e4ea177130c3a9516389661d4a7d1cfa30ea93a0e7419163217639fc84890450e921d5c64f94390ea21d6c9c893e30e95458e8228e83212242ec3ab8c9f0eb61d5c73f874922c61d343a990911d06411487194350e961d3c82d8dbf24ea04b46b34c9f855e327a85dc7571cfe3a0c84890450e921d3c85d903b21b2336c74f50bb9cfe1d5c741836b06be0d943ad90450e9a42ec3a4874f1b7e1d3c9bc93490e9542ee3a890bb1c324e1403d8dfa9cff39fc25e87529cff1d343a787570eb60d248488e83208a438c3a987490a7239fc11b8293286e0abc0eb92cb193e4b540508733059e0424a119321185939fe73f939326f312cc3a953938e9e1d243ad874b0eae4e443a88dbf26931d4c3ad875727221d44269874d06924244741904521c61d2429c83ad046e0a4c9a49393055e075c9bc938f264e494471c8c2ca1231d4c84884b30e953a1e259874aa1231d64848874f1d0e4be43a44e878ea63a1c25e874c9d0f23047a2875b1d063a1c75d90450eae2f8c6d389951ea242440938e3b059e32c40eb82af009a35f4716906916c22bbc3a787490a72134c3ac84151cae2b1c72e8a7515622d044ea8dbf24e24bac46b8cdb0b823cfc142829903ea3da452f92531ea6468490c92f52586400c809c7590e0e404a75dc74f212212f43a6875b0eae0abc026812d1d7641149a487570e9212f43a68cf5037a1ccc6df940f19d238ec73a90aaa0d31d5c0eb82cb068241a40989193025e479c99c81bd208e07c47484f699e8a3da4815875b06924d949ff8e1b073204347728da118413a1e3a98e871d061d243ac90910e9e0eac5b0875b208a0eb473f874d27264d244608f4512ba38746978dbf25f2275472b8ac70eae397453a8ab127224ffc8fd92531eae36a47ae937915de425c3a4875b21221d5c74183ad0e9e39fc3ac90450e9a395c5638ab114ea39749c891fb1eae36a47ae89d511823d144ae8e1d1a5e4ffc92992f90ea6467c52f91a12586403c68d92cf132a267a68dc7490a721d6420a8e83075a395c5588b410e0e346c8cf903115762b3c96e8cd320a22bbc1d58b611861425e5978f29212e265489d899f1c6e403a743c4b30e954de63a68349281e04b413f8ce927464de2828c7590e9218b42df843d2402414271bd2cf1c6d414e3ac87070b92414a97cc753240a130c97c5003965e36448015091a1221d4a8b3d09522cd424684887569e1f1d2429c8759082a3c3c74393b1267e320a848d0910e961d6c3a890fb069201346fa50fba1221d2c254874ca1231d6c3a884bd27213a0e3a78753097a3a0c9f1874a9d071d6c741875127221d5a741c7490ea61d7474190910cf243ec7914e838ea61d743898e83271238d47448cec9d071d243a9875d1d063d6c3a487530eba3a0c86c94370ead3d6e3ac85c31eb64512741ce8327c61d2aa1bd045286e1d22741c75b0ea61d743968e830eb64f1c9c88756a78f1d4c9e3875b208a31ac3a6829323c206cc19b87511d1a479c0eb87569d071d64741875127221d5a635c75b0ea61d242618c6b0ea24e443ab4e8d8eba176c11c8d3f1d1a3ef47e8918a9d071d7437e84d71d053e8e0ef8fa298d743e46355045a08a1d5a888d111205a394a822d0450e9e35546ea87529aab1d4c25e90450ea63554904922f02e205bc3a48755203a37241b183670e9e14e420a863f0e9a066462e92111f1e3a04157804d086e17149ae8e73283235dc9a991c723ca46f48204c5d8e9a1d6c62e8f1ea45f1d243a88753208a)) (q (ReplayFast.packedGroup 5 0x3b029dcd045066e1d2429c93b921863b1a73fc75319921ccc74190450e92197c73f84bd0e2e43e42608ce9229e12cc3a584c319da3c0c2bc86810cfe32f49e88cf10eae339c15793669cff39fc3a88753097a1d340cc91c719923a0c3ab8c35229a3e6c02684c1208a0cdc3a4843d0a7239b40eb82af23c24a848a18dd3058e06a49dc93e724564a8c9b14ec19d823e4a736d045066e1d4c6648e830e9212f43ab87330cbe39b48a6843d0a72130426181d727d2136c84191332216500482993b91e964fba9f4d0451d061d343ab81d7238e0cdc8a6874903324fa461a913327734ee45fc4ce999d249d2664c7531d0633243ae84dd25ad33268228cc922c6336c74f8756a2c7458c3a492ef0ea6332411b904505263a0c985912f0982130ca0d8c270ea61d2474192ef24de4c2c261912f0982506c8e3854b0e9a33a46648237208a0a4c7ff875722a633c40eb8c9f055e38346ae8dc307522ffa613c1b307120cdc7e0875703ae309c1639326a2c7458c3a5530b8ea63324822930b193e1d5a897d04525de1d4c3a4926f0a961d348f0854f0a8e33a466482370526471c0d98389066e1d5c0eb8e9f055e013404f912f18562fe4902936119da3f046599326985703ec61582f4a6c33a0c32f84c30e9a1d24902936125a233b435c86bd0af23a546f39300a5df332482292ef19b63a7c3ab52ef8ea64bbc259874aa5df1d4c977930b250e1d446648237208a0a4c3a48f9b0eae075c9128199264e32cc16393e72176481c26091c7212a30d485f8ca8a5df33248228c9f0ead3ffe741865f0e921d4c29c90451ffe166c9778c2324b14a1e3a984bd0e9933263a984c31991379e74187491bce4a1c6cf4cc999921d2c259875299931d4c6648cdb1ea23c3c7438b2f0e921d649028e831b7e235c2698e5b242e395c20a8ab113aa2bbc4608f45208a4784815875703ae0abc0268d8b097a130425987e919da2574862941b1a8225249b58cb31dd647e452f8d2f24ce48f44d48c2924a648b47079099231a4bc48eb8f711b1e3edc9598f2922763db48908ac7159d332666487491ea236fc3ab82af208a075c72e88c11e8a1d4c937854b12ba3874697854f0a8e33a47878e87165e1d649028e831b8e235c38b8e5b242e395c55889d515de0cdc81584c10a5612cc67691c7283635044a490c5196615e452f91f91f1648f44d49253245a42648c691d71f6e3ca473986390c86362c7ac8e7501f238ec59f8cbd1ed636c46e58e2124aa36349788f411ee24592664d1630e9539ce82283371d061c5c26987490eb2105429c8e73199248047758c8f1ff239248568f95196e037c65593b32211) (ReplayFast.packedGroup 4 0xe9e41b43ab8753097a50d496b83ab208a1d3416293b6a5af1d4c3ae84dd25ae3a0a836c75320da12f43a654358e9e50d43a98cc91cfe3e6c3a484bd0e9a43e4741914d208a1d2c19b812d0eae44340d983891f8213042618ced1b8e15e467490e71d06194481e4ce999d20134659904517b634fc1498e75055e32948af8c70a21b1d2c3ab87490ea633243998f9b097a1d34096910d21f23a0c21e90450eb218b42df91031e4e075c2618ced212a1304a0d8e72a21b1d2487c910c9f371d4c7cd84b30e953e6e73f8cc90ea63a0c8a68751097a1d347cd84c3098241143ab81d7212a06cc1c48237052648948e3916f09b6420c6e38cb30af2457c78291a3211a411419b81b30e9214e421e8d6d1a960a4c8738e83229a1ccc237904b1f464ee46528cb901f6307c6008dcf24be305c75291551b79471e82284bd0e9a1d5c0eb8293244a06cc741914d1f36130426190e7238e1ccc3a4843d033230d49dc858f0c66412c3138f27009a47849ab9143274635ea8afc7490a72411420a915f1e563b0284ac4bd0e9a1d5c2618e83229a1d2421e8759212a420c6598f8aa12b1d243ac9045097a1d343ab81d70982130c8738e83229a10f47c58cb3212a4b7a760c1b3066e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000804000000008000000000000000020084000000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000804000000008000000000000000020084000000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000804000000008000000000000000020084000000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 86, 91, 101, 171, 206, 215, 235] 0x80000804000000008000000000000000020084000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
