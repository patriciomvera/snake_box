import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876))) (.fork (.fork (leaf 0xc214427849) (leaf 0x109e0c416)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1418d2)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb8d6a236)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122e3e272)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x114621440)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe35bf37c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x148689510)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x120810)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13e8cc)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4586)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023fc4087f)) (.fork (leaf 0x13e26c4781f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x134838)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12681c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x142e7e284)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11e80c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a64d276)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xf85e925a)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14b866)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb0d5a2b2)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14685c)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xd0d9a244)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x103e00260)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x1706d929e)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10ce12266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdbdb024a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbdd742e6)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x126645274)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf3de0258)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14a864)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac668cb)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11762726c)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14be9028a)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x134e6227c)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1308b0)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe05b9370)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x145e84286)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x11f80e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfbdf025c)) (leaf 0x19a32c6284d)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x1626bd578)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb4d62234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11ee36270)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x152e9e28e)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd45a1246)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee62a2)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13e675282)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbbd702de)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x124e42274)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf1ddc256)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x11218f) (leaf 0x159eac292)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba354668c5)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x115623444)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xcad8e240)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x133e6027c)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xffdf825e)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x168eca592)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1be27c4781f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110619430)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdf5b736c)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x144e82286)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12c651278)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12e8ac)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1616bb574)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x138840)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xea5cd252)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x15069928c)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd259d338)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x140850)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x105603262)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x1736df2a0)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2844f88f) (leaf 0x185703604))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10de14266)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdcdb224a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141e7c284)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xbfd782ee)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128649276)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16228448889) (leaf 0x15e6b5294)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c728e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x118e2a26c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce9228a)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe260)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x14f86e)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x144858)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc758723e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xfcdf23e2)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x164ec2582)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb6d66234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1398c2)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d5254)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x10f18d) (leaf 0x148860)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13b66f4dc)) (leaf 0x1da3ac658ab))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x108e0a264)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x13a26c4681d) (leaf 0x152874)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10a60d418)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd8daa248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb9d6c236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13a844)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf0dda256)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x10d18f) (leaf 0x149862)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x114e22442)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc9d8c240)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13365f27c)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1686c929a)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdedb624c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x143856)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc2d7e23c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x13c8c8)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf95eb25a)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x160eba296)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11be3026e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe95cb252)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x14f69728c)) (leaf 0x1ee3cc6b877)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd1d9c244)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x131832)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1508f0)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227c4b88f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14167b284)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11d88a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b846)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf4de2258)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15deb4294)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c69128a)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xcdd94242)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd260)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x146685286)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xc658523e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xfc5f13e0)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x14c8e8)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb5d64234)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11fe38270)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xed5d3254)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd55a3246)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13ae6e4da)) (leaf 0x1f63b4758cb))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x132834)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xa213c2684b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1338b6)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f677282)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xbcd722e2)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x125643484)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x12c828)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x14224447889) (leaf 0x15aeae292)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1368bc)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x149e8c516)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x1696cb594)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdfdb836e)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x145683286)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xc4581300)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12d653278)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xfb5ef25c)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc576)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11a804)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11de34270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeb5cf252)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14785e)) (leaf 0x1ee39c6b877)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x123816)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139e6c280)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x151872)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10e615266)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xdd5b324a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x14267d284)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12964b276)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xf75e725a)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1378be)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe7dc8250)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d69328a)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x122814)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x1035ff260)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x16f6d729e)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3ac578ab)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x113e2043e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x147e88288)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc7d8830e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x12f8ae)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1656c3584)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb7d68236)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1566a5290)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x124818)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13be704de)) (leaf 0x1da3ac5586b))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x10960b414)) (leaf 0x1ba3646a8c5)) (.fork (.fork (leaf 0x1422744681d) (leaf 0x17a6ed2a4)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 3 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10a60d264)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13d673282)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb956b236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12363f272)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xf05d9256)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x157ea8290)) (leaf 0x1f63cc6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x114e2226a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x120890)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x132e5e27c)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfedf63ea)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x14d86a)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e25c4781f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1348b8)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12689c)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e4fa)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11e88c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13c848)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xf8dea25a)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14b8e6)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb155b2b4)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b62f26e)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1298a2)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1468dc)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd159b244)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x137e684ce)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x150870)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4d88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x140e7a284)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x11d80a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x126e46274)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf45e1258)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15d6b3294)) (leaf 0x2023fc7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11762744c)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14be9051e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xcd593242)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x134e624c2)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x101dfc260)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x16bed029c)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x145e84506)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x11f88e)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfbdf03de)) (leaf 0x1ba3346584d)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x14c868)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb5563234)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f637270)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xecdd2254)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x15369f28e)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13ae6e280)) (leaf 0x1de3b4758ab))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x107607262)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xde19c27847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x133836)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12581a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13ee76282)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbc5712e0)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x125643274)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf25dd256)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15a6ad292)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da394668c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13683c)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x128820)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x149e8c288)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xcb58f240)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x133e604be)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x1696cb29a)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x110e1a268)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdfdb824c)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc3d802fe)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12ce52278)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfadee25c)) (leaf 0x1da344668cb)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc296)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1388c0)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xeadce252)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x150e9a28c)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1408d0)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1e636c6a8d3)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0)) (leaf 0xba16c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10de14426)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdcdb2362)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x141e7c4f6)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xc05792f0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x128e4a276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12d82a)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15e6b5568)) (leaf 0x20238460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac728e3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13783e)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14ce92522)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcf597242)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x136e664ca)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x14f8ee)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x14227c4e899) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1448d8)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc758730c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f82e)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1656c3298)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11b806)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12163b272)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xee5d53a8)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be70280)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x10960b264)) (leaf 0x1aa34c62855)) (.fork (.fork (leaf 0x1ba2744d81d) (leaf 0x1528f4)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10ae0e264)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13de744e6)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xba56d236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13a8c4)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xf15db256)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x11018f) (leaf 0x1498e2)) (leaf 0x1f63ac6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc5d8b3)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11562326a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe45c124e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13365f4bc)) (leaf 0x1de39c638a7))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xff5f73ec)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca29a)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e27c4781f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x110619268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdf5b724c)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x144681286)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc357f23c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12be50278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12e82c)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1616bb296)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb255d2b8)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11c63126e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14fe9828c)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd1d9c336)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1386694d0)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1318b2)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x172ede2a0)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613424)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdc5b1360)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14167b4f4)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b8c6)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf55e3258)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15deb4566)) (leaf 0x2023f470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11862926c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe6dc638a)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14c691520)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xce595242)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13666527e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x16ced229c)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 5 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13583a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12781e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x146685508)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xc6d8623e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfcdf225c)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x164ec2298)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb6565234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x139842)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xeddd4254)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x10e18d) (leaf 0x1546a128e)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd5da4246)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13b66f280)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1328b4)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x1776e75cc)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbe16c2784b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xdb5af24a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142854)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x12c8a8)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16224447889) (leaf 0x15b6af292)) (leaf 0x2023f46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x116e2626c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1458da)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x121812)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0x130830)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x14e86c)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394568a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe05b924c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x145683504)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xc4d82302)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12de54278)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e635270)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12a824)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1478de)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x123896)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13a66d280)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2)) (leaf 0xbe16c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f44087d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10e615428)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdd5b3364)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14267d4f8)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc157b2f4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x129e4c276)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf7de825a)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15eeb656a)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac738e3)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe7dc838e)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14d693524)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x122894)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x16fed829e)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac5d8ab)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11462126a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x148689288)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc8589310)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13e84c)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xfe5f525e)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x165ec4298)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb8569236)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12263d272)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x12b826)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x156ea6290)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x141852)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x109e0c264)) (leaf 0x1ba3646a895)) (.fork (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 2 3 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188a6f1c62b109e18a26f0c1230f51377e20487a49bbb0a446edc3270615376633c867d0f89375e195876f0f5937463198dd09bab09bc12b8dd38432086c68c4dbb9b76183c6e8c6371a3d373e20687a49b9b1eb41938dcb80d6055a6e4c3270652141a6e3c3b3075e1e940548dc5816e02e468e4dc38eaa1d241894dc18ae61b7c35a4dbf8bc2179468d4dbd84de1e926ddc7b50c1633dc3074db9863a13d26dbc7b10f4a36cc13b8d19030e074a6dac211041a34626d9c7a504ee36c603080a09b5f1e9413b8065014136b610b82151a3136ae0fb81fd1a3936a66158c3a9ad735ac5414da79ad62a026d2cd6b14fd368e6b58a7c9b4335ac53d4d419a8226626cfcd41132d36766a089949b3735044c94d999a8226426a6cd4d1315365e6a689889b2b35344c34d939a9a26126c8cd4d130534fe69f896c9b1f34fc4b54d8d9a7e25a26c5cd3f12cd362669f89649b0f35844ae4d859a96241a6c1cd4b120936066a589029aff352c4804d7d9aae23926a8cd5111a935ee6a888d29aa7354c4634d479aa623126adc8b71ab6351c4544d799ab622926bbc7a3070535d63cf83749ae7099c12b4d71889611343e24d6f8ae21b7c35b4c7b98f634626b6ca950b0a2a5a6b5ca771a4e29e26b4c50f0a22144c28a8d1f0baa17643e24d67823e1ea26b2c72d0f5201243d94cb580c201726a1c8dd11be34f61d887aa9a7f258469289629a9b25fc4c08d499a9211e423d87ad01d21eda6a4c7a901ca039c3d6847d0f6d35164b787f712e135064c68d2d131d353e1f487ae9abf25344a589210fe6248a6b1c0ab126d35866b08947126e35546b08d591a96251c6b188f7120e24646b08d4b1aae251c6b18949125e24c44908923122a24146af88f49aab242c3f8890c9ac724dc47687e711dd35866b08d631a9624246ac88fb1aaa23ac6a888db1a9e35046a28d491a9a34fc69e8c39186e21aa69ecd3d10f134fe69f88869a9b35344484d499a92227a6a2cd45115d35066a088be9a9f353c4664d639a9635646ab8d511aa6247448f890d120e23dc47c88ef11ce23544638d631a8e350c45388a91146225c65a88949ac722dc20f88b29ac3352c6ac8d57126624d449089231aba246448388f91abf239446e87e511bd3576491892112161fb44864d5b9ab6224c69088949ab7350c44b4d4b91fa34ac47f4d599aae35544744d579aae35646a58d471a8622e445d88b3114e22a44518897196622526accd531191355e6a888d69aab35546a98d4f119535566a888d89aa7230469488c29aa3233c69188d09a9f35046a588bc9a8335146a088ac9a8b35246a2889c9a9335346a4888e9a9b35346a78c37186a21a26a7cd3d10ed353669f88849a9735046a388aa9a8335146a0889a9a8b35246a2888c9a9335246a58c351866219a6a5cd3d10e9352669f88829a8f35046a188989a8335146a0888a9a8b35146a38c33186221926a3cd3d10e5351669f88809a8735044448d431a8a30bc61688609a8b34f44374d439a7e21f26a0cd411a8630c461788629a8734f44384d4190fe34fe3d0887a9a7b1e744364d3b801220840054d398012207c0054d37801220740054d358012206c0054d338012205c0054d318012201c0054d2f800a1f540034d2d800a1f4c0034d2b800a1f440034d29800a1f3c0034d2780021f340014d2580021f2c0014d2380021f240014d2180021f1c0014d1f8f461e7c3e04d1d8f421e743df4d1b8f3e1e8c3de4d198f3a1e843dd4d1780161e6c0044d1580161e640044d1380161e5c0044d118f26002a687c78f001534363c6800a9a171dcc0054d098d1a002a683c68b00153416344800a9a071a1c0054d018d0a002a67fc597000d33f62ca800699f7164c0034cf98b22001a67bc58f000d33d62c6800699e7162c0034cf18b12001a677c587000d33b62b2800299d7158c0014ce98abe002a673c55d00153396246800699c7122c0034ce18912001a66fc487000d3376242800699b7120c0034cd988c6000a66bc3d5000d33561e9800699a70f440034cd1879e001a667c3cd000d33361e5800699970e6c0034cc98732001a663c397000d33161ca800699870e4c0034cc18722001a65fc38f000d32f61c6800699770e2c0034cb986c6000a65bc361000532d61af800299670d740014cb1800e0d6c0024caf800e0d640024cad800e0d5c0024cab800e0d540024ca9800e0d4c0024ca7800e0d440024ca580060d3c0004ca380060d340004ca180060d2c0004c9f868e002264ec3350011326e199800899330cc40044c97851a002264ac1a90009324e0d38004992306940024c8f83460012646c1a10009322e0cf8004991306740024c8783360012642c1990009320e0bf8000990305f40004c7f81da001263ec0eb000931ee068800098f3033c0004c77819a000263ac07d000931ce03d800498e301e40024c6f80ee0012636c075000931ae039800498d301c40024c6780de0012632c06d0009318e02d800098c301640004c5f80ae000262ec0550001316e028800498b3013c0024c57809a001262ac0250001314e0028023000d31460028021000d313e002801f000d3136002801d000d312e002801b000d31260028019000d311e00080170005311600080150005310e0008013000531060008011000530fe000800f000530f6000800d0005) (ReplayFast.packedGroup 6 0x34b42474f459a4601727a1c09f0f493d0605487a49e7f02843d24f3d81461e9279dc0a70f493ce60e987b09e6f34840134f35824a1ea2799c1d10f613cc615a87b69e5f0aec3db4f2d85721eda795cd3505f53ca609087a89e4f046c3d34f25822a1e9a791cd2900a53c8608887a69e3f045c3d34f1d82321e9a78dc1590f593c660ad87ac9e2f34c40bd4f1582ba1eb2789c1ed0f653c460ed87b09e1f07643d84f0d83aa1ec2785c4a90f4d3c262e087b09e0f170c3d84f059a721e42781c5c70f613c060fa87b29dff07ac3d94efd8e761ee277dc73f0f713be669d87949def1cdc3dc4ef589ea1eaa779c7410f713bc639e87b89ddb1ce43dc4eef861a1ee26aacd230739354669d83489d430b0416387c29dab00e401b87b106e61e9a6c6cd8d1daa25544ab894d1296357c7508ed512aa252c221894c9d431e9405f89371276249c750890b0116243276aced51aa224dc6aa8d51126e3bbc76a8eed1d4224a44878d7f1d0a350c6bd8d471d3a35e445087db11453bbe6a889371daa1e9449189271dda3a826aac921124e35547504eed921602144864eeb9672391c59d4ee98f5e20ec2994ee782261e9a772c1bf038e3462771c08f011a3462770c7a50a760ebc6ef4edf84e6196c12c4edd8f5203ec06e8d669db71ea406c812d1c053b664e784b713a13a7674e88b49aa3354449f4e919d222ffa76bce9117f93b566a889409a87350c4704e859d0a23c2769c135097a1ea2768c7b10066316c0ea4ecf8f6a15d4337860a9d9b17143d84ec997b22f6c76482f50f6d3b2e3da826f04e61ec42ba86129d932f643978bda9d8f2ba40ff8aea9d8b288428b8a229d872ce431c8b3a9d831ec40e98c8d03a93afe25d813d1a3e3af66978d1c9d7729746b18a5a9d7328bc5188a21144628544028a0c9d6f14043d64eb584aa1fac12f4eb383ae1ec2758c7a501421fa404f4eaf81c60aea756c7b103b61f640eb4eab9ba60c5a754c1270f51399e3d981af050a399a753c6350c621f12752c5e30bce376e6ed87b89d47098c140825e9ab70bc407982d89b0f1e241bb4d638aae1eba6aec285050e352e1e3842c9ab31ec46618ccb0b81355e11d86390f6935860f887b29b07128c2528d1a9b0b0adc3db4d3f8f5613f441884f89a9b119427a4d418bda17a468d4d4595d2082c5754e9f9d3e35146a08d4d1b1e25f469f8d851b0635846ab8d591a9625744a5895f121635746b1890d121625344a588dd11be02441fb87a49ac7239447c8d63121a253420888ee9ac7241c47a8905123624bc6b189429b07360c48a8d871abe24aa6c2cd871abe361449789451ac2257a6a2ce8d13493a7e4dc89b71d3e269c6a289a89d3f363c4bc8d971b3e354e74689a29b1f363c6a98d51128a3a7c6c289309aa7256c6a8893f126e25644a687f51295354674f892d12563574750cd8112213a7e6c08d83122d36066c08e9f1d4235446a98e9d1ab53a866a188e29d3f3a144794e9d8f663a74459838111613a763d488b3009622c274dca691a6229aa74ccaa31a5e2a9274bc7b3156207145594e9596da1a0c5b74e939d262f443928bce9d271ec47498bcf0e4e2f42749c7a7179e0b9c5e84e9197f6397c5fc4d7d983634e460e4e8f984634ec6124d859b06246c6c28e851ab223da6c1cd831d1e350c6be4e8f9d0a23d26a1c8dd0f56237c6a18deb0f493a364cd84a70f5d35b63d98a97152a35b40cb87b69d17055c3d64e898f561d1c743c46b09e93a1647683c911dd3a0e3dc874709961cfa740c66b0cca1f1273fce5f0e660c5273ec4fb0f5539063d2827104ce39046ef4cf599fa33d435a4e7b87b20f6c68d4e7997660b145da4e778d6e213435c4e758c121ed2739c4f30f5539c65108a230a4e1eaa737c15f0f5939b641e87109cd70c443dc4e6987e2154c2164e678f6636ac68e803f1be939963dc875f0d461cda731c69b0d3a346a730c4990f5d397e3a987aa9cbb10c46668e5b887a347a687c40b0f4933a601a87a69a0b34146748d0f0f893966150829f1a31326e2e985dd1a3d32766978c9d193606aa72bc7b50c1e21343084ccd886233342164e558c161ed2729c45b08ba1f12728c6e10dba1b6c36f8d1f08aa115c3e24e4f97661b8c5da4e4d857a1fec15b4e4b8ebe1d8c3db8de90f5939262cd8d1a9c8f191c3208d1e9c8b1fe40924e438d4e1a9468d4e4187561ed271fc59d0b8538f60f787b29c7727544f54e398b0238de31688290c4d38d624887ae9c67184c3da4e318c5a20ac3154e2f8f52380c3fd8de09c5b2f8c69a8be49c5719fc6f14e298e76211c3a04e2784b2204412a4e25961a2c82711cb791a662dea70bcc051c2d3886148830a9c3f204c1894e1d8a161eb270dc7af07ce1e0c2994e198f660bc40f74e079c0e303a70bce071819385636e86db0f89384e36987b69c231ea415582a70249383e1ec839c9c1b119c68f4e0b8f520bc46f04e098c861f12703cc091a6e302a702c5f91c0937de3308df69c0b17dc68d4e0382521ea2700ccd519be347a6ffc5850f6d37f666b8d1e9bf71e9c41b84a89bf31d5c3ae87c49bef19b433b87b5041e095a6ddcdbb0f6937d63d98df3101607ba6f9c1f30f6537c624b87a69bdf0c3c3dc4ded836606b468c4deb80ca0ecc3da4de98f52038c1768d6699e3188c67886289bcf038c1594de58b02)) (q (ReplayFast.packedGroup 6 0x11a437886b0a0b311cc7c650578e2a1c4282ac7a5005e031c79e50538f4e3b0480b8f24a0a3032c06487c2a09f20e47b1504d8f8a385438f86b6a09712542498d1aa0931ab43dc829d0d521eda823c0df1ea541160778f52999f333c66a8432a0871aec35c8571208311a468f4cf98d7233e4359503f8cae197c70a503d88d23e1a81dc6930d2a346a81cc56d1ef540de0798e610f4d40d61dd85132067387441a8f82a0631b7c3708d1e9f473e8c14887471dd940be69e87a4a05b358c7b14e458f5239146f0502b836e022480a502982e205dc3e15027830e3d6a812c029011203c479b50238a7e14ec3d280871b6540867c9901f828204fc68c501d8a9614d47b1501b82de3d8a80cc0dd1ea53b9e14d82991a313c8679087fd1dcd405e09681311a39393672687b6a02b00ac07e8f36a0270fac6aa501184fa19bc3da500f8392072c68c500d8d3e1a8468d500b89221eba804c5d303fe1ec27a0c7a51e821f8c79e50078f4a0314802c0631ed5400e5c98ba8a0032e4c5d24d4397122d946a14fff967e2d427fecb15165d3fee58a8b289ff32bbc5824e979d2e2b627fbcac515b13a665628ade9d373a6c74c4cb5944e28ea7d5ca2714813ece7d48a109b4327ec5084d9d93f6285a6c4cd8913d53a3674689c69b4726b44e34ebb9d1a27027dbc9ad13813ef67dd8fbd16a53eee7dc8fbb16813ee67da8fb916553ed67da8fb7162d3ed66b68fb5160d35b66b68ebb15e135b674b8d6d15b53a5e74b8da31b3a36845464e979d2e2b1a6d1cfb11b463ecc5294fb19f5e3ec451e4faf9f5a3ebc5144fad9f523eb45094fa99f523eac4fe4fa99b123ea44f64d899b2236244eb4d919d1a36444e14dad9a46310c6d68cb49d1b366474689ae9feb30fc61e8d21008a37b40134e0f8bf20e8c69184d50786383a748c771090135f63c583869d271e242624d818f1211826c7cd8f1b013a166c7893b1d0a3a4c4a94d999b1e36646be893c9c5b38b47484fbf9f7e3a427e1ce2d1f853fce7df8fc29fe32ec45e04fef975e2f027f6cbb1177d3fae5d78bbe9fd32e3c5cf4fe7971e2e727f2cb5d1a8d3f8e59b8b4c9fc32cd45a64fdf966e2d2a7eecb3516953f6e5868b229fb32b9457d4fd795ce2bf27eacd8b15a135ae5238d6a9fa729246b54fd1943e28ca7e7ca1d14653f3650f8a349f9727cc5034e9f9d3e278a7e4ce9f13c1360649d8d989b1f363c6c089129b1f243c4944da9982636a26c6cc111b51365e6098c169b3f304460b4fc79f8e272a6a9cfc713913a7e7e38e9f1399366e6cd89b09f8f3f1c6a98d9f1b2e36346c7897a9f8f366c4da4fc59b3626ca6d4cc151b51381e6038e069d232fdc7484fc397ea3a4276bcbf31dad3f065f88ed69c5b2f347164fbf979638b274ecbc91d393a565e38e9c9af32f146bc4d4796d6351a6bdcb691af5388e5b38e231d2a2dca711ce2316fd3ef659e8fbb964e3ee65898fb796063ed65768ebb95ae35b674b8ac29b172a4c6c54d939522364a6caca8f1b293a665458d9c9d2f368474b8e99151235b454c4e999d322a9a74bce97156935ae52c8d6a9b4f295c6d34da594aa369274dca511b4536867d98da11d36293c75d8a5e9d373a6c5364fb394723ec65128faf941e3eb64fc8fab93d23ea64e98d89937e364674689aa9b3325447424e8d9d263a346cc8d9112e6253c6c44e8d9d1a2672749c9391afb243c4924d7f914635fa747c8a11afd36a66d48e8f1afa3082747ce8f185136a66d48e931afa307a749ce8f184d38b67168be11d262f5a716ce2d17d53a7674e8bdf1d262f5274ece2d17d135e66bc8bdd1d262f4a6bcce2d17cd351e6a38e9516ed351e7118b829af735ec74a8b749af7388c5c04d439a863a545b84d439c462df26c5cd8b1a8635b45504d439d322aba6c5ce971579364e6c98d8b1ada2a7a6c5ce991559364e74b8aba9b2b36546c98d6d1539364e74c8aaa9b2b3a5c55c4d9d9b3a36546b68a9a9b2b3a645544d9d9d2e2ada6b5cd6b1b3a3aec5334d9d9d3629d26d3cda71b3a3aec5324d9d9d3629ca6d2cda51b3a3aec5314d9d9d3629c26d1cda31b3a3aec5304d9d9d3629ba6cdcd9b1b3a36344bb8d949b373a344d04e859d0a366c6c98d8b12e93a16746899e9aff35fc7428d431af6351c6bc8e9c9f4f11b43d54fa586de3b543d24fa3852e1a5c3db4fa196c609c45b04f9f9a4a03ec06e80d29d9709ac7654f9d8d06192c12d4e519a4601fc035805c9ca71b6c36e8e531ca13e6e3af87b70ec61d946f387ac9bbb37743dc4ebf897204ec4a6894b0892110c75f80c50f493e661748d350582080c17d4d3b85de34ec141833d06913e5e3d28407104e373a7cac7b9062620541874f9386161ee27c8c3150f713e3e15987b69f1b14243d64f8b8a0a1eb27c4c4f90f553e1e27b87aa9f0b13f43d54f838a0e1eb27c0c5030f593dfe69885609efb089c3da4f7b9a4e159a7bccd350e613dde36787b69eeb1b5c3db4f738da21eda69bcd370ee93dc669785989edf1b343db4f6d8daa1eda69ccd3906893dae05287a49ed310143d24f6788061e927b2c4070f493d8e29987ae9ec334ac1eb4f5f8c1a1ed27aecd490f4611fa7adcd2703013d6630787b49eaf172c3d84f558b921ec27a9cd2501a53d4611487b49e9f08ac3da4f4d845e1ed27a5cd33051d3d2611687b49e8f) (ReplayFast.packedGroup 6 0x3acc4048f0c9da33b047688d1ca3372d1c5dd8b59175635ec8ccd1551731465e1788d66a32b14f43908f04a32720247a7519181c236128c7c2cd0dc61eda8c6c3f507e6346a8c5cfa70d61462626c91878ec61d0a833d0670aee1ec275bc54f1d6d38660248e18a05f14ec1d78f689bd737ac8175185a21e34a468e518389a21d243a151818d6a20bc35d517f8e923bd28bec5811ef545ee3a38742a2eb16048ba51798f523cd43ef8ea8a2ef1ec413b9060a073166c81c51758b063e3a8b9c57f0c4d45c60ba8d66a2df1a443af8742a2d71a448b5516d8a7214fc792516b8ebe38143a15169893a1ea267dc7b1006a0b8c79c507b9eae41ec67d8d1ea2cf0fb48384c6b9e7e31ac79e5165939e274409d813d1a39396e21d8e5aa2c71ec40c48f10a2c302ec05e87c2a2bf012c3d9515d832e1eca885cd8f1b32442c49b4d438f52036c0968f34a01b403481c50978cd219d43e250fb8f6a43ec7af4ec99d922eb47f89137212d366e6bf89bd0f521e9c4d490d11b3627144ec4fe59d92425a7dfcec91f7d3e867d08fe49d1f3a3c7d08d429af33b246bc4e239f42388a7e2cd7f1f893a6e8558e9a9b2b42ac6ca4faf9afe42fc7d78a409b2742ac6c94fd5a1563f526a9cd7f1aa5456e6bf8d9a9d1b42fc6bf8e8c9f8f35fc7e34fb5a17e42ac6bf8fb516513a5e85f8d7f21563a5a7d9cd7f217e3eca7d6cd7f217e3eb27dcd0bf215635fc7dc4d6da17e35fc8558d6d16093aee85f8d7f1d753ec66bf90bf1f61456685f8d7f1f5e28ea6c4cd7f217e36226c8cd7f217e36426cccd7f217e36626c7cd7f217e363a7d4cd7f217e3ea450b4fcb9f923f2a7f9cec91fe538b67648e2c9f873b247e14e9d9d923a7274acec91d293fa67478fe89fcf3a3c7f34d7b9f4235ea6a3cfa116be351a8abce8f171545567478b8ca2a70f841f28d1aa2a303847a9514f893a1eba8a6c0e31e29452e75c89f513fd452638987170f89451e655837d1cb9451629285211a3d450e8988f4b0f853dae79d87d71ed53d667af88491eb13bf63a28efca2831ec40fe80311e1d37ae6f587aaa27f06d40dc8d18a27b1ee426c87631ded44ee3d583ad0a4639ca89cc94d0886252a89bcbbb177a393c5d18ba6a26b2ecc8878bb4a26742fc6bf8d911c76362476c89bca26307e40fd87c2a25f36ac0c88f00a25b038c754512b95aa1ecc57b8af922533b1c56e8abf1591449e5798af51d8e2afc7fb51259c0e3f0470b911aa2473e044208eb69f3b1a0c7ce825f010e403a890c25f212206f4834511f86821ee43c087ae9d3f1b8c16787b6a2331c6438850bd8ade1aca7e4cd7f1f9242f44dd90d922323a7a85ecd531d3d436686889a69d1f2e148248b869aff25bc7d389709d933b243d950bfa17e35fc7d28e8ea17f1e9c85f8d7f21b21e941b88e8ea17f1ec4747803b1afd42ae85590bf0f613e865b18b61223a3e8485e87b0a23b43c43d2511b983236a288ccd9b1f8d445e1f683c11aa9445617582d8a2273b644d44cef99de33ec315511195aa2b72887c6f10dde347a886c7610d461d0a885c94d017e252a884c26b04c1422684487aca20f011488151058efe1a643a1510380523cda67fc433197a10b2679ccf319fd44063d88d1f208615c467e8f569a7b34f41d78f48a0f31e9421e836b20f243fe4128f64a11b1eb41dd908ca1fb10fc22087c4a0f341e43d250fb904e38ca87cd0f5104a40f287bc2ed05b140f63d58511207943d63d5851108d239f26fdc7a70e4611ac6fd4cdf9dea337c7c450f383263d6a878d0f10cee09e43d850f18ce61ed2877c02d1e6d43b664a82411a3943ae22384450f893bf63488efca1d30f1c28650e7840a3472872c327062d42b603390aca1c71d8c870c3c70c45437e5d38bb6a1bb273c09c89d09d0b3b644de8fb69abf2c645968b429b1f363c6af8e84a1b7018c80b50d99d1e3b546bf50d795e643565648adca1a72ecc3788bb4a1a3273c09a89d09b0b1edc6c2880b1e5d433e5ca8ba6a19b367c6c650cb93ee27fa864c6ab2185431e7c18cdb1d6d43167198cd31ca9430e2b58f7aa183070c0de8d18a17f2a142bb8a86a17b2d848088b62a17728842908a22a163143c85850b988d21b8435850598f5a144482c50b79bd60ebc79f50b5929a252c06280c71a3942ce3778f70a16314543e250af96622d1a856c05f1e8942ae5429067150d42a60239024a14f06547ad50a5998632ec21750a39ba218a2850c26b04ad427e2328d1aa13b2eac5dd509b850a3ad284ccd571a39425e7f98e951c0e3f046cf8e171b1942562358f0aa127144c68f509184b6203c12b508f89823c2a766cecd10923c0a67fccff0c5537f61e3862919e237f4219508d8a263e0a845c3ad0c29422628983bf1f05421e1d18d5499c31acc67086baa10b1eb423785111f19420e6728cdd1f19420621b8829086141fe3d8871920fb15d483dcf07198e3d5a83cc36b087a343a83bc7190d1e41aa83ac43b077a10ca839c7b50aea1d4472a507187863552700c43d1c0141be3d68477078e1dac75b506d8f4a10ec1d48ddea0d740c48215035a06a1eb2720c1470292359a767c7b50ea23b3a6decdbd04de10ec7205069810e022468c50678af2062c3da50658cb2198c70a506398e231b479d50618f620b7c01a8f38a0bf3c6c3fc8f18a0bb021c0448ee6a0b7))) (q (q (ReplayFast.packedGroup 6 0x4026574900915d548865d38b4324414ace137929ca5630b9c956519d806607f48ce52afa3322eaa956c6df0d754aae32e8614a55332d474d4fa59f4a00ec3d352a780763da2952cffb1ffd4a8e510816514454a863d2806304ee3daa94fc2850106096294ec2850106097294dcd1b234e3dea94cc21d04a94a5e33090f104bd442e94a8937227236426ccd2951b32442a94ac90b1a9e243292eca01142a4972917d22f0f5d4a4e8788ddea523455c570528f8f6a19b41d78e74a51b09ac041825aa51716742d18d1aa5131c6435d5287899a133c68d52858f6a39d442a8f5e9b3344e46cc5283878e18ba7b6cdd10c2e186467f4e139c26213c7b6528181f203dc6e9506f8f5a1564837521584ca48527a0c7a501723d02774c7af0a763ba293fcda5145628fa63ecc7d1a3948868ea8b949b4f0eb468f4c6f9efa31bc7a64e239f8e388c6bf90ab217e3eec5ab4da59f8e36927decfc71f7935ae7e38fd1143635ac5178fd514863f646d38e2522ae3f745708fa115ee3fac58592211fc93a6e7e38e9aa4fb3f1c6d34fd39f8e3f4a93dcfc71ad53a5e7e38e969adb3f1c6b6527987be198432a527788d2396a922c725248a1ec293ac1ff1e1949ce6f58d5509aa1eaa938c08f00863cda86dcf4d1e9e062486d526f86320c6c9144d39863634e27a0c7a5005e3d02936d23119f2339468f51878be6461a935c153029a359a630cc6118c63a2a934c0e3057d499e3dc878324cb17cc77b50cb945e3ae476290ca99a7334c30185ff20f5463e8c78e9f1a39498e73582d51bdd49868a287aaa4bf273c26089d0a17742ec3d5525d945a27d46d0525b97222e528c2ce9f2309496617087250f61495e3db8f6f10b23dda92ac55908ee1432929ce4f176d35165748aeb1a8a439a928c74522dd493e6978d1ea30b463c8c2524d85d60afa87dc7b50c6643ea925cae919362baa924c7b305e6012477f510d89964432923c7b705e6379a922c2e70e361e9a7e3ca4d240e292a7f4cfe91f8e490c4e24fc79f8e2772921c9cf13a226f440089baa41348243d95241841e428291fc6b110b21aca91ec449089e347a62bcc571e4d48ee1e38cfe991332146448f48a47332546478f489b631e9468c90691b6148de0c78f5aa46b018c7a18c731e91388626384d109a61eb43dc8327041e0cfc7104de78f6e0c9c6f352338f4a09dc01a8eb0a4631ad442586b8a45f134c3d5522d87d60fbc68d522b8f6601241428efea45304cc09787c2a44f0e946aa52258c46214c31252238ca246cc12b5221963a2eec5988bab168e47bc8cc521f9352368c3d389d913b643444dd8fb6a43b09c43d85213835e484a90dc54f07ba10ca90ccec31685382631e8e08a42f35946b350fb8ae643ea90ac26d0f85484e133825ea4232edc74e4fcd8e9634da7e8cfd11f9a28845118a19141a20145054d958e8e1aca8aacae915d63b1c2ed87b09a8f351c8aa4fe79a8e3f9a6d2cda51b29354e6a989dc9fd33f1c4ef5155a2aa3fa2907d1551735362e7118b3f16ad3ef674790ab217e35fc7de4d939b2642ac6c58ad2a41b364c56751579b262b32711ce2322ad35ee5ad8d7aa41348243db872d05f21ea2905c76f065e1eb2904c2f50f65481e90387ab0a8e05bc3d252078f4e150c3d551e9995247a28f5cc4523d5471e2be91c6a38b32948e2500d994a40328fcc5eb23f147d633691f4a3cb32948f251e18bc647828a3cca9228d441e0409106a1f343e43d550c98b3a43226d6c3dd0a9610fc218501da03a1eba809c4cf074e404a80ac1bb20293abe3db83271d5d30f661e8daca3e306fc8f851d9808647628d1c2992345459e2fa9166a33f2ecc5da8e79233d3d667ac87b4a40b13241d083b71aa93b3676687b0a09f413c3d75203899e0ed41d090129b473f146d15005a00a1e928efc4c923bd448e89187aca403169c2d28d1a9de71d7c77951ff8aea1c647834ef18e923bc28fec7631de147ee14982951a3147e63c19182a3eb0ebc8fa51f79cb23d6a8fac5750ea218528f9c5750f613bf63dc85e30ebe3bf2744c7ab075e150474451f1852643ca8f7cb591af547b61728d38a3d73b9c87951e9a06211a435a51e78f6e1b7c2bf8f72a3cb328c2f085812389478e3a78f04a3c31d242659186a3bf0e9c8d251dd850a09826a7c08b1a9e1e927d0cfa11fcd476e2cf87b0a3b302040789102a37f47048df87c2a23736446c48e3b21a226ea8e6d1cd1d861ed28afd15f07021ea2801cb9120062ef47e18e072236385c7e08e9d176e2ee47278ba32001475e5a191d5a2ae2d5471151d39c2a39da8e8c6e71769417e82f87aca39f181430386b2a39b2ce41208b3aa397314462790b522721e928e4d0670d6d44de5c88b95175a3fc47f98e072236385c7e091371d2946fe57491bf15d5471e81d85691ef5471673191c38ade3dea8e0caeb15d2081c3d951bf84121eca7ffcfff1d1d46f62d28d829c93168472451bb8cba19528dccf8310663e2a8dbc3e3074613248d24f6b9ed61e928dac46b0e361aca8d9c1c50f6546c66488d1ca35f1eb45058ec5235b2854515510b8f4a248c88551ab9f1e322c79751a98f5a33fc8638dfca34f17c42fa8d1aa34b17d41e28d54a34708540c381ad21e53ae65188eb9141628528d0d0311ed9467e16587c29bff28848a28a22a2bb45746ff519d8f62) (ReplayFast.packedGroup 6 0x49729d2d1d527472d0c6d2cb2516594e3e6e89031271e347a711ccab1c4535ce1078d729f5f3ebc6d2502fa05e1e929d0c7190aea1aca99dcb3126753d567aa88511e114e7e58d8b2516594bd65928b30a61719fc9854f61877a3d8288dce5b22363972738ca21144639c497a51738ed6424c6e89172a73b3f749cdcb311f422d1c9ccd1ef26272e843db8b911c9e4c4a84ecfeb21394e5e94593011a3547d66e891f49c7738ec6ce52ff995a4bfa9cac9f522b14e4e1079212a52b19741ef9294a7234d8c7fe538f8afe15cc7b84f1f8f5a1dac1e3855908ee448a78ecf1d0fae3c7a6cdcd9b25c1487e90f92e0a5cb2bd4972535d8e32128c252928b26b94e361ee854f26ad4e2e80b8f1ea7134dd451553878f5226f48688d6ca70b099c12e532ba3de47546a392c2a1df44fc8774d5f968e2b748f78af31a8e357c9614e7b9cb639ec68750d7a1ae4caa9a4c94d12964d2485a4f338f6200d413f82e51e654e0e7d386b8a703152c9bf52e98ea24ba2861c4a31b064a2c861537f907e3d8a9bec83f26ad4dee81a90591a3d4de66968d44a6ef43f495d53759d8a283265accb51d354dce3a8936ea6e334bc91e536f9e4e3e9c359536d9442288c6bfc1651afd4dae8208e769abf4b946af91d4a6d328845118dff02d2059475e53679442288c0b481651b55317e62f8f3ea62304bc9885365a41e2eaa65ad33319694d8e56087b10f662b547639302a5db4bb47b453618f5226f48688faca68f26a43d387a9137a43449a3535f95ba4d329aece6326814d1671d9344a6b7290c93e53599766463c5da5357898e14ec7b151b1a41e44da97dc7b1006a4bea62dcc5b23614d564ec92e09e673ccc79c516383ee458a9a9d1ef16864d468cc91d5226d4d3e1d39116a69b2bcc972534b813a02d29a4cd2d24793cce0ee8f329ae335c481853479f6e38ea9a2ca011ad54d0e76a80351e0d445e2649116a68320fc388533f907e44627a3c4730dc211a42888f46a67b3f8c99dcb4726733e848f79312a64b2bdc7ee92a71f422c747f58b3126494cde71d8a00a66b405c70153339c763682998cae915d645542eb87c49c2f35e476bced71c2d4cbe5658adca65b2bcc995d2e516314ca6574820515d5449e89392e4a64f15d49445325a3363f92991c7450e854c8651f8da4a63f24843d2893722723eca98ed1ef1fd646645d58bbb26373a548925315a62a1ec288cc68f22314c6686b92e4a62f44c498acf110fba3c3a7d8cfb11d354c4e7f59199213b42747f252cf97664b3c5da531182d63c9280ac04301024052982c5750e324c12987c75120ed4c366be8378a21b1d24886530b8cb6167c32a4cd39ba60952765cf7f0f893b3e13787190ea23b3c76583a72516334a984cd1b20270f0c8094ff98aea1c643a886b29d2f3a5c6b68ff9260f3b1c55f51838d461e043af9182a60b11a435e53039fee3fe2980c56b22f94bfe6538dd1077a38aa97ec6371eb14bee3d8826f1e714be62b986bc9d0f1eac3a88e869f833a6c65a92b994424ae4511525397422e5c9298ba71f814bde1b4843d1f2d3f065de8fc09c6f15fc71b52f58a3a1f12979c5751ce9489e26b9226a5e31d643e252ef892e1eba976ccc31bbd4bae1d78d4d8ea2353286bcad50f661ec45608ec721ad4ba683f9076a44f0f1491352dd875e4b727ddc66d0aea3c1a6bfd2b91a3949462f19250a24f2b543d98acb15ba449a77cc6811df142fe5ca921197762e9c9089124a157385435c52ad8ae64ab2747c56f1ca9388e72d914706fa446e4148436a52b480433f86549d9311cc68f50cd9d2e3fe27e0ce9d1f863f047038e17219948961e3876b2449494e3db8ba1174e494a92dcfc11c2d3b4e7698f78a5874b0c907925b1d914ad695a92952235400e9619002a5834b0495a92951c453ef69609295256a3ef27e3d2c1252a4ad47e38e8f215642fc6bf8fbb16a135ae96092c31ad544de9619136a5cf4b0c7645133a56a4a548994fe5a5863f927fcd2c11ff13ebe94a92b51f5d3f6e9608fda9c4b4b047124e8da52a3a327dad2c1252a4ad47e38fb49d2f4a5495a8e969f674a5495a8fb29f5b4a5495a8fac9f734b0495a92951f8e3ee275dd2951d753ec694a92b51f61456694a92b522b1362694a92b51b11364694a8d909b1f4a546c74e3ba56a38ea7d4d2b5252a3ea27e5d2b51f953f2695a8fc913e62822703d2c31c0d385e9618e16a5cb4b0458452e3a56a27c2970d2b513dd4a9e9608b0aa5bf4b7c3d892a71e214b7e33683711ed14b763369072a5ab1ec429d8ee125aa3e5a7c8c7b91f22200c77752db87ba396c20752d984ae1fbc12f52a7a1e24a9a96bc7b708e21b8470950938a22424a96acfa521e23ce27fac02d011e3fd2969c02d24e14b467718254a0c31ec413790609adb4ad4960929515aa35b2892d2c31f864492967d18f1a56443a966cd310f85462e7d386b510b6462a965cd2b19354b268c78f309b2b11946ca4fab9f563692963c80d1e6531fe63f8d1ca58b035c06a8f52a5874b0c3db8c010eda300a961cc012416300a960caff25822bfc2f38b00a5831ed41098b009d73286c75c4e199c321eca95fcd631ec54af63dc87810d463bea95dcddf1046373a95cc51702d21eb26acc7b11ab2332c4288f54a56f128407a87a8a56b279491789e6a2971eb45068a192295)) (q (ReplayFast.packedGroup 6 0x44967e1912524b6509c6cf4c858772355288ec2732239437624b80f50f4d36a633f8da8a2cb273c4e891650f4e3b643d490dd1909499e3dc875f24cd526e09880411c89400e5cb9002a93319fc6eb83270f5a0f1ca3e54978d060a1483a5495a2ba3e3aa49d28b238a346a800cba3172e2e9c5de8fc31b3e496c74e90011771428e86390a2a92342c42e88d68a91f0c9c6f7548da1e24b62873c20b21cd4e5e6df9396a917131c3d68339064a41ea643ce3d190e3bfaa27cd63289d52266e992d0a90f19fca3e54858e361a3ca3a54839c4a3f72a40c26f1ba65022a3fc1791aa151f667f8dfca8f7036468e5479a02e04aa841cce51c3a420aa3bd06904ad51d623386e11ced51ce7d39018a8e305d476e53f18d264fc2a37c94d08a2252aa36c54b1d4d41f683e87b0a8d7026c05a5469a2ba48aa71bcdd11c6e347aa33cd491c25383681886b9255a3832666c431199a35c2a32d3312699518e21a882d085d392e3b18e4b02ea1eb28fec7b909b247f2a30c2811be950b6a168d19008e37a2642c1371a39323e6478c849b9705d46e5545f808238f2a2ec2cb058a1f0a642cc851e61516e771825c9de31ee42688ef0a8b341a412e5457865a05dc69d54558d060a148d4545382c244c2a28d06904de0982928c4d124a1477e1f991dea61336fc984542d81fa50b2a27cd49095e359aa26ce85289743649aa5449817a3d2a7c0cf811f1621143d651d1a3a22eca84dc1c12135511e3c292010ca9333e67f8ccf221d32366428c8d1ac1511619f8c8128530a84a1454438786188a9f1cb3126b64f8a6b8c6db0dba35c2a20d15f009210b2a1fc75127e950f68ae8d60a877088c10f8eeea8731eb419380e31d1550de1939268a29b1eb4193914ca86b27fca19d1ad264150c616f8d5a9d0b368c9aa8e8525c1352e2a78d4aa85f32146468f12a5a30a14968542d81f63462815c047205550ae34c9188a85341a46ea53f393ea27fc9f987aaa84f0d043c087b8a84b28ac93e5423a48a1a3c9a054219b324e3449153bb8f5a1dac9dd53e3a2ae4f8a6c6cca908d23632817c7a507ca40baa0fc3dd26f93cf601a826f1e7945868b087c302e602d2819d0330f5950768f78ec3168d4a3e429928ea8372bdc95353d5965a4f52a0cd2a91d8a1eaaa0bc7ab1f663b149544f078b7e1c428f9d1f31e0d505613792d8a827454c9be54119a8a34ac92552858ae64a128d7c9ff235d36a61e38628a6bf1ecc56a8ec726bd43ce0de90f29c0f381c6d4530b8f0a0fc4985540f875e1e9299dcfdd267541ee91784d11f25337e66f87aa9f5f1eb42a684c721094dd61e0842ca5fb1d4497e4fab9f564dd47d752fd875a4bf2862d0c520f638ca711cca91c4550365a18d7aa81714dc6ef540981064772a03c7591f9950169068ae0a807111468f5401968a35ea9bcd379249539460a08e5099bf0ebc29d8cdea7ff3fec6c553fd82da34e2842c7ad08de1444842508b8c6e422a680cd0108594fee70a87c50e3a1ada70ec82b1c394fe677191dca7ef0eac31b8614a73b47ac953939ca7333e849cc53f59a3640ec23286b2a7e736749c44eb1a1ea40f49038deb1d614fc62b7917ca0c31ec40db90609b1b131c84984fe9b3f367c6c64cb5996a4d8a9eacb47168647bc9ea50859c3a20ac84253efa35e4c829f6c94d247a252a817c7a50cda0d9c81753eb855a0a9c7c953e990323bba975c7ab099a14ec97553e7a04a37529e6c31b27994f966c78fb6a7c72b849f0caf725c54f7e5928ffaa7bb083c13392d8a7b7374c6ed53d980d63d129e8cb97174e2ef474a8e2d1b3e4f446c64d938f6206bc9c982671b2541464a69051129535363d584cd1a994f5e6bd8d46a7ab475496153d3972e2e9c5de8e951c5a381c6d493d19dae35e45dc9001972240029e7cabf278d4f363d28221044a0c648b08f6aa7972ccc5a35111a2224d329e4c7691df14f1e74c92e515aa3fda9e2c7ad25a634646e6c1411b994f0e31b862a9b9b1eb40ba8dcca7833fdc972522787c2489a910d221176d4efe5d9918517694ef63b191049ab3468c6d98d189fb7483c89b4d9383ca4c52879c21921e5436e3da827721b548d63d292350f69471e6518ca5238d3f4e7e98d92a4f749ec6c94fd59fa63f526cbd27b1fa9381e7038d969b3f381c6cf52a7a54e3f6a8f5d2a7163d4b8e9538b1c9aa7354c9714fe99fd24b8a93eca4524f94b864ed92e09cf739ec3d25357a6ae1eba9bed37d0f5d4bde97b87a4a33b46743d851e9995a47a28e2cca32389310662091eaa01b328c80651e38a8a478a9c6d38d0f5d4d3e2f6934ea6ff4dfc3d752dda5ba1ed295dd2bb0f494afe6a792be9c27384c3db4cc399863562864c5ef219135de8af8d76a6a347bc9a85383a706454274dc02f017204c401e8f22a72b4e5474d53979c864e5a946c20f25194eee23a8eb6a6e325344a5937121694ee6107826b21214ede2a7937e9d6f1eb41e38eb6a76b06347ad52d383724b4a6a6cd4d0f554ece09f8141227d4ec62a78cfea75f03c40778d18a2b3456474d5353968e2cb49a952b3835e09bc9598815253d47968f28d82a5a703c496952dfa5be1e9298ecfa1168e4c728f1c67123c54eb633d90b0a6372eec5f7931aa75728dc99053a99d1631a478a52dfa5be3aca9d3ca2b1f5533ce6798d1ea4bb083c9c25389a712) (ReplayFast.packedGroup 6 0x53d2ab3c3a322cd3d8621d86371ec138de6578cab19621dac71b556586ce47faab1d33f0f61486e34183c72435558624e87a92862125c3d35537852254daaafcb251d862cb45a38b432abb47bc8ea955b9a8e3f6a810d20b0ebe40843dc55598f620b7c0d8919c9e7f125c3d74ce98f4a481c29c8ce91e7d3e8e7d187b6aaaf27d43d58a151b3a2834aaad421268d553e95c954ea94f2eac7f694a69e1f0624787521197564842aa9d4d52aa32c649bc934ca4cb1ee4797920b24c94b7e8c79288a81f3ab4a0792deaa9f3b146ff87ad1a524a8c68e554d8d1e46d2aa5d1230f5d4c063529300aa93024c0488f7caa8f1ea475487e11c05551624b87aeaa87125c3d754bf878e1daca5f5541878e19fc2a783f1086554fe12c8683244946be3d589f5235d54f691784d11bb53bee34c8efa9a6f1d4428a86490dd234daa9dceeb1a52426263ecc7d01b63472a9bc2df2a6d54e690587631c3d54de0d89114a3eb36fc8fa4efb8e8e3beaa9ac26b2a3147660e591d8aa670a846e955318f620b7c01a8ec0aa5f2e8435f8ba2a3e71ec432d91f2aa5b4adc904883d293554ae107833f299d54a6235871b19f1549e72f874521ca083c3da4f1b87920f1c78d512fa25e34727f2c49728621e9a9cccb9116663f8ca689398a9a72c645998fe31f423faca698fe498cf319c82f4ef38ebe3bcc4218ef6aa4b2c64a6a5523a3aa4f7e9ef8b44a7d31ee49f48e6aa647178c34c9322aa43412c3d3551f89a214ec816551d841e528aa8dc175009204aaa8cc7a51b8a52ec68e551787464aea896c7a905da44b2a8ac3a31a3553b63d894ed1ead544e6e792bb2a233e943d853898f7238147324ee5827e050477252b581e643da899d133256a1e9a905d20b0eda1eda668ccaf195a4fb266bccd719a2518a6a9cd53139e3fa48ad89a9134e1ffc4e84eb18f521e9c09a84c29aeb1ec47d28d7498af315c3d3549f84de527a767cecf0f694b5696a87a4a38746f48e1547ba8f61ea27d5cfab0f5552060d79480a85b50b43d450f9a1f23ac294ac5df252936266c49388a9833624a604e4b9c961ea2a09d4130f5d36366588d8ca77b17cc9de53b79a9e4eda982c7512609543e3dc820f067e3e4aa05d40b0f495416a8287b2994332846c1549ba9361ea2a86c6931f8d420e66e90829e7b3cf43d25431836250c2a11c2df28454ff613d93fca5fb4bf43da4f8d893a1eba980c5e12601460e2f191829ddb0a6c09f91509c3f1ee470f8f929df71ee477d88571dd946e68dc87ac9c5338a43dc54df842e537a70ec7ad1c3a3e32854c1c321514f262ad93c8a1e70a6487952278bca489a809c5e52025426684c8b38a997532ca264e859d0a487a779cef30f71542e25287ab1b064a1c1d18db8a2cb0cfc0db93dc989b31346249164a38712946c184a31a82470a745cd630a9e3a2aa05c43f2815415e394905698f731ac80b4c5587e240b2641cc8318aa31ea642c39f19093c8679087a69cff48bc72f87351ddd375e6eb8e7eaa13125c3d750e18ed64382a83cd2d1dd537ce6d58df29e0333fc68f4c7d9d52316463e4df38f6637cc3f08f009c1b1c6c70651db8f6646cca1891daaa0b08140c68d60a4232e44908550389c2137c95d550184d2098c91454ffa0ce3df284ccb3b239a42627e0d1cd1fba3e847f58b4723de46645d58bbb1f86367c92d8e9d176e2e9c5ca91d516862cb458c8fc1224d53f619e828304bd53ee30d861f086948465ca9210a9f3396c68f83bd086953de07987a6a4231edc5d08e4f242153d60208de0a9e7037c68c5005816e4012a78c7b504d601847be54efa0f2347aa76c8231e05315e80b8d1d18ae3782985c5df2615507ea0f87aea63b32545c88b3926395366a6c87b6a8b70a14a2d547b9c8a3aa4020947aa9d7457479854e9a0ce3d2262ccea918b2359aa73d44f29cb1ff479454e38a763d946ef836b075240c2a70c26b253944f638d87190f4e00d43d84f4d885a02fc21c544da89a487a62dcc6f18b63d328fec7b90f0617cc8fe885d227947de8fb8d18a9bf018472854dda84e1ebaa6dc7b71dce53660c89246a9af1eb485884c7206553565998fe31f423fac7f98e0724b63a54a69cbbb175646648f794d19b4a2d22a67ce5f0e8e3e42a66c7191cd93ba63d783dd1dd1532e9aa8ed9243d532624f87aea98f18fc32287c4a3231edc1939190a0072e8c9078bab200553166eb87631f253f1e2b6917c9fff3ed47ff8fc729873b0c5885237830648daa60d389264145ee268917aa97f19fc6f2517fa2fe1eaa96fcead25bd52f63d490171a3a036c8bc519398da464aa5dc0631ed552e60308f6aa96f018468c54b58e8e52ce2f9916ea9631ebc29a85491ec552be0b58f16a95b3cd46a48e4522471eb42a791229ad31ea407982f12935523ea4787b8a8e31ea4178804928e15246a4885cf1ad13d463d2806304ea030c7a151938f6a31d48c98f50a89b3f143d489bd138a5132a55c9ff2296286c8654f5198ea31b47a854a98d0619fc12d521d8cde4872829c7a70f4a1ec401a8c6b20a54e266cc8fc5138a4d545008fa927121eaa988d3110f4d529e5dd94a59d2a44929cecb912739528e13594089aab133c6aa54a1a356405a7accdeb00c23d629fbc66d27ed527e337826b21893eae7d68faaa93b28348ac4f1d9e3a1e9a764cec90a19)))) (q (q (q (ReplayFast.packedGroup 6 0x3f4476289f7140553de24b94f6a2ff1eac1d7917e9f5b3eb4a0c549d929a114c4a54f2983824a7a6b2cd6524121ea479487fd242d539e3d48d631a92539a92ec1af24b935460bc828b1aa15066a0c949cabc70c0c1838256abc3128c68d55dfa36653843d94f559eaa1ec2aeece0522f5576e7fe9218abb312943d753b1a45a4ec2a72c7a905e6038cae7817500925392979c75125e538e62f08e38a003419c2ba90609c531ee42f187631c51400e9078ba31756400ca139000abaf1d4485e55d5878e19fc311556da552456485d956ca7bf2c447fe93dea9731e9483494b8aa970f1caa54f678f620dac6618f66a06b1eb4263854f206946868d087b6aba7338486253f79b7e4fda7fbc29926254b969728ad51fed57461379408a3db09fc0b691eca2572c94587912aab9f1ea402482f322e143b63db8193248d4a0e3b592829ef31b6c7bc4f9da23a19b47ce87a49c8f391c69490ecab9b1d1c9f455cb8ada346a973cb91172a44dca1392e6ab9308e41199228ab8f06dc19f82d89a1f012470550ffa1fe343aae2d4df1cb1570e905875f1c3d425692c82df0f4e150484a526199624982778c7b90bc63bc2ae0d4e51acd4c1e56a87b31fae3f649839156a99b46cc0d794cd0f6156268938b18a94f4664a5352798f0a19fc2cf927909465622908cba11fd6484278ccc6f18da0bf478c4c6d98ea31b47a451ffa3fe1ec29a5c26f035e4a7aac7c7b3050a563a883c49d0f5d546e080951a9db31ea44dd8ed92b594eaea55935a9c7f1c642b68e3eab774474848519781e6465a8d7d01f1bb54d1e692928a98d331a43d4529b8b024a6aa83d5072131322e3d487b71d5e379c6458c58aadf55bc59c53f38d2245ea7ebcfd715aa2b828d6d1ad126e363c90f93f3268e12743d755b593ea52aaadfd227272d334e142808319a546b68d689231b32487c9f99347093a1eba8d6c7b3235a366c9f993471b322484adf87af2b6a1ea43d391af235a366c9f993471b322484adf87af0a9e0f743d4922f26fe1004add87a71a4e42a49d555bba2ce360a8d7d0a9235e374c6228d272b4e1ed49138d82a35b56fc2ac941f0f5556fe3d795bf235a1ebc1ee87ab0a7648bc2a9937ea35b1eb43d38d9b268e1ecc917813f0f561ea46cc892101ea28dc99089f513fe46b40ba87af2b76012488391af1a4e4d2cab38d82a697374c041828526964a72adfd3f3093a366a7dbcd991f6d56f6071958aa20709bc0418dd504b202cc88155bb827e05048604d8d8a760ebc3a88d8cab7348bc1a08f62ab6f0cdc19d87c2ab6b30fc62391ae99a743048548cd2ab6737247c755b18f6a018c11a82751e913c069058f00a2e31ea40719170a64b455c7ec8ae11c4a4c929ddd3bb234d38be0578e2ea9971e14a654f7d812a3df2ad7c5710dbe3e8aa1aca0d13ea28dca1a53aba35e1ebc24e8d9aa35f46bc9d551bb8bbe46ea8d7d01f235d56b64e29354a6eb48b49ba8d1aa27f44fcad5c26f28ed56a651b935aa35b052c0a28a0d144246b29f9d3f3146e4c82685cbef06122fb2686cd0d1a06342c3e255a7a18253826dbc0611e89414e3d3905301de03c46db50bd8d2642f27bbc2550d064892719c7b50bbe38ca7b9c7b71ee6217c7bb55a58f5e153c9bf4ce588d2339428f851922921ae2ad1c57b0ad24a6aad0ca19145d567e37286eb0f89532e2cf94cc9d0b36647e28e852996269c746959da58a42d2963c719258d566e72c9430aac70704ab155999cb2476aacbc65d2b2b0ebc207531d9fba2cc498e5593a4164deaab5ce5b2ad53a0e3b08e82aae336b48a45527a69e128c9004c7d8b3e4462745c431086a0f24745558dab1a1eda634c0d9025a551a80cc0dd2032040475452c7a27a491496387b098b31eb40718c59229a50e46348c7c9def3bdca9387429de73bcc3dc512b95aa48345708fd7225638949718b311fc63e847f58b4723de46645d58bbb1d2a38b46cf8ed71af22edc5d38b9523aa2d0cab88b2ca303462c8c086bb248a3c82ab5c53b2ad556466428d1ea59b2ce459d8237259a531aac7c7b303264922780cd4902aa3adaac5d58b0f5133561e3854f19a9521e2a783c7290d50ae3c0942a99e30f1c33f8cf099ab550433f8cd51e01431e3d6854f078e431aac6c4730f6e1b843478f72ab170bcc6b352c7a58e55faac4c4a5234d510e2fa9442ab0f498473950e98a9e43a2813c7b9064e387a9edd3db0f7136d63d881af04ce36d40c390272426078498a53b5830a4ed2ac2ce5f27054b5e96b87b69f770d9c7dd5583826a12fc3d34e238f6e388cac0c4b5096240c4709545f8f6636ac179945f225d3d861d58f609f773eec3d85563a36606bcab14d5185ee3542787c1f71e1d500e95686bb19c238542a58cff280610caabfd245227a3ce2abec4410cf610ca9cec7b31d8e2bdc5a78bef26be4e727d1c6bb10621ada9cecb25273955c65649570a4cf396482487b924ce1e0c2f98fa2aaf727d47d55579a4de316aabbc18926293be63b385550e563be2abac43b087a43f43a590769df73bec3dc55738f8a1d2c8355217a412485aab8d35f163155bea638b3aa5af1cb496b4df38f6606bc6f9556da5464dc275ed2a31d7a37faab5c3a9257555a61d18f689d5b17e48384fa5818a018c7a14eb397425352788cf1121e21ec47598fa51d5a3d92a7ac7a90262) (ReplayFast.packedGroup 6 0x44a456e8c6729a64aa49a693292a9d592e07182f32b815926b2093a6a4234664908510d8f02178c8865647a0d24f9a6bec53b075e3e5c95d8cb3197635d41bc8d7d1aed311675e8c44ac8b4f84a6955958cda56528cdcfeb2335590e5068a150f5a509493e8c4d2c8327d499954d39622534ab1fccbd19765652accc33f2b314c366bb930d1ae958f62a793a89d7f32ec6e74f078b6a3c1a705c0f31c15402e15782b12b814cd66a493349d1313444fa89ff1dd21ea44de8d9b21a23a249aa89231f8a2712774cee91246402c4d48d989b1f57b46c789c51352402c4de5601ac0226ec3d489370f4a248489c8ebb1d7d58ee3d2892122723a329ebcb251d862cb45a38b4327ad4ffe5928ec327fd584eb098b94ac7327d474b52e39dd62d1aaa8cb4729a24734aa85129a7c244a4971519ba3365292b1bca15264158d6191831f0f85529e6bd94a6ac674d7c9e756319ffa576c5a48d7b1fce529aaadcb491686362c6bd955aa0772c6caaf4ca59946329479c9067207645f2b17ca370f521e9c8688d9b266e555c9904dcb9b961eb2633cabf1d324f1c97194d298e331c463355178a76545a8b4c7b31e260bcc8b44f2382620104791555595925552acac53b2b294a361428083251a4a7c94c911d1cad58b668d91a70b0240e2b15cd4f04ad45fe3d584d122fd30fe61f901f1f3d55aeab587a4ac5344741338e54ac4f2b2c74c4f0399763c0ab12c1b704de4b82aedd5db27bd490e3db8f3110323cb2970c33f28ed3c3e78787b0a22719fc1f8923b8a9e48ea77ac49721521e9aae6ce5f2b993e263d28f891dea380495d4f8b98a2314c3d981af050a517aa64c0ff29921ea272ec3dd1cb946e67c191b929ce3e2a75fd33713a2273c49b8ebf2225571e16f95c6a497492c3d88ec70f6535166a287b29d4345c4953538187ba14dc9c055e3a0ba578a76ccd991db226a2b00c9bb2c013116971917195aa2b72995d41d233148667fe8b4924324caa889d3372226368a7c0cf83289e3e02730c4911cc245c2623c7b3188e3114860958ea5931b04964551186e2544264acc951d4136666cc935525c2490c7db5623893a1eba9b9d20722da49149b9562197222cc47f18fa117462cb4a6894d523de2ecc5da90d31fb63a7cb0955c1ab821ea2644c1af0f654c864fa87ab24fe4c847628a0d266548e691c8c891e61587e3d48d671c8a05dcae49016ac3b06bc3d9561b9cbe1d1c7355619a4160c9c7ba56178dc240c46e883ad1ebd5856190832522614be668f903125f1584e8ea9611aa762d0ab07c93722723aeab06d35521b2580ab05d20f226d4dde9bb87a4ac13195c32a5607a552581699990d91b414f0e1de93c29ebf1ed43a88f5eabef19fca20504f8a9e413aa24d57b22953a867508c93289146c65c88b1127c24c0c7ef93df1f422ccca6891d523de46c2afeccb70859317e50a9424a4cb1edc0718eaf24c950ce99b943298c7318c62f50cba1961e14afe56039b1e4d54970924327c957f6afe9603248657dc3dc87b3256624dcb029603137a12444d456059b1e4d52b01d5f70f721ecc95989372bda2714b0195fd26aa4b8486889a727c957f651b95fd13ea3f2ab01d5fd146e57dc3dc87b3256624dcb0089f51f955806af689c525c23b64affc9a927c957f6afb87b90f664acc49b95ed13ea3fa296ec7b5251f15d43a8928f25b957ee7e293ababca248a7e5cfcb275557c66ce957b1fa2497caf855f99b3a55ec7e8914b2be1388e2598e229d1b57b474652e395f24b8a8f5caf923d54a9e57c92a69faf2bdc8f5520da41a3f5a75ed20d15c5455e8ab8fd6aaab455c571527d945a49f2990ca2d2641354e6a98a02a4f7354c5024fc99aa63f227f4cfe9140555ee7f48a049b3b3fa47e45133a26636726d0d1331b41368e8998a009b3336646d14fc59b323f126c7cd8f1b45406680c87a8a9c7538c3d24c5798ae1ea2767c26b1d9d3e763258f9cab47568c68d4c8b99161eb262ccc590f5136266c4957aa25f44bc3d951738a2245caa5ccc4529713d9e7b387a4a35f46bc3dc4fab9b123eaa8fdce5923f535963968d64abbf167caef52f3a5e61ed2a66c1c12999465e8cb87a89a1f343c3d455d1835e5742abfc7192afd485e396921699d314ec6745163a2c61ec290dc2852435401680287a4a32b1d348ca521f892e1eba71fce3f0f6151368af8d63016210c287fd0ff0f49510e33f94429df31df477c53018b3a4c02650cca31941420e84187aca7e317849f8526199524982741c67f234e1952865d0cb12463664741944d2016487a741d0cb124636647e28fe9140a28dc741927b26b627d4a554e318c6615ec71855f58b3654362f8950ca197432c51b938d2bea3fa46a9915b137a12444d455f59d0657d2865cf3f093a366aa10d0171c89506651b89bd1aa61eb45059419284249eca2690caabef1ebc24b95f70f5e1e04af7c9bd1aa6366c7418a3724f64d6caf795551d7957de24e87aea7573f449d555f5a4f657bc9ad55f3a7da3ea2af8d35b24f54eae9d5927aa197432c9ad55ef940a452aaf6cd8f1f893af65028a011d714ad614892b4a4bf1eb45058ec52b41313695c8c4d24be3af2af5c3c70ed64952741cfc9140a3f42865ca051432432a8fdc7b9209247ec74187b6abd3357412c55e78f5e57962a7941ea833282c3d68fc91f9e)) (q (ReplayFast.packedGroup 6 0x1eb43db915f1a364804721929b0b02419c98a91c326ce07e40fd81f7162228dc7b18e2526b648bc94893e116623f8cb288a1524fe4c6458c8b2d1e662f0cab082df05e23294722802d020604bc80b8e591a7258540338c6d20bd3cce5c894d11fce1edc72784970f4e03d486889a90f6626f45d0963126c64c4c9548d7b16862ce459d91cd28ce08fc80b817520523914799931eab2f1ed46a0c65d095a32dc1f38d750a76128c24b8d41261a565c9bf84cf0832511ab28c9f513fd4c3665d930cab8b13943a590fd081d386e6ba84d10a76386a80ad0152b8935f626887832969591e93e8ec52849361e905961aa94f586c35c527da66e49f2978c7b905220cfc9ed4d119a224bc2626ca15189935d62978d74a91b42b46d54c85964a04b40989099025e2c44868940527c22cc45a38c8515ba2b2c95489f526654e2625193889c172ecc5da91d10dda425aa73ccb31b7d55e60e08d5aa5ab4d348f5543f8aea50fa673cce725a935d641f8d74ab970a0493754e3a06241dca7fcfa31cbe53faa8bd06927713d9634787190a763d94a8b94e319663e8c25195ca9aeb1ecc2598d6322be125c3d38d750966125c3d3915f0f6655e417894e71ac6382c3818709291a529c3dc833f038203d42518cb70a6215542a584170a9e479c9cb87ad0f6a56f41078e131d461b7436d909729c609ac85490a1010e53f472c8d869aeb1edcb25854f0f59361e9378f90aaf352342988cb7094628dc25989bd2af257b44e2960d24f6125c3d390d113524f9499b8eb926b6153c3d6962f0f66457c6b180f52b7a1edc9cb8b112bde4c1c71294a717862fbc25191e7169e26f4af689c52c1a49ec24b87a721a226a49f293371d724d6c56a94050f6603d4ade87b7272e2c448948b2516623f8c3da9467168e47bc6a38b911db9479e3309248a66b34bc99a91e6a493167c741500ba0164922995c4970f4e128c6c1928b1a4e3b8c06e8d652231529e2a787810f6612cc6b1915f0f5a32dc24b84a30f4e592cb2687b6a91b52343dc87811df5380e142925ca91b153ca464c85964a2cc47f18b911fce2e8c8f7919917563fc43db8b252c42529458c8bbb269a47048cf4edd81ea393cb2594671742466aa46c7ad0966358c8af87b3291a2e4456a84b3137a3f24abc95ed138a583493d8fd1158251247ea87b10f663b1c7ec87ad1dba509c6428bc3164a358c8af8e4f092e1e9c4d490d12c964f945d0933724fa4a44a0d962f15924c6456e91eb16623f8c7018bef294e3b747018bef15aa2b042599427137a55e424b89a927ca1e9c86895ed138a583499b87ad2c5e2b2456e944924fa4a4498c91eb0f621ecc7638fc924f63f447ea8fd928362c945988fe322be358cb258ba11c9e2e446428bc326561ec456a8ac109663b74a1389bd2af2125c4d493e50f4e4344af689c52c1a4cdc3d6962f15922b74a24927d25224c648f587b31d8e3f2493d8fd11faa3f64a0d8b2516623f8c8af8d632c962e847278b91190a2f0c29d83e7296a03d45f78cb728ce2d1c7f38feb294a2eec5d591991af62d0c5968b1916221974b1f8d77070a361c6ba84172b2d4cae5a78fa11fd65354a528b1917762c449958baaa94f1ed45878ec316322d1c9eb94a6a91b1edcb2584970f4d529e5968b43294d380ea13874722de32dc2518e04a8cf3b6cb25868f16722cec8e6953b213208ec80b86e12a5a519c7014edd8a9e3b72a0ad415291956464d4941da7ca58da93eca0d142a590493e4edd907e1ec43d98ec715aa12cc4de8fc92af257b44e2960d24f63f4456094491faa3f6476e8a3726b64a44a0d8a0d0f5a2d3c6428bc3164a358c8af8f3f196e128c3d389a921a2592c9f287b717424cdc727964d142a2fbc99093191fae2cc47f18b911f42534ca0e9312a77b1d1c9de547f86460a24a3f4edd8a9e3b72955c7b70ed638542c08f751ee635246b2561181ba359276eca0d1dba4344abc84b3137a57b44e2960d22be358c1f387ad0f0a03d43d992ef13524f94b2587b7296a2fbc7278ad51f9249ec7e88ac128923f543d88ec71fb23b6c6428bc3196e128c51b962f234e4d6c5649319280a3a844fa93332c222c441d787510cba337cb1f8dd1255615bc2b995911b053b7697787a6ac232e845c887b10f663b1c59293e116623f8c58c94d1165a58c47f3936326264aa46bd90bb2c21419613381af27f137a6a029128989b49fc62693209ed32b24622548da91a3da2642c33f107e03fc56087b1164a55e425989bd2bda2714b068d6322be32143da8b111bd21ec48af83e70f660bc4a278cb709465584384870f0e060a4470987b70aaa152c8328e829bd32d3c8b281b7041e099c2a787ad141a512451b8f3f2bde37a49ad87a7135232dc25187b71742455c86882df1db64f94727964d1c4a2fbc5c8962f1592311459887b305e25584a7a91631dba0a7c68e9625263e3f02642c7b10966457c64281b70f663f9424b829f05421e9c41684172c8e35f2642c7b122be0f9c2ef865d0f6658fc1788fe5289e412414887b70e1e1c0c9f88e13190a360ab1bd3372c6d593e82587a69d7f32f475f4c85990a40c2abcc427126d37866f081cf03f255e2b26c74722d5544e01a9512a5ab1b6c36e8e53212e46529cbd013272d4bee97d92d4a6532afc56a87b313ea2c44999927d260e4a4471293211592) (ReplayFast.packedGroup 6 0x41aa9eed3dd0f6a1edca0a91830f71505629d9415099e35d41f0937ea82b5054a13938d0f6e4f743da918317de3b0c5929415067e2f0ca138b0f2b2e1ec43d98ec715aa28dc5a78ac1095a125c4de87a71352366caf790d122b651247ec935b1c4a4a447ee93e116622d1c8f78d472c1647545a18b2d16324c64b1b93e51f6e24dc9598920ac6f2834b1b5415a82a4f74acb87b11aea1ecc3da8d8d0ea20ebc0d794130ade17847af96291ba232f490d82591a9e4df2a09c4a3282550561ee94149a43368c86c9336a82b1edc9ee87b523062fbc761853b1aea0ebc5879597169e2b043d88ba10f662b547639415043608745928d21282a08743d993dd0f6a0ebcacb87b10f6e14ec9598ebf0d1e1d4421484230836378c6e78ddf0c6e374465985fd20624b5c234930d0e361af2690c9372bda393c5c88a3726fe3484b2790a9263e4c945e195331fc934865c887b70d1e393caf68ec70f6a460c5f78ec3161e2e8475f963b2c1a4c945e18fe51cb2348494393f10ade1becb0b8fa2a63f57b4b01960d1352271471a89bcac9f1e9c38d846b2bae593ab21d5ed289249f486887a7134e368cb215415a82a28dc9ee87b51d862c3c3d887b31d8e2b5449b95ed1b3a35d429d9597075e06bc94990750f6e1a3c71189bd138a5834abd8fd1158251247ea8fd91c4a4d6c94893e11fbe393c89c918317de28343d68b4f1742457c5928b31168e47bc6a38b9126262f0c17894f7092e3f9472287a713520a8414f82d1025a4344b128921263e53047e08dab202e3234a0752938d06106412f8eb525254c96a2495f926b64c92a0ac7b10f6606bc9ee87b50a7635d41d7959725b250548788cb326fe133494387511b7e15bc72a4ecba0ce3e8a9eec53b27ba133c1f08d7526fd4f769ee87b71d964f74a0e942727193b2e3dc8781098e32dc9c450bd9efe3852a0ec20f0f62099cacb941d1a9e42443d9541da7ba35d49be53dd87ba1edc9ee87b909a21e0465b93889d2748bc9bf4e6ba4de48a41908e6aa7bb14ec6ba87b12b2e1ecc9bf84d117de28dc7638ad5169e2b043db915f164a4f74a13833f178632dc25684971b06390c4d495ef1b36456c7ec957b22964d6c948941b1d2632f465f941d16221d44b1f93f10ade199c33886f91f4642f436e86db09b63be47654e938f621ecc7638ad5095a565c24b95ef1fb22b0451b89a922b6366cabd914b26b64a44a0d87b70b0232dc2688bef099a2d3c6ba853b22be35dc1c283891d263a44a0e8b11075e1d446df93f10ade47a437c87011ba23d748f18fa3217a185492b86dd0db6136c33387670f8a3ac47298f7ea7bb2c9429d8d750f62565c3d9937f09a22fbc2668a371d8e06bc56a8a0d0f5a099c5a78ac117421edc8af8d7327264f74a4b8937227257b4a338bc305e22e44727868f1c4626f44e2960d2af6452cafc935b1fb24a44a0d8f33197a32fc65d837b1c36274484a8d1b01e650c48b18d271c8a0a8480b906912423e5c75d8b11266e27d49f08a1526662cc49908fc09e671ec43d98ec715aa28dc0d793dd126e57b44de89c52c1a57e47ec8ac12af6452c9ad929128361edc3d6853b26fe13443478e4f17220bc489c9393292e0a0c1078ea31ae62c945f7922f141a099c5a78ba120623ccc86880f305be50c4aac91c91c8a0a8414f93691fba49bc8348fa124c624847f583211d7648a499b8d39142a27d4083932113524c649c38fb51ffe3f5c97a939f168a362c5cb8b471af6483c5d69252a8cf1ec43d981af2b2e4f7449b95ed27261a0c29d8d7526fe13445f784cd146e3b1c56a8a0d04ce2d3c56087b728ce32ac6949147197a32fc1bd89bd13a2346c72189c526aa55ec8a595f926b63f649488e1b2b220ebc76187510ade544c9ce91b51e1e2b244d4954f286556463db8e4f17221ec43d98ec715aa57b44e293552bf23f64560957b22964d6c948941b164a28343d68ba116224f8459894d31fc64c647d0931323de2d1c84c92a324fe28544fa89fea8cf1ec43d981af2b2e4f7449b95ed1aea4e4ca4b8b250a764dfc2688bef146e3b1c56a8a0d04ce2d3c56087b728ce43445c8868f2062388c4de89c526aa55ec8a595f926b63f64948941b23924e747ee8ac91f424c4c8f78b4716624f8458887511c1a5642a33c4970f4d5946b2092a8a83b1edc7278b9115822b5424b89a922b6366cabd914b26b64a443d390d1137a1ec43d98ec7141a1eb45d093e1166253547f18b191f424c6476e8175126e5072799c4970f4d50ce9f294329c37125c3d34e0d8d1e38328e4c7b12a0e3bac8ce81fd08d249148e49314ab2f565c1f38d7526f9565eacb87b10f663b1c56a84ad196e386c5f787b907ce2b043db8d750a76457c7999427067e0cdc51b937f092e57bc25184cf250e1e9c4d48d9b1fb248048ad957b22964d6c948941b27e22b0456a915b2af6452c9ad929117861ec43d98ec7141a1eb458893e116221edc72780f51c8648043d882670f6606bc5d08b2525362cc48338fe3262a59449b381f903f6285493f9319163253445968b911fce3faca528bbb175646646bd8b4316722ceca33823f20513cce6ba84a30f0a386c5f787b907ce14ec79984cf1ec53cce65b91a7164a1ec43d98ec715aa12b44de8fc9092e26a48ad8d9b2af63f44560914b1faa3f643d380f50f0a099c10781af141a))) (q (q (ReplayFast.packedGroup 6 0x2b043d893a918c24efc9f393252c765832ab5ca372ad6086c7b0556b926e57b45a7929320ea56ac75f963b2ad5370e3d693eb1ace4bec6a08b4f161e4f743d887b31d862c947638ad5158213445f7853b1aea3a4c1938a0d1cfe3a946e194d91fca2f0c87d954f172228dc87e8f8b126e57b46ce8fcf1b2e3f647128fdd1f4227d47f495a126b64a449f08b31168e47bc96191d516862cb458c931924fe28544ff9603092e26a27b0d5ed22be1ecc59281af1d8e2b5468c90ef0112090c75f963b1bea58340fe92cf264951e69d49478a1fb125c3d352fb9ace4fac26784cd19621ec43d993dd041e06bc9f584d10a7635d43d68e93064e099c9f483190636359c11182f301c6457c9c9943f03c24c548a24cb18f0a4a52644cc8928ed451624b87a69acf4f746ba87ad27d613443da87b122be593c3d982f30a763a4c10793e906320c6c0718497093a1e9c6b38e4502ee05c4a308e6aac9f125c07a87a6a7d714ec6ba937eaad744d4b0693249cff0f7473f956b099e4fac9808d82a7d71ec49ee956b099e4fac73f83af1aea14ec8af87b305e606bcb27868f228a0a6c1548d611dfe525c6588ebf20ba4f9a658c7b103fe3be43a884cf2c9e06bc29d938f206232c48f484691cee419c92287170e264bec87e851f1ec145169ee956b245e131c73f84cf2c9e3be43d981af0f5a460c1d78d750a76457ca9e90271d4a086c10c93af228a0dec75f9287204a16048e293db22a23e9c37c95d6a28b1d4487d922f1f161a3c3d680e3064e0ebc7b084db228a3c6cabe8ce51b76347c338913b0a3645248554f618ea20ebc7b090411ce53e2e3d680e3064e05d46238f8b1b964f1496993a91cce3b9c9d792c4aad735d429d937ea7d739fc251878527d6133c94a53eb9aea14ec9bf5595a4de0c5a73fc3dd1cfe35d43d684c70a764dfa73fc3dd0f6a083c9ee8e7f09a248bc9f48e5f2a7a0a6c14c8e21099e13346ba959527d64a2c99f87b30e56545cab553eba7ba0c9c26887b5041e48bc9f48319063654f415484c727d6038c8af87b1287f1ecc0d792131d46358414181f703f607f489890291e2a4ea40b08d1cab2b083c9ee8e7f09a248bc9f4831906364fac26784cd01c6457ca098497093a1ec43d395c101ea05dc0b88e451cd651863d981af2262518273fc3dd1aea14ec9bf53dda7ba39fcaca87b707c20f9438c9301287d403e72c900f2049565673f93dd0cda58fc3db8d750a764c049bf92871966565421d930e9acb15c435e50bda2be35242588f349ccb481468d52bd9c764c82ac9d06b2b5e564cb0d4e7f8f6e39fc95e94270f72134473285f90bee360a73fd2bd284e2c9458893dd17421edc8af833f178628dc2518e4f1be212743d98ad521a226f473f84c709a2133c3d68bef28264a2c5a7933f092e4824a9689a91b3657bc07a8e4522b655ec8a5812d26b642649838e251fba42f495e833f27ba37c4a1387b7094639fc267928b098e1eb43d9933f2a5a127407a915f241239140969099164a2c4424b95ef146e26a48ad8d9b2af6452c9ad93071c4a3f74a098b4f09a22fbc4de90d117861ed410781752656359470180dd157e537c4908fb72c6e3da45988b4723de351c5c88edca17b24dc9f29637280a44a45988b4723de351c7f594a517762eac5c891989cff4af4a13853b1aea0f747b15611ac224302b14c0690169486e9728b18a9bf537cad352bda57a0f842678d750a764dfa82cc7ad0ed64162986c20f2a56375c82c52bd8f6e4af43d9930d03820bc43da83dd2436131c3d6922f041e58a49ee87b71aea457c6f887190d1e03ccad78ef91cfe0a7c15095172ad642f472f84e30e9a1d2cb0d8441087e396c21d84151ae255d4905832506424fec69692d7295a1ca483395011eea316ca1e52bd8f7213443a3875f257939fe3db8ef927ba37c4079868f041e070475182f107ba131c3d684d1245e35d48af8e7f1dde522cab5926f21363ad472294971c454c361ee930d0f6e4f7438c921b099a4a2c51b933f0e521cac904868f095a56bc6f88bc309a22fbc26387ad245e1ed41078b9115aa1ecc7279629164a2e846ba915f19061edc9ee87b5041e1ecc29d86e1282a3e8c72f874d0e961394833856d250e32ccae2937721e23df4add4c839cb642f49dc8087190633041bd92871a4e15b49d794ed1c8a4e4c141828124de47b47354c838f6a4ee40418937137a57b44e2960d010e1eb41078b4f1622347c775949727263ad455f8c83264a39140969410a61b1edc9ee8719243613349458a37267e1cac34784ad137a37c45e187b5041e58a46ba8e7f261a134491787b513ea354c3db820f1cfe5054ad78bef098e28343d68ad50f662d3c58893b9010e020c49b95ed138a58348a595f913fe4d6c50a93071c4a3d941bd92871a4e15b483493af28e61aca986c3dd2ad542f629d92bb09ca55aa7b2cb91164a37fc775927f1fba4e6ea029129273555ae34787192b5e505472d853b2ad63d94a8192bb20d619d4334923109ba32fc85e521b9aea0f7429d937ea673531c7e64ca38f02360c651964c9df71e0477d4caf995e55aaaa8cad50f662c445648f6915ba2cc4aa88fe3267158a63db93dd0d1e3f1c6c154138d1e504a7e3c59b0be23f1aa09ccb72c5936360a78155232d546e06e951b1ea5565e8af84ab026a3912a0acca9195a) (ReplayFast.packedGroup 6 0x552eaa594cb0aea1d448df87190f4a4e8499391b519c23e9c23287a71b0a532c2ba87512a9646d43d391bf0f4a41ec14c829b0f661e949859516a0f741ec3d94d859b0a0a6c82e87b32152374c9859013212256ec94594e69b0b1eb40718ea525fa41143d987ad01c60c9c85493db0f5a1e049288d85248e443c8ae90c92965552e8df87ad064e412434c8f931abe532c75292fd0d3a1a6c34785750f4a552c3d9821904364ebc3a887ad01c60c9c8548d851ba63d4c8c5910f29670dec98454cba28a46fc3d287b30f5a0c9c3da8d5f04d6083c071915f05e642a483d829105320a6c82e8ee72a2e348c03090ad2996128ca0980f51e5d410e88790429e5f48e4a10507b8946083c3d690e506320c6c1938e1f0f0241ec85482f31abe573413580e30e32457c797820f0f5a439418c831b064e387c3c0907b21520bcc6af95cd0e32167c2f994b3220a4994a6c90ed1bce4574806918d1a66348c6c14f2fa122353c0438cb722d6381479794d921da45ec699c7ad01c64ebc68c938328f21b9c1629029205a34cc29a853d1bf1357e82486991c3d44a65648fd91c4a4a448948fdd1662357a8f0c7810d324782740ce8123fd46fe8df908d27d5552e24b87a6a11b1a6c8098d82a37f4fac59291bf211a125c3d3508da1a22b543d989231f8a1ed44fa8fe91d8a41248138a0b2b4236747e78e1f06460c7c10793e92a722c443478ba30d3a1a6c5f78b91098e1e942a783c71bb648b4863908d1b9212c492589bd138a4d544ff8a15284a3f4c9838e252a96248c7e28fe91d8a56846ce8fcf21a212c44de89c526aa27fc50a94251fa64c1c71287b305e62b5418d868f22be1e1424b90dd135242f46a18fb7025e49bca9d933328c23f749d38abf1ed22b245988add269a2c643848bc32ab64c0c51b92a8aa972d3caa593b917864edc0418a370a7214f49f789a9280a3edc9f093332552449c58c94d32c422ecc5da91d10efa4eb4667555b965a2e8c7fd96312ab62ecc5da90d31d3e54ea9f5c7a527d61d4438c857519c24e847d38465236a448c3d3507d8ea215d4670865b0bbe41f48459100a2471ecc8549123043608646e98ee7275e411a891c7b320264c2c2ba87510e324a2c65b80f51b0636fc693949f212241748239068a9cf09bc76794e723fd376e1e38ddb298a448aaa5c2f30522377407981c12af23e4ca62954b1d6a0b7418f8323217a0a0491453eba7d61e143d287b5209e020c9dc87b2a09f1e948df87b5098e083cae6914527d6413c5e183c70a9e1e145a787790efa43444918fc51b3a27d47f48fd116222fbc5c88719126e1ecc9dc8d4f20ba4edc51b8f932a72409c29c8dc9218e448c8468a0b24be26a427384b126b636649188cf924da26f47e9930713fe1b149f68cff22b238949f78ba30cf62b2c89390b1188a4744a69504f878e1e1410793e905da0a446ee80f31f2654e419191230f6642f40e08ea324dd4fae3d982f327d6131c3d291bf0f6a083c8a293e906320c6c135871922be153c827808328fe577c21082851cda437480d8d431e82401468e81911e26080c100916124de38ba827c3c70a9e131c3d287b5041e57348a287b321520bcc9f5826b0e32457c8278299053641747739517295236dca5c94cb2226550422484a321ba410c65b91a724d6420c679504f878e153c3d982f315aa4fac5e184c70f4a46fc3da820f2b9a451486889231f8a36744fa8fe91fa24fa418d8b1117de3b147c99539204e0c8c6e490c722464234505925f0962492c4de89c526aa27fc50a94251fa63f64712904f07e25264251963ea09f2d3c9dc8d4f276e28dc82790dd09ce4fbc4d490bd24623edc3628c84ac7f32dc8d353eb8f4a46fc3da820f2b9a4fa438c82ed052237747c9953906464faa66ac1c129454fae10784c722be153c1e38f01218e448c7c184b10f660704a5193eb1a9e4edc24b90dd09ce1e9c79a8cf924de335475153eb8382083c8848497206e0a043d3928fa4de3cd28dfc7810ec61a648bd85f90bee360a877ccd1293a4dc4acf9042ab8f03ccae35025839640926d9c7a5006a153c263905d0536437480d8db321dd359e1ee8d671aea4df2877d0ef1dcd359e1ee8d67237e4a3c6b393dd0f5a14ec6ba8e9327d61ecc8df866d2c7e37c438c84d12a060a4426784cd251641249a084b522be592c3a8857519c20a6c14c820f25f64fa4a8b943f20da4402a81d027251d46fe56a87b327d6133c2668d67251613445f7853b1aea1eb474993dd064e39fc5d1915f0f6a2c441078e211c3e4fa45c88bc320920a6414d8e5f06360c6438c8df12682434425a89bd29ca592c49b817702e244e4af68a37237e27149aa94492bf24d6c7ec8e2525f62d3ca8b89211d7658dca0293e1287e2afc5648add269a534c5d98bb521a6467c3778caf1cb6098c9df92bb2a0608d435990671a7950fe3d6817102ee0c6418d820f0f660bcc071832728c244c4a1f902924de0a8c6a0c2e31e554bee3c28cb723cd359e6b383af15821ec49f584d117de14ec6ba8e9327ba39fc5d187b315aa3b1c0d78b251d864bec5878d41169e370c148829905362f0c5c890fd1f1624dcab589372bda2d3c56087b117de1eb4071832722be4ebc10d8a3727d24a4c83a963b02ee05c408e89bd138a58349928bb31cf244d464c921519123afab1dd5ed169e)) (q (ReplayFast.packedGroup 6 0x1a0c14082831a9e4174043808901be5734922871b227a3c343d381e103f603bc9fe8f8f262258d2ae6ccb70f6e037c692820f2b9a0bcc8af8f43064e4644872902729b254f46af8c9906361e047028ef70f6e0bcca4a90e29def3bdc6999144a113125c3d34f4381be34948af87ad098e153c1e395a52a7214e48d48eb70f4e381425880ef251e4fa2919c7a707e21e143d28277098e153c86e901b1e4a405c03192331e860314aa0554b996e40dc3d887b72a96457c3db87b50f622f0c5c89089290e538c3db832716221e943d890cb1d8e2b547ec8e25035e2c943da820f294624dc1f8878505e62e8c13b8ac112463f1486880351e1e28dcb1189bd2c9627146b1960d2c9e125cabd8e452936350c4d490172a0e4b3c85a80631fba53046d193191d722c649ad8b2d1ed22d0c5988b471fce35ec8cc909d17de13448c3901b29d1538e24b87a6a9d331c47a15487841e1e940d794a307e21e148d182770f5a131c24b854f0f4e406c85480351b6636c4a9c8d25218e521a844cd5f24160c9c84487acaa970a44a18921f0f4d40de81b954b1eee1edaa09c37b272d3dde3a8868f2742119465b9396a06f552c81b8f7728263432a63c7810e8e1344251916a9a1b329c654924b0f6e1ecc3d287b5277228dc4918fc5197e125c4d48d992af632f44a68083126e36446908eb926b62b544e8837d137a5304a028d9d1fa23f4c983941b06f6353c5d08b911786393caf98bef164a2c446538ca924962b5449b94c1280a4f845a787b50f66534caa89127157e4e549c98a0d0d0648eaa09d0372a961edc3d292498f6a09ac10783f10f0a32dc63e872b0d1e167c82b84a31f8e19fc9249413234e4a1c32f86570786459c6f18deb203a40fc68694c729d24a227bbcf77196e538a7bbc4970f4d564e6908a14a013131c9db54e3aa961edcaf994e3093a26f2a71c7a529c61ed4aa587b7206e1ecc9dc808717de2f0c8688b4f0e321a3c80493af041e564c7bb9509135157ce2688781094659327bbc9231f8a36744e293552af63f445f787b72b5e2e443d28083126e1ecc51b87b504d6083c5888ad51c9e2e847db93371d724d6c7e993071c4a3ddcaf98c81195a505472f89f52a9231bc71d894b26f24c847d69405224e5912804d54b0f6e40dc3da94e30f661e9410793b90106564c51b9009092e26a2804c7b70e321a3cad78937169e43445888bc3124640247e28d9d1b3255ec7e88b251722434456a87b30f6e482425a9597137a526c7db9507266e3ae49ad8fd3260e38947ee8fa1262647bc5a38b312be63d1cb1b8de8a0134d04804849d137940267e28d9d1b3255ec7e88b250f6e56bc5c88b1115aa1ecc7278ba11f6e4cdc75c935b1fa64c1c71295f3195a11a437086b71c2616c42398abf201157ce7e28d992af63edc99b8eb926b657cc7b24f7797de1edcad78b11299e50544fa8e3b1ec9564e34787192b25538eaa587b7196e128c3da87a52826469c1f9826b099e1ed4347871920e2480c1078deb29c53aae3d6876b078a42c48dc5037aa961edc3d290371d5632ec3d94eabaa961e9481b8eab1eee3e743d94cbb997633042ba875123b63bd48f9829f054254cc83496252b763d528f9cfe50e3248fc781930108ca47ca8edc5750cb6476a7cec7b71dea07047ce81c11dea457c9dc820f04d63a8c04394fd24093e767ce85750ea2412414f82a12a6647a494492e11ba240c490e83ad25e53e760e085750ea21c6491f90b90d1e41dc9808ef91f4e11946e883ad25fa0ef49168f9f251a39d42f3866b0cca3e74a014f77a06e196c2ba87512a96177c845930f0f6d40964de8d6b1f6e4cda886ce9d224a44345f751db998232ec38c859f0b993aae81b87b329ee0bc43d684c70aea1d44aa587b70f4a457c3b58f811d56330465d91db1dea07048129049053e0a84a99928920d23ddc3618eb6a04b15d47f287191e06128c98091f399724c228edc5750ea2196c8ef91db20923f1c38c91f29d574c3c3db4e338cb638ca8f9d3f5197217328edc4970f4e3f948ed871923e54026b1b955098cf2afc94889f516223edc71d932115923da456e8c6729a63eb49a6900927d93e063d684c7077e144c7c0550d8ada4a1a6adc4c70f02128cb26503fa07e465470a4e65a34e3992ac9c7ad206a131c2a79592a06f40dc3d687a50f6a083c3d981c104d6457c6ad8cb72a961edc2cf950d0f6a1ecc24e8d7d206e1eb4178915f250e03fc7228d831a463aac3d2902524ce3d42755c4970f4d356e9dc8ea329fa021c04492059cb207041789623240a03cc6ad8eab1c89481624b87a69d570b74080926f24523e7c1908eaa9ea31ecc0e082f1041e0b6470f8eef020a0424192926f1ea20a046439016a06f1ed43d2820f0f6633542a784c703820bc4135954b0f6e457c1e3876b206e1e14aa587b70f4a083c3d98cd50cfe0fc48af9205078e153cafe5205841e33549025037a7723a8c75a94fd1a9e021c0448683206e396467f87190d1e569429c87a72b5e424c9bd92551c8a3634aca5487a34e521a902d1130cfe0fc43b583c70a9e131c34784a3092e58b48d387a71a464814a3e902523f64c3483b4f7f8a6a15242878f7e99b32c64b1050bfa3aa42fa8c3c4c70e8e1e0c8c35089898e153c8638eb72112347c66c91a719e146961e291a509d246e2781ccc11e05) (q (ReplayFast.packedGroup 6 0x3f8c59293d71d86404c33f8b2d168e398c8e491c308662d0c58786211af64ffc8fc8bef1fb5593eb279176aa734d3c6c1564fab96404cb2791e5a37a4792b27c7b72b96177c80990370f621e948af87b305e6593c3db87b32b960fc43d290370f6200d4a9c8785098e153c80d92ff2a8236a426387a507e21e142a7901b21ba1ecc3d2803504de42a40d794c50f4a09bc01a875120ba42dc79e903d247a374494254c5a98a374c122824d258a4942b27c7ad064e038cb11964f1a8646f46c191c522ea42a40d7905d22ba0a6c7738d611ba652326d4c3c70a9e131c33f85df20260fc43a88da919e257546fe90a321264574251850d248e511c66e90490bfa460297fc4c70f4a0fc43c2854f203643743d982f3006a457cb118d43050a09bc04181af24a331aca2f5539aa7245da768c7b11da23f928bbc4970f4d54e63d990370f621e94a2890370f621ecc3d2953921a2588c8af95cb202647243db91772a8a26a45e18035126e1ec43d98ec70f4a432c56a8fd9158228dc4918fc50f0a588c4de89c526aa55ec7db93371d724d6c948941b0f6e49445f78b910cfe177c7618277164a4bfc7ee903119de19fc1f884c70a9e0f1c25195fd297d33be506963726323f5c5988b471fce4c4c6bd8b43035e2cb47878b1b26c64e544a69349082a15fc2b9863319de3dc28e4c7b1006a09dc8af832701c60bcc6af964f1e6a470c6c19175041e42a40d7905d1dce3c3c8569016aa7319fcae585df206e1ec48af87ad098e153c1e384970f4e42243db90a3092e1e9c1f887851b6654e2ae5c9231f8a572c65f849713523664abd89d1290e4cdc75c87a723922d3c65e894d194e32a4925954b16221ed43d290370f62432c56087b315aa4acc9c993b921523f6449b86831a9e28dc043959b1c4a0dec1be935b178626f494894c127c24c6458c923b0f5a570c9cc94c717dd4726aa58d7d17de2c44ae58ca71952492c81b8ac115aa248c7e28cbf092e26a46cc957b13a2521c99b8eb90f4a47243d387b3146e4d6c94893e10f62432c7ec8e250f6a2e4465e894d1c9e457c1be89bd202a2f0c95c92332c9605dc07a961d1c2148ce5d0945115aa329c654924b158224dc88994c1141a4c649ca8b19260648ca95cce4f194e32a49258d7d17de40545e189bd16222b0456a89231f8a26a46cc957b266e3ae43d287b3146e4d6c94893e10f62432c7ec8e250f6a2e448138ba1164a2cc47f192b90f4a1ecc3d8945122254ae6506963726322c64b18936328a24ae2919cb331fc658c295cc937272940564de8b1115822b544918fc513523664abd93371d721e943d387b3146e4d6c94893e10f62432c7ec8e250f6a2e4401a878504ee0b7c7a1943103623b448b19015239a4ae491989371fbe2834b1b939526324c0c58c89f527be2ccca688fb91af63f9c6c59210a39340dcae587a50f6a1ecc3d687b128a2444aa43c9231f6e0df44de556d92463edc3d293332ad9572eae59486ab03248c9f295811b21521e24b87a6ab971e94ae59487206e1ec4aa587b52b864f8e5a7868f0f4a1ec48688e4f0f6a09dc3d98ad51d8e4acc9dc81af215224dc6a78087164a566c5e193e30d1e3bac37091c8a7c739949aa93e30f021d7c9f985f70bf2360a9f1cb9116221e943d890cb1fb238947ee8fa1174228dc56089231f8a2fbc989932523de4f8c4918fc5098e569429c89a91b3255ec4fa94aaa7c74f8c5a34e6592463f144e28e8d2b0326f46689580ab87083c13b95cd2b86409c3c093f30bee17e46c15487aa9640d481887ad0a9e131cae5868f0f4a40dc3d880350f6a1dac1e3937b206615fc3d9939327721a0c8048625240e13ac67b9180ab97588c4de954b2b9655144d48bc321a228dc6be8bef290e40dc73283f12a96131c251854f196e52fa732cb2516221ec43d98ec715822b544918fc5138a4d54a24935b25224f8459887a50f6a28347db963726322c645968e65041e574449b4e65a9a21e943d890cb15aa1ecc7638fd91c4a3f8c5d0868f1c9e09dc4918b912c623f9c9b19313035e4e546bd8cd1168640c48e454bfa34e0f1c3b594bf19e239948498ec8ab971e94ae596232a9640dc3da915f22ee1eca768c0f305ae0b4ca989420a2ef1ec416f80f30d1e00d413b82f1036239148bb812d1da2419c69590310dfa3e8aae5d54b0f6a40dc3d890898f5a1dac25184c70d1e1e9401a9035092e19fc86390311a3e34bc2bf9233248a32dc8445451841e5742a43d487206e552c6be87a501c6457cb1187b5204e0a9cae0964f1c8a05dc3d887b32c3b409c14d82992c3a083ca2895cb27d1521e81b87b10f6a552c3479035094640c43d684970a9e131c3d280350cfe1dac9bd8d2f0afe48cc9228cb721133e8c8d38cf72505552eaa590889e870a44a18554baa961edc3da90370f621e948af837b06fa1ecc17991a31e86552c1be837b206e457c1f887b70f660bcc3d287b1006a1ed413b867f290e0c9c07194e52c96444c6b1817702e233fcb278f1b1c8a04cc10781af1e1e405c63891932542059c63a831b0496450aa43c7b70f66521c3da4f43a5664e4c9dc820f2a2e1a0c14082831a9e417406f80ef1e864a3c872513da6064f7aaa5d54b0f65573614c829b1911571e17682912b8d552e3db87b5206e1ec48d182f30f4a09dcaa5939325664ee40d7820f2b56) (ReplayFast.packedGroup 6 0x406c86e87b723460bcc65b84ad0946390433f83c7234e36cca2890a9235255046d8920b1f4a31e4a508f34ac9f1eb4854901e9f4b3e943d251b98eb646e2ae5d5cb0f6e41143d2964f18c61a6c9a78d8298c71edc3d987a5006a1e14822922f22be0fc42a790dd203609bc8548c631b521e94a40808318f23cf488380ad2b1536a66d48ee7269e0bcc90591c31b06349ca7991749b53444c6d4564f8f5a050481b87b2ab974c2c3d85037a152376e77390ed203d33a66f58ce8a08b41146ed87a5206e1ec4ae5964f290e24dc5a790cb1582248c86887b315aa3b1c85481af1fb22c947619183204a283451b8cbd195232ac1be93ed092e26f44d48d9b1f6e53049ca964315924c6474c936325223a848f592f5273e2c6c7ee8b4716864f5c8f791d5241e4f6c5e194451fc94f6e5f792e6997b1e94b279025146e572c6ed87b3206e1ec48c18bef1d862c948658ad51d8e3f64868868f1c9e521c49b8b4f0ea22b044918fc5197a4f6c14d82a117222e847328bc32c1a5124992935b161e4a449c9939d0d062b24b1b958113525214706954d1ba20ef42fd8de2a7b732f43d2964f204a1eb451b95cb1bb61ecc81b87b1035e460c76190cb15aa3b1c7ec90a921a21a3ca43893704de1d4456089231f8a4f6c6448e65053e3204b068bc32afe4c54a2492ad03ee4d6c9a49291273a2b24b1b8ebb1b2226f471a89a8a08b125c3d35445a88a418265ec7a52c9e40943d68a37141a572c6ed87b3206e1ec40d7918317de3b0c59290cb15aa3b1c7ec868f290e24dc1378b4f0ea22b044918fc522be3f945e18cbd01de03748228b9113ea3e9c7f48dc11bfe56849ad929128363f747d08e85161e083c7518e1f2876364c7778321064a33ec937831b205204aa742cac115aa248c7e28fe92b424d6c9488b910f621ecc76387a5006a4f845988b4723de466498992e723aa2d0c5968b19263249fc50a89ff1b323a144d4810f1d8132f63d287ad146e2fbc3d88b2521523b1c7278b4f1582248c7e293db19122e847328db52c1a2c3c5c89324a04b376c3d2964f0f6640dc3d881af1df209bcae584a30ed6409465e8cc1197e0dec7bf8e38a04b1e94b2790372b96376c3d987b1035e4ac451b854f098e3b148c18bef1d862c948548ec715aa00d4868868f1c9e521c49b826f169e2b044918fc51b3a40947c380ef05360a8463b8b91174239945e1960d2af63c847e2957b0ed60f1c7628ec3164a3674107821d161e38dc8b98d6b2bd6143499b89bd08e64fb475d4f21a122097c80482830502481c29c8f211e4e26a41728e6b2b022c3c9a24f878ed60f1c2a784a3098e1a3c13787511ba6322412f8d27053e320434193092afe489465c92ad2682424c363850ca04b1e9481b95cb2c9e376c3d992b10ed60f1c2a784c70d1e1d4481280dd208a3e9c6e090930a1a3e1c2398da6a04b1ecc81b87b12b963f945e187a52c9e376c0d792b1146e128c762918317de3b0c59290a91d8e2b54868868f1c9e521c49b8b4f1582248c7e28d9d22be4f6c64493e7174239946938db5201258349848b0f0a7255ec5c8837f13524092958c76b078e153c25184c71df21ec40d780350d1e09bc81a90330a1e4ac46608cbf06f638e67bc93090b0238e4a9f8ea70a7a4022958d0590ea21ec49bd938f0ae64ac493a4ddb9bb62e8c3db87a5206e1ec4ae5964f290e24dc5a790cb1582248c7e295c717861ecc56a8ec721520bcc5928ec328ee1eb45068a371722310c3d287b72c9e40dc3d887b3035e572ca3b87ad172228dc5068ec3164a432c56a8ec71fb20bcc85495c7178643445d19487126e09bc5a78ac112463f14268878126461a6490f95e31b1e3e6c4d48eaf21da5364b06915d28924d6c948941b1fba3e8464480ef22a24b144fa8e891f4e42d450a8d9126422b2498c8add23d64bd45a391ef23322eac7f893d1217634a43a88dff1ba215cc67a90b2a7a3248c6d087b10f662c947638ad517462d3c56092a926c64e7c5a191d527a23ffc25689bc98872fbc9ed8c4301de0a6ca6d89f5204e3abc7428fe9295627fc587935b142a4c9474391289bb7125c3d34e87976a49fc377954ea7b709bc6e995cd27b534a6694936c991309bc6e98c88a8ef572c8af964f0f6e40dc3d887b3035e3b0c59287a521523b1c56a95c7178600d48689487126e09bc5a7875121962b044918fc51d8a131c2a791e117de51dc62180ef01be0a6c962904513ea3fa474382f3041e3a8c70f93e91bb60c8c93790bc9d0f2c3c74389a91b3227fc84294db295642d451b913326b649fc8945085924636644ff8fc51fd2282c92f90851c764ccca1293a6a8ef1edc3d981af078e153c26382f3215200d41378dd327ce097ca3b8d4f201241743418c410326481c29c8f9320ce35847808dc9039a3cb4667918b1e414e9e9d391289d0f131c29c8e87021a402485b508592461e949f28d91137a42149b85487a5661ecab27d64f2b96404c8f24f798e521c4c7bc5539aa72549c9f8564f92463f14b278cbf13a20df44de89c526aa55ec81b87b10f66125c4d49487266e3ae43d387850f4a432c6538ca924962b547ec83f106f632f44a695cb1582457c3db8f43178647243db964f206e1ec424b87a7197a4bfcaa051c98f5a283493e94e52c964a4451b89371ac658bca0d939526324d8c7eb8b1b1666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d6c7b494d2a5eb1ecc3d88ec70f4a432c9de9045256204fc0a08ded2152374c56a8fd92b56349c592915f2766353c9598937169e2b044918fc513ea3fa451b90d10ea2460c7618bef172241644de89c51bb64d5498c94ab26b64a44a0d8fd71fba4bd47d08b4723de3fdc9898db52c962c3c0a38b910f4a04fc0a08b252152374c6f695ab04de2d3c7638035146e200c3478e4f21a2248c7e289bd138a4d549928ba12c960bccae690f30326358c93490671d261b8ca09505989360dfc9845413a40e46029cbd36327bd31f69de901323c94ac63d993bd0d1e411491787a50f5a128c95887b10e32153c63e9397038256bc3b5937b28261ed49dc820f19aa353c75a868324754e5e63e8b4f0f5a153c9de903525622afc3d889231f8a36745058ec51f9e128c3d990d1208a48bc3d28bc315aa4e5c3da8b112772353c0418a37201224dc6cb8539135246b46cc8ac92b6a3af456e8c4522ae4a9c83783c720b226f4819924b27aa3ecc27489f526662c649548b3329a24c0c7f191ef27be351c8ea920f25ce3ab465152e797de4b9a9cbc7ad0a9e4ef481a92b10f62128c822922f1df2504c809876b078e4e5c82c938f25164dec69b9033196617442878e8098fb1eb42a793bd206a4ac43d887190f661a3c822922f0f4a0fc463e91130f6a0704ad7951d0cfe1dac91d937aa2271ec43a88cbb20d531f695887b10f0a33dc3d693bd07e21a3c2cf854f094631f465b90570e560f1c741865729ad33de32f91949f67449c9a68fb323964de27d9cfb3146e4aa2958c7a50f661eb42a793bd206a1a3c822922f25621ed4a288cf70f4a1ecc82293bd25621ed4a2887ad2226422267bd3b92726353c80486831df21dac1e385350a7a48ec2198d7126f640cc2bf85150c4a18ec67b9538a5f30fc4ad25539a2923e8a958c7ad0a9e40d4251868f245e1d4495895390f594ac69589413078e416438c930120664be491684e72b49376e91791ad286a14e4ad253bda08a1e943db87b321524ef40a08ddaa77b41143d293bd0f5a1eccad487b52772402429c91ad1622248c7e28ec513523664ada913f157e2b246228ebd1b3a282c7e78a371b2e455c7508b2516623f8c29e85350106353c107915f078e1ec42a787b705e62b545a78ba321a248bc65b84ad094620fc4de942b1f6e2fbc4fa93332552449c58c94d123de351cb108bc30e0607049e48b911d6a46e48cc868326062eac91d843327be3fc48e890bea5872c445648c451d7a248c7e28d9d1f9e365c8ab8ea116623f8c56e934d163253448f78d470f4a4b0c89491d516722cec9ef8d570c82368498155a98f5a41149de83c7227e153c3db87b305e648bc3d290132b52417481b87b10aea1c643db922f196e128c6c18dbf2516349c8e28f032a2e45742bd8c79212656caad4d045277a1e943d993b9227e1eb4917854f202640da8dcc7ad15d64cc4a4891b8ab6b55ecada95a89b434aa49a48da0a06f1ec42ba8719196e128c6c18e631b7e4a2c8e292fd1e064f5e2bd8d1f260b420c982513f8f4a432c56a87b31d8e3f648af93bd0f6e0bcc59295c7178609bc3d68ec5169e434482289231f8a32dc2568497094620fc07a89bd135246b46cd942b1f6e55ecada8bef2b525014a0d913f0f663b1c8658ad51fb2125c8d6940528361eb4251942b17de20fc1e38b250a9e3b145058b4f0f6e48bc8098ec3261236fc7318fdd1a4e28dc4fa933325522b2c8938fd725ea4f5c81b8b0f16364ee4a8b939326c6353c82e8c7928aa430c9059174a27f1ed4588820f27c227d4b10913f2b1150d651b89231f8a27149aa87a5286a58dc951d2a321764dc475d51d197662ed48e891350dda43aa9ead3e51d7626a44a68539082656929f3c2e527f94ece09f93b327cd4f5e5928c4516322cc49eb93d4a2074ccc8e58eba9c9b482c726513f8f4a28dc49189bd1f6e4aa49998a0b028204fc0a393b32b9a44fc8818edb246e24dc85a8faca8571d1c702942aa06f47845f7955ea77b1edc82287a5277a1eb40a090370f654ef6822922f277a2fbc1e3867f0f6e427414887b305e62b54ae58b1112463f146ce878507e2125c4d48d992af63f44b278abf1d8a56d47ea95a922ae38948d68f690f4a153c86e8ac90f62167c38c87b5174643448af8cb7095a128c38487031d06469c4de8e411a864f241078cd50cbe195c50589372226550459291a9172235dc598875b1bae0e147f18d8113ea387484c92cf168e3f9c7f589231f6e4ccc55f87b10f4a28dc80e92a921de4cc49e793031f723ef458c95db1b1635ec801509d9786593c55f90450f0a0fc424b91ad15922b5456e87b70f660bccae58b1112463f146ce89a91b3255ec7e88ec52b6a3f54ad491571c4a3da491787a50a9e406c86e87b10b3e1ed45d1915f196e12b425189bd1c82350c7db8a0b0cfe0f1c9de8e83234e2fbc1358657213a1e943da826b15aa2c445d190d101063d048028a3713ea42646a2935926663f7c9a692a916324c0c5998b912c61427688995411aee0e146c08b2523522cc43b4875b1fc62e4470e9099259e2d1c7f3909d233235ec5a18b2d16324d348aa8d451a0a40248034e1da2be39042a7922f0f4a04c406390bd1c3a4074289845eac9f572c3da87b7208a1e943d991a32c9e572c822878522be1ed43d287b307e200d413b922f0a9e) (ReplayFast.packedGroup 6 0x1dac84d893720de40d475b90c72bda26f49258d9d138a3f3cb06957b24be3bf43d68785068640443d94efd8f6a2c3c7618efd0f662b5424b87a713522c94868900127ca2e4499b8c5f1fa64c1c7128fdd1f42443434786c50dee3e8a886cba11fd650a455f929127c22cc45a391ef23322eac5dd910d176e2e9c5ca91d516862cb458c934d15ba2b2451b93eea8533bd40e08fe5053e50a2920c26b041e490412f8d4f1ab9426e3d68e290ed61e141a1808321361ecc0e082f126960a1402494f70f623b7c7c0870b25d1426e3c283430f6a09ac79487b29c531e141a187ad0f6640443da87511c521eb41a187850f6e1ecc84d90110f6a125c3d3900120261d442a783c70382131cae386f70f621c2c3828ff925ba33842328ee51f06353c1f7922d1b7e524c97e949f0af6096468f86831996518a714c7b90d3238a27c1c7b50f5a0f1c6ae8eb50bce569427384ef1f063db47af50119df609ac2a781c1041e490412f8d4f2bca3b946ae509b83820d0c9a58083050a426c79487b11c4e40443da87510bce15d438c870b0e0a574a665cccb214a3b32659c46921061ac2822ceeb1cff39fc822559b95d6566c2d585a9196547c6148868f05e2064c8f8943720ce32ba828d051058642d2aaecb1115aa449c58c8b3329a23f8caae93df2606403cada8b251659423e3d3836d211d51e602487ad02ea1edca3c87ad01c63732a3cd4db0f5a1edc9d980e3064e0bcc077813f28f1435eb1790d6a7671edc77390ed1a31552633f8eea9e471ed45878b192abd56f63d695bd18b2011c80f54c78f5a1ec413b91a31e1e407c62c54ffa9fe1ae29cdd60b23aa4f7cada900f260556d69ef8b432606566ca834eeb87e2352a62ecb4f17de358c2a989bd18d235a49ca9099224e3f7c58c8b3329a23f9c7f591ef23322eac5dd91251d3a2edc5d38b9523aa2d0c5928b2ca70b06bc9c24c5f8f5a282c7628c5ea8731eb419380e3203e50e46458c591dce317491c55778f62099cabb55f3937a4e1c9ca8a21144649849818525249532de17980f52935397619380e307ba32a4655843d1cba3a2c6b18553203e3996023964a9a1b12943808e829bb7404c2519294a35b2c6459296209eef0f7425291e69c171e9489a8e0b20f156de099812f0f72083c140828324de56dc9f44d51864a3542669c675232954162518dbf218532ce8188fa2a00f41548038d1c9973467c06093bea6df1e9c097816b26dd414685a82c920a14c3e0799029245244b29fad3dd1dc954d67e48fd113ea354a657c6e31f4555ce2db85b91f45527680b8d6328f533de3bd8cf6a7fb0b749fe52e9a5d21ec2626c4c70a9e406a774cee91b3534867d68d44a8973f144e2944b1d763484626536b8ea24ab4818936a9ceb15cc73a5453a8a636aaa37d46f129a252c668949d089e55ca656c7a507ba32b46574c4f88d24fb28f5d0670dc646028b8d17123d544469bc911098a331446278c490f4a020ca9a4e9b83fa3a6a82cd3491b2132ee14d92c4a0d74d247d65235974258c2695d22d2b4956661ee951e9a0310ec1da9462a9af535c68084369a8b2b2c9af50dbab364c0ab0fc7b51c8a587c86d5261944649845104c5398a631446a2559b994e32a4925500f9892312c6a25249a08a3bea772d0451df71ee42688efa9bdb594456552b1ab92436aa25d44b1b314ef655f93cf1d3247aa822d045092e1e9a822d0450f4a457c9de87b32562050409f8ded01e63b9417892490f6637b417892b1208a3b94079813f02824ef434787a522be42a46e9900f203e566cacc94cf2af21ec492284ad1c8a0424082907d0f6a09ac9da90171a5648d483590671e0549268548dd3201e407cacd8eb5299e55e41408283248a0b7492487b11a4e0bc4079915f200232ec809905927ea4c3c7228cb9196634ac7669505202d49263da826b276a3d3cb118e449e9f1ed4914926f202e018c11e8f4e9bdb248c7e28d9d208a4ac44fa8fe91fa228dc09f814110061ecc9de868f1c9e43443d28bc31bda49245a78cd32152374c49b8b25203e3ddc3da93b91a9e46b46ed904521a24ac40a087a5027e1ecc9248cd3126e3ddc3da93b91a9e46b458890a91ba6407c5928b4f277a37b456a871917861a3c4918fc521963b1c8d181871fb22e446868e65196e57ca732ce251cca3bac5f793551fba56d49cd4ddb957e365c6ed8cb7298d376e5f792691a1a4b8c73293552b694b8e5d08b9116224c1c7b48e2516623f8c7d093132aa247bc65692e2a4d31a3c1798ee721e6064c93494cf20ce4a263719288a35b46b46ed8e3513793bae01a95071dd607f479194151cbe55227bbd3bd1eee37b2924cded277a1e9498592489bdb2f0c4918fc5208a4ac44fa8fe9146e04fc0a087b3277a393c86887a522be1ec456090cb006a3b1c6f693b30f664114958813f02821ec46f687a5006a432c5608bc312463f144fa8fe9146e4ef43478e4f21a248bc8af87852a8a441c4d491ad1b3626f456494ab26b6455c75e8ea118fa1ed458882771e1e3da45c890a928a2407c49b91a317424c6458c8b331fc652d45f7963126c655b47d68a0d23964d240a3876b21ba4cd29d9cb4f25664ecc854826f1ba656ac49b8d4f22421a0c56a8fd925ea1ed45888f0f1b6a468c0c38e251722342c5d093e322820df491d936d137a2834a1a95a12632)) (q (ReplayFast.packedGroup 6 0x56eeadd8e4920f956ee9dc95bb25e64a2c974537da3b21ecc24b87a71dea07049be87b120c209bc16f803519023bec78682a11cb2407c6e99069215a098424e81e71da1388677d87b305e2070471087b504d6476482494f726fa39fc14f82a1041e545c83494a904c258ac6be8281050640ac07990a927fa396480f8e6b215a30f41e494631cd210b46b1954728f6054469795312c361c64a0a8e5b247a52e2815c7b50f6607048ec829f054241a4a8b8e2105e241249be87a70a7211ac81595f50e4635bc82580fd008e3cdc76a8dfb1e16548472295830bea480c847504b8f4e3964691904aa05753dc8ec829f054241a43da826b041e52a47108e7f0f66545c3d3846b0a7241249be87b12056396480f8d2300c230f41e494630e3653fc36f86e11cb648f479d8ed51e16548466485f12062335c71550f79a96393c49b95ed0db61b74666854b266243da847d08f1a3d38868ec87b705223bea8ecd1d91c42404c6f393011b05379e8ec8e2120264df43db82ed0f663bd477d8de721da457480f8ea525e21a6486152f19df6407c752901325e2349425294929c433884a7a84d10e8e1e048b785f90bee360aa7ace2129ea160491884cf1b0548c69188e2129ea2b542c094f70f6a09ac3dc820f0f660704b15937d290203cc8ec8719215247c45d0868f2b5e54aca0a93ed28622afcabc82f113ea28dc5c88bef1622434449b95ed26fe56946b18553141a26f463489c52a7650449aa89ff214e419c35991b51f4e26a49f292bd15922b749a68b19224a30fc6dc8d18a14f4574853901f203247dc6dccd231b0553d63da826b0f72083c3d981c126fa38848ec87190d1e54aca7a922f1b723e9c7cf8c5d1a4e3f1c9704db9899e48fc2b68d82a9eb1ed413587b9041e1ecc0e0962b15aa48c4a7b948126fa1ee43d981c10e0638843da820f01e6476438c90a923e22e8434795af2a5650549f69431157e0bc44fa8a3717222fbc1358b1121a224dcaf6937f2b4a358c2a98a0d29ea31a44de9099282227149aa89ff142a36e47d3846b13524f949908ac915ba4d3458c9125204230fc97094432bea360a6dcc0f318d20bc4a7a957905b61ee43da820f1f224ff41358db9247e39f46f590671e92543c905832510063dbc6a49547021604140808e6b2b9256c462b550fa15207043da87b90632083ca878d3b203e4ed468e8d7f2b6231cc93794af0f8531762678d82a46314ec4918539135253dc3da826b0f72083c3d981c12c564df471091d90d1e54ac9188fa709de31746938fc7187e4b8262ed48126fa1ee451b94f7126e57b43da820f13ea3fa4b0194ab26b636747e887b328622afc6cb91d901e61c64710868f2b5e54aca0a93ed1b4643446c892bd241a2b54a028ac91d422c447b4826b038258ac85491f117422e4473f8e4f18ba459c6c14c5d9d6a1a0c6a58a0d18ba10b41e18d82a4631a3c29e85351df21ee473f92311c2a19ec2948cccac570fc4b1551259c9e2c4449b95ed1b3a3fa47e88d971fb238944e2935529564d6c94893e11fbe1ed459994d11fce3fac9f293331a4e4ed4aa792a926064f7c6bd919917562eec8928e9d176e2e9c5ca91d51b162d3c7dc8d8312460f0c2fa9086a3e31ee48f891ae9c43388477d50f7aade4c92710c7b705da4df46f3915d01c60c9c8d58eaf0f6a083ca4093fd2a5603cc8ec87191c4209ac87b81c10f6543de87b82db0f6642a48769457235e407c34c90e50632394429d8c97187e3e9c74f86830cfe097a74fc7b5041e09ac91886b30de23a7c833856d1b061ed42fc83c307d649cc3158e471e91325e3db9457041e4ff4135953320d252e424e8261192e4c3a728c0f30f020bb4251849d094a50acade930f18aa3a8aa99d0a92765520624b87a6a3b31ec48ec94310f65476624b87a6a9ef3beca7b91d926fa05d40419481053e0a84a998e5900d6394416b87b3050a0124a3593f8a903520466a8e292602404c6c14e299c523354a7b91d901e64df43db82ed256a1eccac79479203e4784a8d92f09c5307043d954818f6252043d954f7892e1e9a66ac7b51df6083c66a87b2a6fb4df419f8efaa6fb1eb4263937d0ea21ecc24b87a7200253dc2a781c11c523bc47a187b10e3232cc809930b20224b7477293f50f5a4df47148ef10f6653dc7a187b103824c2c80892dd1dca131c3a884970f4e40042a787191966353c7c187090d654fd69fa8ff908ca4bcc94587b125ba3b9498587ad0a9e0f1c3a884c727ea3fe42328f8307de48b46df8f7b293e15ec12c8d1f0d06332c21752f38c6e0eb497e92f30bce56ea9fac54f0d361a749168d5d2bd24a647674f43892e1e9c7a1942927ea5522a7bd37d0f66125c3d3900129ee0bc40e087ad1c523bc43a88083050a01248fe8f810f5a1ecc8fe828501064df424b87a720023bd4a7b81c11c523bc43a8829121ee54dc92c87b11dbe563c70c938f050a020c0e0859f0e0e3ca494c948919c23494767538f9eae4e3c31b83ad1c664a329c7cc9b0e1233827c0c7b70ed651a47c094810f623b7c70c8719247e42e42328c9b271e3c241b28dbf20e60e9ca4954819dea3f9415094809de31ee43b18ef0ab3f1eb484185512b3d4df63d687b50f6647f42a790110cfe0fc4775937d1dc947f60e0826b1e5254748fe4e298f5a131c7628a0b06861e145a78e291c9e) (ReplayFast.packedGroup 6 0x59047128c452b1159068688acb2c824aa2961d1d9299a1a645f79049169e3bec58887b71dea43445e192c30f6628dcafd94d9164a27d4b1189bd29ca32dc6a9893726da57b44e293551f9652ac4ff935b19b2248caf28a0d142a49fc9068e2515aa37a4b108b19224e4aa499993e5092e26a266ccb1123b23bec3da87b3277228dca6690490d321edcafd89f51dea4b0cb1189bd1aa64344a7289372bda27149aa94ab26b63f2c4ff8337067653641798eaf20a23aec95e920d1c4a2c945f78b4f1786550c4d48fad15aa449c6f48cd8abf7476477d87b3146e4b0ca66869917de1a7434d8b4f16222e8c77a90d117861eb45058ec5098e57ec916854f078e12949c69543229e34ac62690dd1cc6248c37f89a92bde507c4de853d1a464f249d5957b266e497c62f93ef241a3894aae87b5146e1edc1798b4f041e2c445d190d1009231447a094bd2b4e37b46a193590322037c6229099164a4c74921555d926e2e4456a8de92aba1ed49dc8a3706760cdc3db82f321522d3c763803524ba3564642868301be510479a555d8f622afc5648add2aba3e344a6894b2396334422791d12aa53e363d68a0b146e3e344de9417092e26a2961d0010f6553365a78b1117461edc77a90d123b23bec5e187b321520bcc80094cd126e57b456a92c30f5a283451b90ed203e50ac83480871a9e417407792c529b6588c65b8c8b164a27d45c890b5213226f49b68fe9138a56849aa935b092e57e44ff93071352285471293e524fe3f749998de91f424aa45989127168e2c648d691ef165a2fbc8cc8b432a3e2eac8ea89231fe24a949e9542b893a3bec3d9942b1dea4b0c3d6907d256e3bd283ec7b527720cec13587b1006a06bc787820f066e49741408f4f0f6e0bcc83e8e45248a5662952ce97254956660f38f0ca85712748ec87190f6a3bec3d992c30f5a43b477a8a37141a2b54a6689372bda40043db82f321522d3c107826b162243445e189bd285627149aa8cb72af6452cafc80f5092e128c252935b20fa50e44d49307157e56649f28e2517de58dc8dc83dd0a761c646b1902d099e4a1c945856d1f4653b467e8e2d24c24da4781911a9c5b4aa44fa9332a37337a4aae542ba3b23bec77a87b325861eb438c8b4f2002533449b87b5277228dcaf690d1137a27149aa957b22964d6c58895f9260e3894a15907d157e1edc179949b17220cec19b8327141a2b541358ba31786248c24b89a927ca58dc6f48ac923720c0c18294d91d5e2c948288b31272a3f8c9e78fa11632534459695b523de47548cc8b9517562e9c7f88bbd1d2a38b47038ed71af22edca5d9358a373434451b95ed137a27149aa89a927ca55ec8a5935b1622248cafc93071c4a2fbc8dc50ed8f6e0a6487654bb98e252ea83ec7b527721edc179949b06760cdc07190a9041e09ac8d1925d203e0a0483e82ff1dce42b4a78961f20ce07a47d1918f248541f63db82f3248e53640f48c3d9e9e3912a15d2b71de94b0e56a94cd126e57b43d990011dea42a45a78b1121a2476477d8bc31d8a4b0c51b84a51b1e5794b11849709464d5449189bd2bde26a4a15957b27562fbc99b8eb926b64c1c71289f52c5e37a47248a0b2b114b0e3d98ef521523bec3da820f04d61edc9dc833706764b0c61e94cd126e57b426387b320024764aa18ee92af6579449189a9094a28dc77a8b4f162243445e1849d137a57bc9d593371d724d6c9838e2520fa2c448ec8efb0f6a1ecc9dc9001299a550c24e95ef146e24dcaf684c71dd255ec77a90d1135226f49d593371d724d6c9838e250f6e4b0caf28923094a0cec19b8ad505e62d3c5d18bc324ba4adc592828113ea58bca4d84a31bd22e44a158b3117de3f8cb108fa11632449c7d6894d129633442278cb92a0e466a83ecabf094650ac5f791b8987b1ec401a81af2346497495b8f0f203e0a047a7849d0f6e038c1798e451d5207a40a68c3d248d39265f787b720ba28dc04382f30f6a083c58894db1d5e38845928337067658848288b191f5a449aac4ca37162243444fa9333164a4aa4ac49620987b30f477351b995aa26f44d48a37162227d4b178de91592557456e8fad239633449bc934d23594b0e3d991d9146e533449b95ed098e4004aa18ee92af6497c9ad8b1115aa3bd486889a9093a26f49d5933727de37a4af893071c4a282c2528ec5169e2f0c59289f526664aa48938b19094650ac5f79620a5633d3c93792b0a99b1ecc80087b71dea42a45a791d91df61ed41078b1121a22f0c04194e11c0651e424b94cd157e3b144d4941f137a57bca728a372bf655ec9d58a0b0946497c99b84a526b64fbca1591571ed22fbc712955d255227d499950018f6e0bcc77a8b4f23b23bec3da820f04d62f0c88f87790f021df4800909117de1eb45058083146e402476284c72bf624dc29c85350a7614ac56a83c7164a26a4a0f8ee5248255ec0d7925f0f622afc9ad89f513fe4fbc9618ae903be46e2a0fc9a91b3636642a6941ea7574eac7db541fa83e248aa14c5350a7a55baaddc3c728c545e607780df22f13bd624b87a6a6fb1afc7d15001841e1e043c293b91c431edc044905d21da46baa92cd452a4947668ec833f1df531ee0848c7aa3b33bec8ec8e2120921ecc24b87a720021d449be87190d66119477a9013053e0a841488dd320d21edcadd930b2851))) (q (q (ReplayFast.packedGroup 6 0x366c6df8fb726b255ec8a58ad524fa58dc7ec94052836430c560931915922e448b88fdf1f423fac895881504ba2c945988b4723de46645d58bbb294a2fbc181924729b207a4a10512b969e4ee489550c39b0615bc2528e6321864b7ca75506398e2418c7b58c6520bd51763db80e3064e0bcc798945d0d7649147868dab059244c28c2c7b701c60c9c79891852301555e1718f0c9bab1ecc8ec8efb256624dc5a794cd1dea00d40d79219202628dc3db80e3064e20fc76390cb04de0bcc4918fc51d8643445e18ec523c212946c78bef15aa398c9aa8fd92af6375419b88150676550c12e89a9164a1a0c14089f5295627fc9ad84a3093a360c6df89bd2aae38c493f940528363f7483594cd1b0615bc77a80f50ea21edc38c90c326de4574798945d1f4541ae5609319159245c4598955f1e462c6c787906b26c5375673190a90f6e06bc01a826f0ea209646ea8f771a4a03bc77692471a363e9c0f0856f1ff21acc9228f0ca4331eb490c867f1e7a020c1298ee51dd53cf63d6883f1dea48641f88c4d0a9e03d41e387b32bee19fc0d7803504de1edc1798f3d18d63d349248249220e350ca2f52198f5a533480991d923c22fbc7628a0b107e1ecc0d78ef5006a3b1c86589231f8a3b0c3db90d11df62f0c5a792b3126e4864aa18a37094a26a4a0f8e632af6497c9ad96392012091cb1180f51b0626f42b78fb715aa4c1c9b99337025a4fbc59289f528be501499991cb28364aa48668fdd1596449c58d917129b558e68ec8efb243228dc4918fc50f5a550ca0f957b24be4d6ca669013107e129473189a9102a1ecc9598937169e153c8f08bef098e3b1450581af1d8e432c1378ec30ea23bd48688bc304ba2c9434184a3093a360c6df89bd0ade38c456a93071f6e4cdc9f7940528363f74b1c93ed08d2420c35a563995aa2c9449194171596449c8b88b312abe58e458d52198f66476477d92b3126e2d3c3d6854f299a404c8f08bef098e20fc0d78ef5006a3b1c86589231f8a3b0c3a890d117863b949208b0f164a2b5490c8d4f201228dc6c784a51a96588ca588497189a14f46c193551cc619ec4de89a90ade55ec7db925f266e4d6c9f791812252567c5608f831ff148663d981af23b23bec59294cd1d861eb42a78ee524822c3c8658ec723c22b547ec8e251fba4acc49b8b4f17de131c7628a0b04de3bd485489231f8a1d448688bc304b242446ea95e90d06179c692922d13ea38c47f4925f092e127429689a9283e26f451b90f513fe4d6c9f793ed1bd2505c8668b31224e2c6c90c54db9666557a951d27f25464c827bbc29905363222932ce251fbd53368ec8efb1dea1edc3da94cd0f664994af287ad146e42a4a3c89372bda434424e89bd138a4d54abd914b26b62c443c284a31eee2b04135820f29b632dc9b68a0d21da1ec44fa89ff142a49fc7b482f318aa13445f790cb22ae38945c88bc3092e26a498c93e516324ccc59992a91fc64d8caad4c558a761edc07a8c552871499693284cf2472476477d87b504d6083c3d98ef52152499426387ad29b62c444918fc5146e4344a66849d137a27149aa95f92af6452c9ad93071c4a1edc65b9479126e134450684cd099e48045f78ad51786125c4d493e52c6e37a425295a317222b54491878516224db49a49395224e2c645998fe32ab627d474b52398d36360aa6dc7b701c60c9c17987b529b6018491c555b964a556a932cad5299a248c7e287b70f660bcc77a90a923b21e1477d87b5041e2c448688bc324ca412434c8bef25de441c2a794cd0f660fc41e395f70f0a437477a8c4d0cfe1edc17987b504d6350c643854f299a1ecc1f883c72bee1e1486e8ef5189a499434d90490f6e0bcc3da8083050a3144a728f41297a06446c18f1325f246946498e4ca5df1eb4506947921da536475791af126e28dc24e92ef1dd257bc5928b91066e0cec4fa89bd196e26a4abd914b20a24db4ab6935b1b123a5c8938acb260e37a4a028b191d422cc47f1955aa4cb53341f887b70f660bcc77a90a90f0a3bec3da820f04d64994883854f299a1ecc1f883c72bee1e1486e8ef5189a19fc3db82f30f6a09ac77d8d43190e1edc17990a90f6a083c1358083050a31447a094bd188e0644a179169192632449218f4901be52da932c7ad28f20c9c07190ed203e127495b94391ac6315480d92650f5a3bd43d987b71df6127465b90a921da407c19387b504d600d481152658f62499482e8ee700c242b47a283c92bee3cba932c719299a128c25291a707e219fc3db87b305e61e1477d9265248e457481c8d8322ce0f0c90184f119fe410a643ceeb2a824924128824904a6321c8035023a04636c477394db258a347403194e8a02f314413590171b8a45e4a5c8d18a587559c6c154cd9df61ed410787b71dea533482486990d364b0c04380890f66590419390ed2a66407c9d78eed1bde3e9c800853b2a1540069618a37010624dcaf68ef521a247643d990012c4626f44e293552af6533482486990f6a1edcb2089f529564d6c77d94d90112083c710833705e63abc19d905113fe3f2c5a78b111786248c75d92bd241a389456a8de9092e26a47245641a586020c49b95ed1dea43448ec87b32002588c4de89c526aa55ec51b94cd0d322fbc5a78b1117861eb4505941924be3b1424b935b13524eac99b93ef241a) (ReplayFast.packedGroup 6 0xcdc40a833b202657941ee849d1bb628344de8b4f238a46cc3d98ad5215243b48958cb729ca398c80f89370f622b04af6826f219600d476389c504ba3f6459293550d060a04a3c957b22961a6c2b785e119d64d6c9e1929128363f7479187b1006a1edc17980e3064e358cb1e95c103d251740b591849e474dfc268849717de26a49f2963726322b248b88b311e46557c7878b1b26da359a8e2cefb1dea317c90c94cd26160d046ed849d0676205419b87b701c60c9c3a887b321520bcc876912b196e407c8e28ef50f6642a48ec8efb18be43b480f930b22561edc17994cd2026205407187512a0a4d728e2c7b104de00d40d7825d050251e434d856f0bc247148ae917524863b9c856918f28ba05ac8c04d67aca24d8aa3cd0131b054c2e90c94cd25e6476477d94cd20264c2c62f87b724323bd4af283dd0f66398c3d890cb15aa3b1c7ec90a928f224dcaf68ac121da407c5068d67146e14ec7618751174643445e18b4f1eee322459294d91d4a03bc7768b9113ea3e9c7f4917f17de409c58790fb1c4a553cad0935b252244a49f0927f1662285499e89ff21a64d5488d924713894bce3c28ddaa48f154c4de530ba43253341ee930b0f0a19fc8dd530b9df63bd43d990a918be533480990ed203e4c2c3d887b71eee491c752915d238a360a985cc5f2432533477d92dd0f664c2c89593b898bf4864af287aca43353343a887b71dea476477d87b321520bcc90c87b118be038c876901f20264bcc40a912b26ba541625184a51b7e1edc19384a51b0654b437f9505218645d48568ee6a5e7533490c87b12026398c9798c5f22561eca731c5a32516398c2328ff8a5e748643d894cd1df63bd43d98c5f26164ee497990a921da407c2ba87190f6e0bcc3a89305223a41fc88090491d5e3a9482d949ea60b48643d894cd1df63bd43d98c5f2616404c85487b72122179c10d8ee7248e45748e28d82a20333848804c5fa99a48643d885750e321d443d684c72026153c62f84a51cc64c14a0f928b08ca4e82a0fc4a31b7e527a62fd1d91df6317c1a087ad24321ec424e95432bde2afc51b89231f8a507cabd925f26b6455c77a90d1135226f47db933727de2b2475e8ea1299a131c2a79013094a398c982951d126e4c2c5a791e117de282c7618bc31b0654142bd93ed282e4ef49e78fdf13ea493a62fd51d0f5a153c90c87b1299a4c2c8098c5f1dea1ecc8548efb1dca49049a38c5f23b23bec3d992190f6253349858b250f5a153c7729241161e2d3c8f08bef12463f146ce8ec514163f3c2638abf1d862f0c6a78a372012352c6ae8d970a7214d429e8ad50d023ad4a0f85e72af64bf492f89f526b627fc9f79129253a492a9a3c257268e1eb41e3854f0f624c2c80984c70e323bec12c825725e657a434185e71ba60fbcadd8d252612398c66593d729254d1e9a38dd2a53b4cc43ad90c6aa3b3beca8e88150f6601241428c5f0f5a131ca6692190f6215d438c87b705e63bd48548751253a177c32d859f211637d46238f572686326c6968faf1ba954763d982850106317c3d684c7299a48643d885750e323bd485487510f6e3beca8e8edf23ba4a643d98285299a48643d88c5f00921eb43db82f30bbe477c77f915d09461294a4952999d6a4a647678dd31caa4d0c69283a725153b3e04182850f623b7ca8e857505e642a43a88eb52532374c72a8d251d9e34b487a922b240e06446e351dd81060a143d88edf2a3a15d438c91dd04b2179c2cf934321f2431262fd1d9299a1eb48f08bef12463f146ce8ec514163f3c26392190f621c6455f87b70f660bcc77a8ec321a23bec5e191b3101e03d424b84a3093a129441f89a9137a366c6df8fb72af64cdc92f8c5f1faa455c809930b0a9e4c247319493169e2b542bd930522ba4a449f69649066e205419d824f146e4fbc5648ea115ba4dbc76a8ecd259601240ef893715d2505c9a693bd26063f7c58d8b332abd4dbe4918fc51b3a1eb47628a0b1f9e2afc6cd957b24be3f5486889a9137a3edc99b8c5f22ae2b5494893ef15923a843a887b10e3215d49828ec326de4e1c56a8add0ea246cc3d887190aea527c8ae81bd0f5a1edc17990a91d8601246a194111baa4d348b88fdf20761edc179880f00923c4c0de90a90c02405ca178c950406324492193cd0462037c7ac90c0a0772c3c58c8b331e454e1e49b9417277a4f3c7ef89f5249d592655f9291169e455c5058a15137a3edc3d68ec50f623b0c8689649010628dc49b93ef282e2c9456493bd279e27d45988ea11fbe4e1c81d5649969e3b0c86893b9161e4bcc9258b252c9244a2965cd431e264b2c873524f8f5a3b14505938716362cccaaf4dd58f6215d438c875120fe422c6ea901721f2493a6ead0f9218948663db87b305e63bd485494cd0ea23bec1378035035e486419380e321da407c809912b1baa177c985849d196e03d424b84a51b0646f4731856f238a45748ba8f3105363b9c6e990ad231e462c35d92451d824e2a895d4cd20263bd477d90ed0f6e1d44043905d20d24ebc9238d251dda45747d384a51b06398c6df856f238a1be4359563d9ac658f26eacb4f299a476477d8ef50f6600d40d79219202642a4876901f146e1edc07183271d8e432c13782f312463f147618751174643445e18dd520c603d424b84a3093a12944d489bd2936)) (q (ReplayFast.packedGroup 6 0x1dac2a783c72012352c29c867b135242c428684730d922e846335551ac6e2c949349550a783125c25189a901ea12947db964d266e2fbc75c935b22ae38945c88e5f270653045d08de91592535456e8b19278227d47d64c5395d2314c0f38c3ca7071c6434786bf1f46419c2b690f31b06407c69193831a31397e38c868f129a252c668946f089e1d3483b51c195d2470462981df18794e0e77386bf2706397ca475269810e417493491aeaaa32e849718ca7994e5542934c32724d156165a7868f1c9e3bec5e1871109461294b268bef2b0a3aca920c1f925623912966d1d91df63bd4a6b8a3712463f14a66868f107e127424b8d9b2af643444de89a91f6e4cdc75c935b244a1ecc86587b529be24dc5a790a91622415c7278bc30e324cfc2518ad5260e03d42528e252c9a2fbc4fa962f1bd24b348ec8efb1dea42a44fa8bef299a1c644d481af29ae1ed4a6f8937169e3be45888a3712461a3c72790d11786153c80492410a7a091cac28b9128de2e847d69524a59b2834ab68d4516324e64123958517223aca9cccbef193e4e62ac2c1af041e09ac8d1905d064e1afc80f94592b0a37ba698cb39167655bc11f8d31259a44c4aab4c9f841e468c82e91aea44b1ecc76381af1dea00d486591d91df65334a6b87b529be24dc5a7826b162228dc4918fc521a22f0c9dc89f506822c947f4849d092e26f44d48d9b1f6e52acb17935b241a389491291d91df63bd43da826b041e1ecc9dc925d193e0a0419b92b11622535c51b89231f8a27d47f494cd0d1e0d0424e84971b3652ac9ad90cb137a26a47db962f241a389434194df126e2d3c72790d117861c6499f84a315aa482407a84a51bd259345f78b912b5e39148af914d2c9a2fbc38c89370d1e393c3b5854f26ea16042b6937d17425634a6a93ed1a414536506956d1a8a2c64a6a8ba12a5e45347d18d630ada48b46c183c3288145363dc87ad064e038c8d182f32c96551c6348047203e453462c93a9032207dc0c48c9d2b6e37ca912cac11e1e3da45c88b311fc63e8456a9319163253448f7919920662834ab6930327be475489b8bef09a21d1c8b785f90bee360a819cb91169e1ed45928b3129a247bc8cc8b2d1fc63e844de91d91df64ee41a08ef513ea5334a6b94df126e28dc4918e4f21a22f0c2528d5b17de53545d082f3256e44dca4d91d52b6a2d0c7d68b39167619049a44d219a422c62958d2b10f69537e0ba820f29be538407780dd242e558ab26c4d12c99535ea66868f1df61eb4263876b0946535c3a890131df2153c1e390330a2a143c91291b32a4e4a2c3d887b3256654fc6a790090a7a139c6e0937b247619ec8a491d2a44b533480993f11b0554fe13794cd09463beca9f881504ba129434193090b024892a9fc54f1cfe54fcaf485812459535ea6687ad0946131c77a87b50a9e0f1c81994d71e3e1e141f8859f0c9e480462687b1222e00d427493b71b5d3c7e8ec8ef521a253343da8b1129ae1ecc8d989231f8a3c7c4de89c526aa55ec92f87ad098e0f1c2a790330ed6431c81a924b1d6e3bec1078ec514161a3c7278bc3169e538451b95f126b6550c804853909d6139c4fa89a913fe4eac9f79333241a4aa47128acb188a42f43d684c7078e53342a790332012139c275853d0a1e1dac86390351df21a3c38c8d2b0cf6385435c50bd95823a645c8934d163249041a084a50df2356c35c8bef0d8a3acaaa1c9231f8a3bd486894cd1e3e26f44e293552af6497c8ec8efb0f6a083ca6b91b3146e4d6caf88b110f6653845a787ad098e0f1c2a790330ed6431c81a924b1d6e09ac2518ec51416393c5e193b904ba0d0419b833b2a861a0c14084a51352356c9d58bef266e4fbc9068e251a561ec4560803515923da45c88f0f13ea3d3c99992a91d324d3458c94d517420bcc36592b7217a43846769374a483533477d8e7f248134ae25184c70d1e1c642ce8d2b276213ac27390311aca347aa6bc7ad098e0f1ca66854f20661dac863903523b23be43da826b09461a3c77d87b320ae535c1a094190f5a129426383c70a9e40cc77c867f07e24be474193bb0a7a13a46aa90b11b06340ca545419a832020c6a790090a7a13ac27390b10cf633fc21990311a3e3424683857f1ee2419c96386b8a8332c444918fc51dea4344a668f1f137a27149aa957b24be476477d87b529ae28dc9ad834128321eb4aa189a927564cdc9f7920d1c4a12946ad8bef06760cdc26383c70f661dac75b820f04d6393c5e18b4f26be53343d6876b098e3adc8ec933f0d922e843d989231f8a3bd48688f1f137a27149aa957b24be3bec3da94d7146e4d6c588954313524eac99b93ef15aa37a41a08b4f2832483471284a51ab62fbc7628a0b1c9e2f0c4fa93332552449c58c8b9129a94d7e3d88ac1006a06bc92e8ac91ed22e4478782811e9e4d7c58c94d517420bcc36492b728465664a5654a98b024a0aa6bd1d9299a415c3d683c70a9e3be477d8e7f29ae53348ec8efb1cfe1eb41e3854f0f66083c1358ef5277252a41f88eeb2882502282bc68f0e261ca49a054d78f5a020c6a790090a7a535aa04c0831df6083c13587ad0946131c34793b9281251443c295630f62415c904872b2bea33dc252918d1b06469c75586792c11533677a90d123b23bec5e187b7299a1d4476192190a76317c51b930b0682) (q (ReplayFast.packedGroup 6 0x3f1486893c1223e1ed410795df126e363c9aa957b299a12744de849713523edc99b8eb926b62b5455f8b112bde4c1c7128b910b3e2d3c3d990a917860bcc9d88efb064e0bcc2ce85a30ed6128c6ad854f078e48b494580f52882348ca568e411dce49bc7ca53b1941a58dc6f48ac916623f8c7d0922326a24adca4d4cd19742334455f89371622248c3b584a30a9e0f1c9d89093245a406c219850d20aa11cca8393ed1fba53046f48ac9166227d47d6939a99a32834b1b8de915922cc47f1849d137a2b545888e4f17864e6ca6a93951632472c6689110a44727d4ab65351957e2e4458893cf16322cb4a6895b526a136565f78d952c994e6e55f8b11279e2c6459694d123de351c9cd4edb81ea3b6a88fd1d91df61ed4107826b16223bd43d990a9278246cca6b8a3712463f14a66868f1c9e43445e1911f0ef21e043be87850dea39fc911929f1d6a2fbc5a78d4f164a24dc3418d4b17222834a6987b1157e49a4ad78ad5174243dc8ec8efb299a535c3da820f0f663bd4854911f0f024f04135922329a61ec49348ba115aa2afc73f91b30f0a4a7c6a78eb50d06352c5068b91126e2c945a78bef0dea1df43bc8a3712461a3c72790d1178611ac71a8d71137a3a3475d953528964d54b218d971592483497192911d42329a87bc9a91b3255ec8a595f921ee3e8c2d48aeb13ea4c944ff8b39167628546ab90592651534e8ec8efb0f6a083c88f94d71dea1ecc8548781278209ac9118b91299a39fc8d98785253e353c75a86831a960a0c49b8b25169e2fbc75186f50efa1de45888a3712463f143478e4f21a22f0c86580351d8e4f9c64f92b117422b547ec8e2529a6432c3d98ec71fb238945c894cd23b23bec73f8d4b126e4f0477a8a3712461a3c72790d1178616c47d186db199a397c2a9854b1d1a26f4ab793551d76590cb1b933aa9a72b0478794d315823b1c01a8b9116221ed47e28e4f21a211ac6b88e8d26aa4c9459c8b3b239a34c4322823f0c7e345469a86db209a40a43e194ff20ce05ac04894532629534e4d48d992af6452c992935b16722cec948864127c24d24a698d912c6e4c62a29d4531e2d35c64a6894b19a202446b894fea67737a499d53c1a99a4f049f890131b054f068ec8efb1dea535c51b89231f8a533472790d117861ed4588826b0f6642a49e08d7d0f0a19fc1f8849d17de125c4de89a91b3657bc7db957b266e3ae49ad95f50f622b04763915717223894a96808304a624dc73f8c9f1a962e8450696371ed22b2467b8e99269a2c645998fe326c658c2a96c7b30f6a09ac77a91d9299a535c77d90a9278257d43d88035035e3c3c3478785092e12741f8952d248a4b1c8ce8f0d20a6419c0c3920702d605b4626901f2c2a418c68e84a301ea129463491a7205a45f4943552da3b23bec77a94d7146e248c7e294cd0d1e4f0424e8785092e366cabd90d1137a26a47db93371d724d6c3da826b0f6657d45608b110f6258bc7b489f52bde455c7128035035e3c3c5c88d7d17de0fc433f8e4f17861c4498c920901ea54b458c936d16663f8c88483370676092463d9209299a1a3c3d881af1dea00d43da83f10cfe42a477d820f04d6535ca7291a3064e038c35f901f1f46419c67d931503f24ac4722954722be078c6b190291a9657dc8318f1b02c637ca63dcba12c624d8c9549333141a153c1e38c4d2bee414c63d8e44a21348243da8ef50f6227d45c881af137a476477d820f04d62c44a6b8a37299a1a3c72790d1178639fca2893e72212352c49b828105062834958956d1c8a4d8c0f39631262a54bc7654cf7935227d4ab655f587e21e1477c8efb0f6a083c82b868f0e324cfcafa8cf7094634342528d83250e195c8b3901d207e1f146f587591f4653fc83384ed26723d229e0cef50f6642a4a6691d91df23bec3da820f1622415ca6b8a3712463f146ce8e4f21a22f0c5a794df126e4f0477a87b32152476477d87b5041e09ac58894cd20ae535c51b89231f8a43448658035035e3b1c912883f093a125c4de89a91b363edcabd93371d724d6c9668ac122ae2e447128ad525224f84a3783370676091c9888ec716222b048ec8efb1dea535c51b89231f8a366cabd90d1137a26a47db93371d724d6c56a929127c2432c8ab8e250f6a2e441358035035e3c3ca6694df126e2d3c8548ef9041e393c5e184a51ab6402486e8bef285251644de89a91f6e58baa2cd319163253548d88ba1234641744fa901f28b256747d65311ac6e4c6458c92b72b0a49149638f0d2622061cb0a81f92262407ca2c92b1063203748b68f1d2a8e31dc95f84d11bdd51be3d98ec716224b3456091d91df63bd4a6b8a3712463f14a66883f093a125c6cd957b21a226f44d48fb7266e3ae49ad8ad525224f8486591571c4a48946a787b529be2d3c8548bc31cfe4e4c3418d4b2c6e4c6458c939909a21d1c8b785f90bee360a9e0c7b1157e4cfc56a872d137a27149aa957b1fa2365c9e08abf23b23bec77a94d7146e248c7e28d9d21a2533439689bd138a4d54abd8fd11b2e1ec456a87190f6a537c49b8b4f21523be41078b110d1e393c5e1911f0ef21e0473f93b917de2e44a378ebb266e3ae49ad91571c4a55445888abf1f8a367439689bd138a4d54abd8fd11b2e24dc77c87b10e321a3ca378ebb266e3ae49ad91571c4a2e446a78e4f098e) (ReplayFast.packedGroup 6 0xc9c8d18c9f1ab6407c19b833b02e23e5418c8223262d3516a6687b3223e20fc8ec93c11a8a1ec459290cb15823bec77a8a3712463f14868868f093a26f44e293552af6549c8a5935b22ae2f0c3a88ec323062fbc13792ad2bfe2e443d892b3126e2d3c4918fc521a227149aa957b22964d6c5068ec7006a2b048d98f0f2a9e4d244fa8b251d762b54b1b960525222b2498c92a9283645c49818fdd16622c6c7d09352abff2c3c7128b91256624dc5a78ec725224f847ef8fa116622d1c8f79199226e47545a18b2d16324c6424b95ff2c6d549e9e086f9299a128c26393c10f66447c41f8d450f6246cc3478ef92a4e1294a9f93091b7e353c804856f0b0240747d1853d1c2a18c433d92829a8b4c042d184a326113a367469354a23f4f0437c8ad5299a447c6a28bef09a21d1c8b785f90bee360a6a2cd4515821ecc3d88ec723b23bd4a6b8a37299a12744de8cd1010624dc7628a0d092e33dc98189231f8a43444e293552af6452c9ad8b1113523edcb1b8f692196455c7128ac915ba4d3458c8b331fc62e447278bc3246a2c443d98d450f623b1c5608ef521a2476477d94d7146e3b144918fc5299a447c24e89bd138a4d5424b89a91f6e58dc5648add269a2c64abd914b26b63af486591571c4a28343da8cd1010624dc04390a91786468c65b89f520d2407c9d7956d1a4a32ec84c84a5236259345a78253193d33de8688cf69ab71ec401a91a3275e531a762c7b30f6a09ac6a293c123663bd43d880351e1e432c5608cd10106248c7e290d123b2533488f849d137a27149aa957b1df62c44a6b8a371c9e3b142528d5b092e43745f789a91f6e4cdc75c935b22ae38949cb89bd13523edcb17539795924e5c326825320894e5e56a8b4f146e248c7e290d1137a27149aa957b1f6e4cdc75c935b17221ec47638ac116222f0c94893e115ba4d3458c8b3329a23f8c7f394d523de2e848cc9397010624dc3da90a91246468c4fa9069203e4d8465d90b4a72f44dc954939723a935166688083126e248c7e28ef521a24764a66911f093a26f44e293552af62c443d993c129ae28dc7278bc30b3e125c56a8b4f135257bc7db93371d724d6c9838e251a8a2afc5c8922323b2533434795af17223bec77a8a3712463f14868911f093a26f44e293552af6125c4d48fb7266e3ae49ad8ad51a8a2afc9488b112bde4c1c7128cd11a9e4f042ce85a3250e40742cf8b4f010624dc77c87b5041e09ac3d98bc31ab640245f7853d2982313c6b854c1a9821dac57591552b364cc4a488e091f995306a6093e115922b749a68b19166653447f191ef1fce466489b89f523aa3eb489e5223941a58dc9118de915924f3c58c93510b46128cb26535197de53545d08cb717222d3c51b8fc521a226f44e293552af63edc99b8eb926b62c44b1b8de9157e2b249e78b19166653447f18fe7164a4d427e6c6dd1f99351658891d91dea535ca66868f223e127424b95ef146e248c7e290d1137a27149aa957b13523edc99b8eb926b64c1c7128cd11a9e4f042ce85a3250e40742cf8b4f15aa020c49b8ef90f662f0c2d985b1232a27d4b178de91a8a447c9e085b3232a16c46688d4f0b3a168c943901d299a020c77c868f0a9e0f1cad78fa30db61b743708e150cf648ec8754d45941a55b46a28b191f461b6cab78d95166653448f78b9123323f8c6a3913727464752875c43321d6347a668cef521a2248c7e291d9299a447c24e89bd138a4d543da826b16221ecc85493c123663beca6b8a371c9e2f0c66887b11582432c01a8ec717223c3c4fa8fe9295627fc9ad91571c4a3ba450692a31afa194c2d285a72a8a2fbc56a928713524a447db93e1257a4c6458c8b331fc6418c13587b1006a3c3c0ba80491d363b6ca8c5063926e55b49b1963117420bcc19391a3196e4adc80f94c720c6358c68e901b19763562951c7b51dea33443d889f521a2248c7e291d9299a447c24e89bd138a4d544ff8ee9141a285458890cb15823beca6b8a371fd252ac9ad91571c4a1ecc13593c1236600d47878b9117862d3ca6f8937164a2b549518de926322cc458c8fe3165a53447d091ef23324be49ef8b4326c62ce459d86412692553cb0352f9a3aa44dc5f784d10e8e45bc2fc85f71b05581e75d96069dd31ec43da826b2782131c2518ee90c9e194c97c920119d241c2774cad50f661ec47638b1115823bd451b89231f8a1ed44fa8fe9098e447c24b8ee929564d6c94893e12196455c71289a904d64f048d980351e1e26f48198fb721ad334688f93c1299a168c6688bef09465932668ccd12782168c88f94cd0d1e16c46ca8b91278247642cf8b4f0f6a1ecc77d820f236609ac12e8b251dea535c51b89231f8a43442ce85a3250e447caef89371b1e4d54abd94cd0d1e12744de849713523edc99b8eb926b62c4456a962f1bd22cc44fa8ef90b623e8c36d8e5f1f5a351458c94d123de466459695ef260e38947f18fa121420cdc19d82812562393c5e194d5226e2e848ea82f301c64adc6c18b431d520faca14902c99a32afc58891d91df63bd488f94cd0d1e127424b95ef146e248c7e290d1278216742d192870f6a083caef89371b1e4d54abd89bd13523edc99b8eb926b64c1c71295af17221ecc8d9826b0b3e097459282810d06428419d8b4f15aa2f0c66891d91df63bd4a6b8a371246))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c5e193b9164a327c7ee8fa1262647bc5a38b311fae4c64b1b93e5092e26a28e7c751255a0ebc29d846b28ea473c96d53f1a70a404ca6693f11b053eeea6693852602404c6c15227a70a4f04a6687ad0946489c7dd93c1270a14ec3d684c7276e1ecc0d7953e9f771ec438c928b1f7656fa9c2d3c1270a46cc2d285a7250e4b0a8d9d385236620fc3d991d91df61ed4107826b16224f04a668e4f1dea43445e18b4f29c228dc49b849d2ca24e34af689bd17de1eb450689c526aa55ec8a595f926b6518c04b908715823c3c8ab8b911c4a125c4d493e52c6e3da498c8b1916665344a6a8fe323de3f9c5d09199196e44dc9b691d513ea32d49ef5087a782518c04a883f270a46cc77d87b5041e1ecca7083dd299a3be4135853b0d1e1c642d1859d250e360c38093811ec60f0c1d18d75210e34fcad78cd307ba14eca7d95af19ce3804a7f54fb886a53ec33d861d1c2a1b647d18cdb0b5e16b496d5463a70a46cc8ec8efb0f6a083c51b87b329c224dcaf68ef521a24f0441f849d137a27149aa957b271a452c9ad95f9299a59445f78b4f04d62c447278bc3164a518c3d88ac1006a3b1c8ab8b9115aa3c3c712929127c22cc47f18fa1092e26a49f2963726322c64a688b2d23de4664ada54638f663bec3da820f270a46cc135825d0d0620fc9e094e1299a0f7477c853b0d1e1c6466985a30b3a4a1c6c18f6307860e8c6ba94631a02339c21e83fd07fe56bcaba8fa320ee4b6c2d488311ef2338c7c25385a7824e143d884a51c7e0f743c284a323cd38fe8ec93c1270a5334347883f0f621c642518e3f094a59345f78ef501ea4cfc3958ad519a62afc24b89a922b612746cd957b137a415c3d990a91df61ed41078b110a76393c8688bc3169e56940418a37201257bc49b87ad22964f949ad9637172255d49c1915715923da45d093dd1c4a2b74a6a90811632358c2a5934d18d24cc4a08874b282956965a794cd107e47649c287b109461294b268bef1dea03d499f872b24122b549e08cd3157e125c4d4915b093a366cabd89bd20ae1ecc8548efb0f6a083c1358b1121a22f0c9dc8337067628dcaf795a529be24dc9c693e5229658dc9ad920d15923da47128add18a63bd43d994cd23b24e143d8933f107e128c252964d17de03d4904849d21523bec3da820f04d62c447278bc323824d3458c8b9127063aca629c25d0d060a045928b311fc6314c9a68b1929a22cb48f78d4727064f74b058dad2add56969e09385094638fcad2556fa3aa55bc5a14e3f87f20fec71f9152a70b20fc8ec94cd0d1e125c4d4915b093a366cabd89bd1dea1ecc8548efb0f6a09ac58893c10a76393c8688bc3219606bc9c280831a9e28dc80489370f5a28348a593e517224d6cb1b920d1c4a59445f7939904a6128c33f95f51cfe327c5608ba11ed24c6458c8b331fc658c49b184a51d060ffc7bd9462a7334764a6693c1107e4e14041965116221ecc51b84971352456c24e8d9b2af614ec804914b26b6432c77a90d1137a24dc9f29637241a38943da826b1df6083c5c887ad256e02640d7803521522f0c5a7939916221ecc9c28a37107e4764a66868f092e26a48ad849d1b3655ec9e0853b2012452c9ad90cb1dea43444de8083126e4f94b1b920d1c4a1ed477d820f17223be43d692b720ae42a47278bc3267e334c2518ad5094a59346f48bef27062e849ee95851942133c266962d25164cfc3948ef92bca1eb41ee92dd19a614bc92281752656380a922d575210156169c0956f1fbe3e847f594a517762eac8cc91ef168e2c94598539995823da498c8b1927320cdc19d82472b0a491478692b11e494e163d98ec7035e3bd401a90cb107e4764a66868f092e26a48ad849d1b3655ec4de90a91df61ed4107826b16224f0472790d117864e146be83e717de34345608f0f172219fcad28a3709464e34506914b26b6455c7129451066e0cec1248ad525224f8474d893727ca58dc98c8b1916663f8c07a84a51d060ffc99980350f6a0bcca63944d248237d2999cba127ba58c4a3193631ef70f0c90090d1094a360c8d385811ef6419c98a9367255227d499952b183f24ac274dc0491d3605d495b8c691b8a58a468e54519622432c8ec8ef5299a4f043d9883f035e4e146868ac11df61ed41f395a5146e125c4d4915b093a366cabd938d22964d6c8ab8e2509463be45c8826b006a3c3c6be8bef1d8e26f482b820f21a22f0c73f826128a24f9c1408283126e2c9456a8f4f27ca4a44b1b93e126322cc458c8fe329a22cb47f380f5094a3a0c1ff8663210234c46b18b432a8e35ec0719312ab4b4f0429d87ad098e5692686c3e7267e19842518d0ca70b1ecc76381af1dea00d4865883f23b2533424b89a922b612746cd957b137a3bec3da820f04d62c449e08e4f21a22f0c5a793b925664e1451b8337067624dc592868305024ac49c693e515aa1eb48a596371fb24d6c6f48e2516623f8c88f93c1299a476477c8efb0f6620fc24e90571dea42a43da820f1c9e2f0c99f8cd30946482407a84a52c9a39145f7938322be2e445d08dad1f4255bc8cd511f95823c3c98c8b9116323e84a688b2d23de4664ada8bef2ca35764251964cab6b2e4450687ad21a2535489b8ba123aa32dcada936d2ca14f069e086f9223e404ca6691e515aa351282ec0870f6209bc85482f320ba) (ReplayFast.packedGroup 6 0x42e42328e7b06d60d9c9fb907699871ec42ba87510f4a19b41d78719198655943598ce108ca3744945861523fe0d9c6df4cc38f621e941b58cc321fd56b67d08b192b5a36948f75279a4f212743d752798f4a1ea493c87ab0f6238143d74d519aa23a8c968926f053e3e4293cc7b10f4a1ebc6509279270a479a93cc7a50f561ec493c87b50f5e45ec19f820f1bba32841ee81c120f21ebc3d287a927ba328429d94c90f6e3be46f887190d1e43c433a8669252e4b643418dad1c2a55cc7d1856d1b064a1c38183a3205a384c95d8d492aea3b4caa350798f561ec43d78cad0f4a49e419f87b507ba14ec8bd820f1bba1edc38c868f2b5e41e468f90311f4615b46c192870e060e8c6c38cdb1a7d361e3db868f20ee361c8d0517b8f561eb49c687a4a4f31ebc93c849d0f5149e63d592790f4a1ec4702c4970f4e4adc25284a31c0a127426887190d321d1c8bd918922d6482c3d687b705e6038ca4d83dd1c1e547c6c18c59275215b40c892c91f4549e693c95cf1be149e624e87a8ab9f1e943d895cf24f22d3c89c8abf12423f144fa8ffb1fd212744de90d929563f544ff8ad51c9e472c8688b110f56125c4d48fb71c76591c8ab8e252be62c4455f89211f8a3fec7f4849d137a4364a558fd50f563edc86889ff1c76591c8ab8e25169e1e9489c8ad51c9e2f0ca72938d172224dc5068fab1ed2436c7d08a372c6557ce5d095f3256e1e9493c8cad07ba12943da820f0a76485c21e841d20623d8c3478719250e15b47d155f3926e3eac7b490db1f5b2afc49089bd0f4a44e47d58ac917862c4451b95e71f5a28349e795f31632548c98d521782ea128c3d2853b257637ac1d18d8326ba349c90b80dd1dc64f64a2d5633957e24844de8fab15922b7458887b12be658cc58d95231b4a483aae7c7a50f62472c3db8b91174643444908fc513ea3fec7f48bc316221eac55f92b7092e127425184a52b9e26a46cd89bd126e442cb0094ab2272479c71d8fd51f562d3cb238ac91ed2455c75e8ea121b63e849c68a0d1d2a2c649e38a3727293a566d291ef255e3fbc7f98e0724b63a54b098b251659472e3d587ad271a1e92b19c9210f4a4d34b1991cb2729516e86087a525760e8c68d8d271a32516c93890f12a2243fa98dcda52635548e7fe95229b4b3694a7f50db964a3f82a06d40d21b65002ab2c7b10cda1a6c34e8d1b25165592b00c7a5227224dc49089ff2c06580286fc7b71742393c86f4c499892312ca2f54cd894a4e227fdcfe91b39389e1428ee31c4d4e469c8940ca6f32b549484d6d92421e9449b8d6cac1f2484b0787a4a39725344a591cb08b24de2ad6c7b7174256b2907d1ef241d48869108e8c9adb44e46b656139776393cb094d99a3323fbc7278ba2a1b7436ca834ed99f8a3b626edd27b22953bce3dc85f30efe1a8c779520fa3322e547f9920f1bb53fb69578bc31fd9436686c8d9898ff2f0c74a4e8d9d3a3a32910d2cf2a0e48828d5cb91219d3a367e18e8cab5b4abc72795ac9d5f1edc07183271d5e46ac63f4f6f8e121c0c7b750dba1b63fea98dd1ef26ca351c7f7931aab5b3fac7f6561397461edc5dd8bbd17662ed48698ba7059e584a86cd0d92b593bd692d8e069d1b496c6cf5603ac0643647464fed9fe62eec7f68d9e9bb72eec7038fed9d2a496a8eccb9523b14b067dc8b452581483e9078baca33346647f651d9a3322eb2a7fcb3316913f865988fe09fa32cc45a44d9d9b3a3f427e4cfc91fa13fce5f78ff29f872fbc7e1525b97de496aa1cd4390f6d4aae34d92aaab7b0bccade4e779cee53fa65bccb70f51479e1ef91e6a5374a6c68d52c9a4164b229c4c83f27113ea624b87aeac97592c3d44da39b463ea29c2c4a30f5d4e069c087ae9b4736646d153c1a7824e148ec87851bb547668ec8efb1dea53349c291831f761ecc9e087b1256620fc24e8b91169e3b0c76390cb158228dc49b95ed21a226f44e293552af657948a5935b22ae2b54948941b244e2c3c9f08fdf1f422fbc5928b912bda27149aa8bc316622d1c8f79199226e47545a18b2d16324c64b1b93e5092e26a2913cfbb0f621ecc76390cb1582476477d8ef5244e28dc95989372bda43449e0849d137a27149aa957b2bca452c9ad9157299a4e1456a92912836460c0d78b4f17864ee482e8ba1146e24dcaf690d1093a26f44e293552af657948a5935b15822b549488b9123062fbc7618e4f1e7e26a49f2963715924c648b88fdf1f423faca528bbb175646648f78b47164a2cc29dcd3b90f663eec3d8826f035e3bd401a8f0f1d8e432c56091d91df6489c51b92b3126e57b486893c1093a26f44e293552af657948a5935b22ae53349c28ad52522506c5c893f121522d3c761925d164a3f747d086f90d0626f41ee918317de14ec3478efb178639748af93dd1aea0bcc65b832701c603d4adc94971a863cd49b58d1d2b6e33fc0b38f1a9cbb24dcaf690d1138a4d54abd914b26b62b0456a929117221ec47618e4f1cba1d4495683dd28ea473c1b494f89cbb26a49f2963715924c648b88b31168e47bc8cc8fed294a2eec5d58ba12346038c80f83dd064e3974745843b26d54ee67dd87b10f663b1c8658ac123b23bec77a9227146e4acc49b95ed21a24f0424e89bd138a4d54abd95e522964d6c8ab94cd270a2b54948941b23062e448548b4f17de)) (q (ReplayFast.packedGroup 6 0x3f447618b2d2a532c44996561b8f5e125c3d34d5fa7023b1c5a787b72206345c3d683271746083c6af961b164a54a458891aaa43f1ebc3d287ab1a2e1eb4881921f1d261eca90fc7af0f021eac3d283dd0f52487c3d380f51c1e360c6938d172a3e4bcc88193810f6e1eb419387a901c64ea478a87b305e606bc65b954718d256f46d5819129b2323c897812f02663274181829b060e0a0c90a93b29f7f4b549a68da523de4abc7f092a7165a3e847f58fbf1b3e385c5db94c3219d4ece3db87ad0f52038c19393b318c24242979d2f30f653c163a68f04a5e71ebc3c287b70f56345c3d687a5255243b465b87a927023b1c4908fc5227224dcb01957b229636744de960f2c863f4c5069593146e4344990920d25e62c443da940117462e4476c84a5135251a49ca936715823af4b13921b1ed237646d28fe713ea35b47fe8ad51f713a4e29d813f0282125c74993b30f4d43b63d784970f4d50063d587b30f4a500468b87ad22061ea487687b705e61e943bf83df2702099c3d792f3243e547c3d3820f01ea592c0239438a8034bcc3da4fb99f724b04a004ed9892e1eba63fcd4718fd564eb0195929d3b2edc74e4dd9964a4a9a7f6cfeb1fd9345e3d295e70f5546ae75e93e1215e47bc6a3932f265a2cb48eb93651fde3fcc8d58d9ea9ff4cb4a7f53bf9f4247bc9df5401a80231fa817c4a50946479a63fd3651fde3fcc70391aba4b646ac63f4d99a15e3fcc8f78d991c0d4efe95791991deb3f0c7f08ef49b334abc7f0925aa9ff2cb4a7f91ef255e36647f98d9f24b63f8463f93bf205e433a689cd131a2e376286ccfc521b23b6263fcbbd18fd3a765de8e9c9f872eec7e14fe1977631fa75ecacb1d79385e5e18e169fe72f0c7f94fbf97863efaa0dd41b1fc14a9e9538fe09fbb506c7ee4fdfa54e3f7a99bd3371d714b969728b1aa69b4d3458d5439a8721ea274bce970f6556f6ade87a8a5e74bcc3d75643ac06590a782c7771e0943a63b590e89cc30a149c94f058cc61c5c7824e8f8f6a1d4474752a98f564aa4af387a4a4432eec910557785223f92954c7af0f664aa43d387b70f5a55dc17980491cc155de95487a909221e9a954c7b70f5a1274a725103a2061eaa960cb25258137666ec86590ca9440e77d87ae9a3b0f743d25367835e4d9a9b6ca0d0f5a4db468e910325514d9e9b3957726d9580eb018ed89e234e043d2936726da4da40c4843d1e2154a63d283af08d654a497b9586a7034e043d94e939ac60f74749540d964a5032817d1cd23ad4ece3d487b71cca4eca9c0c7b1270215d43d587510f5e40bc3d2853b075e19b493c922f1ece337c6a691f4a7031ebc24e87af1be21ea493c87af270251c4a7287b727121ed4252820f028204fc3d287b10f5614ec93c922f07ba03d4a34937f09461074a2d5389a45e12949c454718f5243443d29279245e1ebc3d5853b28e2509c9c090f312423f144de90d92af6367455f8a371b2e1ec472584a516221ed449b960f22724e34a3496372c862d3c7b491571c4a436c7ad8e77060a43045d087ab0f5227d47d489a921a2393c56a8fac9eb71ea43db964b008e3bec876901ea183050409f90c10602083c3d482f32c96011c80f81931eb650dc83387190d1e32ba879c3dd20594e063d287ab2bce1eb2a38c7af093a1ebc6f8927928e24e043d287ab0f5e14ec91787b502821ec409f90c107ba4dfc8798ca1041e32b47138d27050a4a5c3d287ab0a7610746ef84a32a294e063d587a52bce1eb2879c7b124f21eac3da87a50f5e1ea4a3895e70f5a14ec91783dd26fe358c87987b719422c444908fc5137a4364abd8d9d157e28dc6cb89372272583cb2191571c4a4344b1b8f690aaa2b249c08ad515ba45ac3da87a50f621ebc72587ab0f5251c410792790f6e1a3c09f814121820f746568b4f17862e44a0a95ad0e9a1d2ca32516b8f021d1c251916aa1e704fc0a0820f0f520bccb2580472766407c773868f21e6064c8339437299e4a22a38c7af1df61eaa656c7a50f621ebc25294689c971ebc6f887a50f56392c93c8cad0f621ed43d7853b245e0f749bf8d630f5e070419f820f2bce154c3d687a928e23284ae080f328d235446874cad8f4a1eac3d7853b24f248bc3da8e4b0f620cfc1ee937f1ac61c240e0820f146e2c4455f89211f8a24dc89c95e7195a4e042a985550f5a28343d489bd1ad2200c0a0813f21a203ccb01960f1bb627d4b1b927d18d22e44afc8ca12c0a2b247b491572132382c71290db28d22d3c7d08e590f5203cc148942d01c6445489694cf21da31040c9924d021204148f54e5997423faca0a8747299e396402391970286288495493cf163236948f792af17763a3486f8b9523ae2c9459654158f561ec438c87b72b5e49e43d2853b245e50547c494ef1bd60e8c87886750cd24b646fb54698f5e4e143c291e69c971eac77d87aeab5b2c44ad652798f5649e477d87aeab831ea4024817505e2070479f87a729ca03ccae08e4b1a9251a47b74e7799424e22a91d0d10f4d530e8eb94c32a4543a6263851108e643a2a77ccad29dd49e693c883f0f5d4b6638c87b72b5e37c49ee8ca125b2446c2a58e151f4639dc2b6909ea5b305d496c808d2c22558aad6d0db2b5949e63d987a50f561ebc93c83dd2026330a980c5750ea21e9433683af0e321a3c98095af247e) (ReplayFast.packedGroup 6 0x480494a9423162246747888a371bb24cb49ca8da526c63f9c7fe940d233227d496055718f5e3bec3c291030d1e125c3d38e572702099c3d981af0f4a40bc33f8ef92bce1ea477983e70a7603d4ab390f32ae21e94ab391bcaae3128c9a09423094a360c741929b22c6349c2c086590d5e56f47ba93dd0eb255c2af3c49d0f5d395e3d78efb0f4a0f9c3da865d1cad3bee3d78efb0f4a579c9974de5884a10ac6f2532f8f5e1e941ee87af265e28dc4908fc50f5e127424b8d9b28924d6c6f894272bde3b8486889bd13523edcb1b920d0f5a3af43d994e5174205d495b8c69050a548c9c08049035e3b1c881916b1c9e2e4419d820f04ce2d3c56a94052836440c9c09301223248246f08e3ca8372b0486a8b2528354cbe24b87a69d7b4e043d98ec722061ebc3d28df1284e45ac7708a37169e24847e289372272588cb0189bd289257e4b07944b26b6483424b93951d7a2b549978b2522061ebc77c868f1c9e2e449c087a525ca506c38c91192a5e3e8c39485bb0b7a4654aba90fea2d712948b54df18f5e37c49c095230f6639845a78267041e3b840d792130f5e34748488ea305062c947838ad5146e24847e289370f4a44e4b01944926b6440c39689bd2c1e512ca0295f9260e1ebcaec868f1c9e4e04763853b1722125c41f84a50de64e54997941b25ca2e84a978e651f4654348164e658f5a39948d14f078f5e20fc78351a38f5a0c9c07182f32702468c88191af203e0a9477393e918c20c6418d926f02e244c48144f07946e24847e293812a461ecc73089370f4a44e4b01944926b657e45a78ee10f5e3474592930715aa57648818e4f1d8e588c24b89bd2c1e512c9ca9405265e44645c892e4a233440c34787a50f5e14ec9c091190b663c1cab4935ca5cb4b54560936325ca530aaecd1032bb245ae268916a9dc31ea424e87aeaa471e94af387af094a548a72bc7b51cae214c3da875122061a3c77c87a5075e14ec77092ed20da502c73a8e5b08824dac8188ce5280e452272bd1030d1e3be43d287b5075e14ec77092ed20da502c72b844126d618d48a45523aa461ebca1387b325d62d3c7f687a525ba2b0451b89211f8a26f486c95f928924d6c8ab87a90f6a440c7278b910f5a1ebc8c18ec3161e54248a289a929ca43447db8ba12c6e3da49328fa11fd63fcc703925b1fc24abc8f78b25215d3fb624e87aeaa471e9496e8ac1146e24847e29523137a4364afc944926b6455c3da92eb0f5a440c9c087b31d8e1ebc8c18ec3161e2d3c8a294e517422c947f6937927c1548e24e87aea72b28343d389a921a24e52a25d603141a1eb4a2595232c6d4bae3d287af0f6a4bac7214fed972249947f64e438f6a1d4488190131c861e941ee8ef9075e14ec6df8d1b21f63a3c2b7867123d23d7c72d8dd11b9e3afc6628cc722363de4a364e8f8f4a1ed41d78e8f2bc139d63da87511ce946668cc91d9277d44c68988d40a94f5864a534fed9f423fb26cccb911c9e466495793bf9fe63f8492d8d9f0f0e381aa0dd2d528364efc7d08b111fd63b0c6cc54c39b4a47bca0d8b2d1f42530c77a521bac4e486a7f6d0af23de3fb277ad19923b23bd27f6cb911c9e3fb2881d10325520cfc3d787b722064aa414893812ac21eca954d2a9093a1eba954d2a90f561ebc3d98d170f5a440c74987a4a553345c49087a5255244e449b96031f8a28dcafc957b22964d6c3d48a0d137a583cac9961b21a24c84906921f0f5e1eac9798b4f22062e8c9c087b315aa3b1ca028d470682125c4d49395265e4b549e593810f663b1c68b87ad12424aa449b87a522721ea450689bd2c1e564c51b961b21a24c847e296032af6452c9ad8ad5280a1ebc88193a925e6351c24b89a9272a4cbc96a87b7068232dc19b817702e257e4906921f169e0c9c5d18b911fbe099c8cf9359050207e411a8c711e953f7e9df8b111d863f7c7d08feb1fe6381c92d8fe1255e47bc59290aea7971ed458792dd1d864cb49b18fdf27963ff48f791d718fd4efe96a932d1bb236949df4d479a2e248495489370f4a44e43d48a0d137a583cac98a372c3643449908fc52c0655ec8a5935b15aa50149c087b31d8e4ea46b195f9241a487c3d787ab0a760f749798b4f17461edc6a38d170f5a248495489370f4a44e43d48a0d137a583cac98a372c3643449908fc52c0655ec8a5935b15aa50149c092f30f6606bc3db82f31d8e4ea40bb81711ac657e4906921f0f5e1eac29d83dd169e038c88183271746083c70f939327d23a8c5c889f5164a1a0c18d8319233e40a4914913105c63e6479582a305863584a269441008210f478d936d2a0e4da49978fdd1f7e357c4d48e969a8f1ed458792dd1d860ebc9f092651582435499693cb23de351c9d28fef1fe6367c92d8fe117662ed486991350dde3afc88d53a5969e4e949b25135a7021ecc0d787a5226a4b3ca4b8c48a7531edc8818d170f5a0c9c3d480e327523c5449087a5255244e449b96031f8a28dcafc957b22964d6c50689bd2c1e564cb0d90d12642483490f87af0f5614ec1ee92f3169e2e8c9c087b315aa3b1c179964b280a011c02093591d5e0a6c7738b9118c22c9424b89a9272a4cbc96a92a71f423fac7f98dd306823f426e9c7a90f6e1eb4b2580471ba606bc7638b4f17464ecc6b98dbd161e53fa7e8ce0724b63f8495791ef215e))) (q (q (ReplayFast.packedGroup 5 0x475c9578fc2a12f1b7484b94eea027125c3d34f3f8f4a3cfc3da84a3202632c279fd623299a579c19f95e71e7e1ea49c094cd28620a8414f95412bce53343d48f3f270250c4150829f20921e940d882df256a4f749c295e70e061bf438784a50f4a3c149c082df07ce3a74a6681b1220619fc77c8e8323ce083c13390650cb236b470a8fa31c26419c6a48f39005a407c68c8d231b06568c2c09619294e49dc74555418f5a4194aa04f3f9e7e1e9a968d3812bce06c4968948925023fd2b01d1031c9e24847e296032bf255ec8a5935b241a520c7d08feb1ed242bc8f792af24b6433c8eb8b2d265a2b5486a4e9d8e1a579a832c20f20c953363d787b909a253348814fc39f86433c74e525b9f863a7674e925aa7831ebc9e0849d0f51496e92d8d9f29ba381a967d2cf24413c162a28f049f933f2493dd0d924f536968578da51d8654a2af3c7ab0f66579c3d487af1df643b4aa080490f4a1e1426391030d1e46dc2519201092e1e9c07a90570ed614ec78283e7270206bc1429357296212946c18d630aa24a6c8d3858126824824a27900b1ee64aac36e8d12a683160434784970f4e1ea49a086af20163dd2aa0c7a5236e440c25192012a8243a46c18e5b0be2471a876d0ed1cae440c77d8ef3041e4e0413387b3035e1ebc9bf84cd099e480491787ad2bce1ea494881750d1e1e143d2902f252a129495b8d83253631a46939067262a36ac0348c6d1e3239bc06e93f8a6ff3bec3d792910f4a0f9c29d937f1df61ebc25184a5234e1e9429d8f0522060f9c33f95670a96511c9008d830cb2415c6888de4a5231ebc25287a50f5e3bec3c291030d1e40bc5608ad52bce1ea44de960f126e248489c96432522395c9c087b31d8e43647e294492af636747e98fd92376133c266929516224f8490084970f4e434450689a91b1243546ec8b91265a36947f395710e52099c0d78ef90a763c147278d7d07ce4a6c74190670cb24c5473881fd146e4e549b18ffd281a46644fa92c0a3771ebc25293850f4a1ebc77d878522061a3c8178ac115aa579c3d489bd2c1e24dc49091392c864a4472b93810f663b1c86c8fc5289255ec6ce8fd31fb219fc1f382671de655c438091bb16224f8424b87a721a21eb450689a91b1243546ec8b91265a36947f3920901ea526c29d90f318d242649b39567035e35f468d929b1a4e419c98a81f72b7a27d45d08fb127223662ab8ce5727021ecc0d78ec715aa2484af389bd21b23f14a24957b1b3a1ea4b0789370f4a44e4b218fd31fb21ebc77d8785220640bc5609291141a1eb45c88e4f1afa0f9c29d84970f4e26a48688d8921aa4b54ab884cd099e) (ReplayFast.packedGroup 3 0x1ea479f95e7299a571c5d08b91169e2c944908a370f4a459489c89bd2c1e3a749c689372896590caaa8ec72c4e4b546d291ef255e440c72790d91f8a57e49068dd91f423fac347921b165a12942518d690ebe57726b4d5e71d3a3cfc5a787a905e21e94a66833f07ba4e048b2938d0f5a35a4ae38ba117224f740798921146e44e44de960f126e512c5928ec7259e32a4655960322364734a4e4fe58f6a2c3c7619183092e3f94abb87a7053e0a845d092d1172224dc72792dd15822c94490927b13523edc86c87a721a24cdc7e48fd50f4a44e46d1964722ae520c7d08feb146e4e34b1b93951ed2486c8578b2d23de)) (q (ReplayFast.packedGroup 2 0x16f42b685bb2ad2360a727d5e7299a3cfc3d4901317224e04ae38ba105be440c7278921137a43647e28a3703621e9474e9165271a57e4b079139126e590ca25920d164a099c5a78ec71582458caaa8497272a589c96a8dd91b4a3e848f78feb255e486c5888ec32306496c86791d7165a4d8c9a6521ba702) (q (ReplayFast.packedGroup 1 0x26f47f29103299a4e04af38f3f22ca3be419f93930d061e941ee87a90a761a3c80995c727ba36b472787192b5e3e8c88187a50dc21b6c84b4fa39f46) (ReplayFast.packedGroup 0 0x3d593c10f661ebcb1195e7299a3cfc19f8b4f1d3a4e0488187a50f52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x82000804000000008008000000000000010084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x82000804000000008008000000000000010084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x82000804000000008008000000000000010084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 100, 159, 171, 206, 215, 229, 235] 0x82000804000000008008000000000000010084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
