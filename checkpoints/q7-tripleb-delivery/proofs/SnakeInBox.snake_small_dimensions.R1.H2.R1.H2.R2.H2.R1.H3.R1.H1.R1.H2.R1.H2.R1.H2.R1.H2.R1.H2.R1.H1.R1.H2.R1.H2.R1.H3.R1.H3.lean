import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xc7d8830e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe619431843) (leaf 0x130e5a27a)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12f82e)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x165ec4586)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x147e88288)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x113e2026a)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x124818)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13be704de)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10960b414)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1538f6)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xee5d53a8)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x156ea6290)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1762b45588b) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x122814)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13766727e)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1035ff260)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x150870)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe75c738c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14d693524)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13783e)) (leaf 0x1b235c64859)) (.fork (leaf 0x16e2bc53827) (leaf 0x1ea3cc728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xdd5b324a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14267d284)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10e615266)) (leaf 0x1e636c698c3)) (.fork (.fork (leaf 0x1c22844f899) (leaf 0x15787e)) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12d82a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x15eeb656a)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128e4a276)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1622bc4782f) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xcbd9031e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1005f93f0)) (leaf 0x19a32c4684d)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x16bed029c)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x128820)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x149e8c516)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13683c)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12589a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13f677282)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1338b6)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x3785009f1342584701e) (leaf 0x1558fa)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf25dd256)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14a864)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x125643274)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x123816)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x105e04406)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x176ee65ca)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xeadce252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x1478de)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x1388c0)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1d22c454889) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x145683286)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa34862094)) (.fork (.fork (leaf 0x1822844e891) (leaf 0x2b9)) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xfadee25c)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd578)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12ce52278)) (leaf 0x2023846c8a1)) (.fork (leaf 0x1de2fc5782f) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨⟨(up h 80 [78, 72, 96] (by decide)),(start h 4 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 35 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xc9d8c240)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xff5f725e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x1696cb29a)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xe3dc024e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x114e2226a)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1ee3cc5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd8daa248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13de74282)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10a60d418)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1548f8)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf05d9256)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x159eac292)) (leaf 0x1fa3ec798db))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12363f272)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd1d9c244)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13866927e)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x131832)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x173ee02a0)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1298a2)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14fe9828c)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11b62f26e)) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1d22a453889) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x143856)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x10fe18268)) (leaf 0x3d06c0d51a43104a054)) (.fork (.fork (leaf 0x14227c48821) (leaf 0x18ff1862e)) (leaf 0x1ba36c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xf85e925a)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13c848)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x17e2bc5382f) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 80 [79, 72, 16] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xcdd94242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13f8ce)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1025fd260)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x14f8ee)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x14c691520)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11762744c)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1be36c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xdc5b124a)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14167b284)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10d613266)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x1822844f89d) (leaf 0x15687c)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xf45e1258)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x15deb4566)) (leaf 0x2023fc7b8bf))) (.fork (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x126e46274)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1622bc5388f) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 5 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd55a3246)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13ae6e4da)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x132834)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xecdd2254)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1546a128e)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f637270)) (leaf 0x1f636c6585b)) (.fork (leaf 0x1762bc568ab) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xe0dba372)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x146685286)) (leaf 0x1f63dc798e3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x111e1c436)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1c22844e821) (leaf 0x63e)) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xfbdf03de)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2582)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13d8ca)) (leaf 0x1ce394718c3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 80 [78, 112, 16] (by decide)),(finish h)⟩,(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x120810)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e84c)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xe35bf24e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x13224444809) (leaf 0x148689510)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x11462126a)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1ea3cc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xd7da8248)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1418d2)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x109e0c416)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x17e27c4b88f) (leaf 0x17e6f52a6)) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12b826)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x157ea8290)) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x12263d272)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1762bc5588b) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 79 [75, 71, 95] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xd0d9a244)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x137e6827e)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x103e00260)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x172ede2a0)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe7dc838e)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1468dc)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x11a62d26e)) (leaf 0x1f23646b859)) (.fork (leaf 0x1622a453889) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12681c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x1822844f891) (leaf 0x18bf102ae)) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xf75e725a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x14b8e6)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x129e4c276)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 80 [79, 72, 96] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x121892)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1308b0)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x16ced229c)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe5dc4250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14be9051e)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x116e2626c)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1ba36c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xdbdb024a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1428d4)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10ce12266)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x14227c4e899) (leaf 0x1857032aa)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12c8a8)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x15d6b3294)) (leaf 0x1f636c5d87b))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x125e44274)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1de2c4578ab) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 44 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(up h 80 [79, 78, 76] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xd45a1246)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13a66d4d8)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x106e06262)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12a824)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x15369f28e)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x11e635270)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xe05b9370)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84286)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x11161b434)) (leaf 0x1ee3646b897)) (.fork (.fork (leaf 0x14227448821) (leaf 0x2bd)) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfb5ef3dc)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c8e8)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xe619c32863) (leaf 0x12de54278)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨⟨(up h 80 [78, 72, 16] (by decide)),(start h 6 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 35 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xcad8e240)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x133e6027c)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xffdf825e)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x14e86c)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe45c124e)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14968b514)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x11562326a)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1ba354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13e675282)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10ae0e41a)) (leaf 0x1e636c6a8d3)) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x181efc2a8)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf15db256)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15aeae292)) (leaf 0x1fe3ec798db))) (.fork (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13a8c4)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd259d338)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x140850)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x105603262)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x1518f2)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe9dcc252)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x150e9a28c)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x11c63126e)) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1d22a452889) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xdf5b736c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x144e82286)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x110619430)) (leaf 0x3706c0d51a43104a054)) (.fork (.fork (leaf 0x1c22844e899) (leaf 0x2b5)) (leaf 0x1be36c4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xf95eb25a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc576)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12be50278)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de2fc5788f) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 42 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨⟨(up h 80 [78, 76, 112] (by decide)),(start h 2 (by decide))⟩,(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xced96242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x136e6627e)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x102dfe260)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x16fed829e)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe6dc638a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14ce92522)) (leaf 0x1ea3cc5a875))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x11862926c)) (leaf 0x1c23646b859)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1f63cc6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xdcdb224a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x141e7c284)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x10de14266)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x14227c4e821) (leaf 0x1887092ac)) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf55e3258)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x15e6b5568)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13b8c6)) (leaf 0x1ba3546689d)) (.fork (leaf 0x17e2c45782f) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 80 [79, 78, 16] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd5da4346)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f4dc)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x108e0a264)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xeddd4254)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1488e0)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x139842)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e2b45582b) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x12789e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x144858)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1358ba)) (leaf 0x1be35c63897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xfcdf225c)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x1656c3584)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xd619431823) (leaf 0x12fe5827a)) (leaf 0x1ce39471863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc8589310)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13165b27a)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xfe5f525e)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14d8ea)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x148689288)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a2ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x124898)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x141852)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x109e0c264)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x17def42a6)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1576a7290)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1762bc558a3) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x122894)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1376674cc)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1035ff3fc)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x1508f0)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14685c)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1378be)) (leaf 0x1f23646b899)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1ee3cc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14267d4f8)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x10e615428)) (leaf 0x1e636c69893)) (.fork (.fork (leaf 0x14227c4c821) (leaf 0x1578fe)) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x12d8aa)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x14b866)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12964b276)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e2ac5388f) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x121812)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x130830)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x16c6d129c)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1288a0)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14585a)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1368bc)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x142854)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10c611266)) (leaf 0x1e635469893)) (.fork (.fork (leaf 0x2f85009f1342584701e) (leaf 0x184f022aa)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12c828)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14a8e4)) (leaf 0x1f63cc6d87b))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x125643484)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x123896)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d280)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x1776e72a2)) (leaf 0xf61ac1d82b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xeb5cf252)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x11de34270)) (leaf 0x1f636c698cb)) (.fork (leaf 0x1d22e454889) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xe05b924c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x145683504)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11161b268)) (leaf 0x1b235c63897)) (.fork (.fork (leaf 0x1c22844e891) (leaf 0x2bb)) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xfb5ef25c)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c868)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xd619c32863) (leaf 0x12d653278)) (leaf 0x202384688a1)) (.fork (leaf 0x1de2bc4782f) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 42 5 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨⟨(up h 80 [78, 72, 112] (by decide)),(start h 5 (by decide))⟩,(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xca58d240)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13365f4bc)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xff5f73ec)) (leaf 0x1a23346584d)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x1696cb594)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xe3dc037e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14968b288)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x114e22442)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1f63cc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xd95ab248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13de744e6)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ae0e264)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1816fb2a8)) (leaf 0xf61cc35863)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf0dda256)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15a6ad292)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xf21642a819) (leaf 0x13a844)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd1d9c336)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x151872)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe95cb252)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x15069928c)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x11be3026e)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1722a452889) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xdf5b724c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x144681286)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x110619268)) (leaf 0x3d06e0d81aa3484a054)) (.fork (.fork (leaf 0x1822844e899) (leaf 0x2b3)) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0xf8dea25a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc296)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13c8c8)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e29c4782f) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨⟨(up h 80 [78, 76, 96] (by decide)),(start h 1 (by decide))⟩,(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xce595242)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13666527e)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1025fd3f8)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x16f6d729e)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x117e2826c)) (leaf 0x1c23646b899)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1ee3cc6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xdc5b1360)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14167b4f4)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10d613424)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1c22844f89d) (leaf 0x1568fc)) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf4de2258)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5294)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13b846)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1de2fc588af) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd5da4246)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13b66f280)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1328b4)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x148860)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11fe38270)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15e2b45588b) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12781e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x146685508)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x13583a)) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1c62ac51883) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfc5f13e0)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x1656c3298)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xd619431843) (leaf 0x12f65727a)) (leaf 0x1ce394718a3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x120890)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x132e5e27c)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfedf63ea)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x168eca29a)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xe35bf37c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x148e8a288)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x114621440)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d673282)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x10a60d264)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x17e27c4b81f) (leaf 0x154878)) (leaf 0xde1ac33863)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12b8a6)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1498e2)) (leaf 0x2023e47b8b9))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x122e3e272)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xd159b244)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x1736df2a0)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x129822)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14f69728c)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11ae2e26e)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1722a453889) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x12689c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e4fa)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1348b8)) (leaf 0x3d06e0d51a43104a054)) (.fork (.fork (leaf 0x1c22844f891) (leaf 0x18c7112ae)) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xf7de825a)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x160eba296)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12a64d276)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 80 [79, 72, 112] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xcd593242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x134e624c2)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x101dfc260)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x14f86e)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c69128a)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11762726c)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1b235c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x140e7a284)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10ce12422)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x14227c4e891) (leaf 0x185703604)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf3de0258)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4294)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xfa1742d855) (leaf 0x126645274)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x17e2c4578a7) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 80 [79, 78, 72] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xd4da2246)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13ae6e280)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x107607262)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12a8a4)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x14224447889) (leaf 0x153ea028e)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x11ee36270)) (leaf 0x1f636c6589b)) (.fork (leaf 0x15e2b4558a3) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xe0dba24c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145e84506)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x111e1c268)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x1822844e821) (leaf 0x2bf)) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xfbdf025c)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x164ec2298)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0xce19431843) (leaf 0x13d84a)) (leaf 0x1e639c728e3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(up h 80 [78, 96, 16] (by decide)),(start h 7 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xcb58f240)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x133e604be)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xffdf83ee)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x14e8ec)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe45c1380)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x149e8c288)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x115623444)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2b452825) (leaf 0x1da394668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x133836)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15587a)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf1ddc256)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15b6af292)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x124e42274)) (leaf 0x1c23746d89d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xd2d9e33a)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1408d0)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x105e04262)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee62a2)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xea5cd252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14785e)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x138840)) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1722c454889) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xdfdb824c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x144e82502)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862054)) (.fork (.fork (leaf 0x1422744c821) (leaf 0x2b7)) (leaf 0x1f636c5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x12e82c)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd296)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12c651278)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17e2bc4782f) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨⟨(up h 80 [78, 76, 16] (by decide)),(start h 3 (by decide))⟩,(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xcf597242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x136e664ca)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x102dfe3fa)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1b62744d81b) (leaf 0x1706d929e)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14d69328a)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x118e2a26c)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x141e7c4f6)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x10de14426)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x1822844f899) (leaf 0x188f0a2ac)) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf5de4258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb6294)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x128649276)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de2c45788f) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 77 [78, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 80 [79, 76, 96] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xd65a5348)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13be70280)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10960b264)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1566a5290)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1398c2)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1762b4558a3) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xe25bd24e)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1448d8)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11361f26a)) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xfcdf23e2)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13065927a)) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15846144d0f8cde1c12686c05705f21baa685c1390dd9342662281cd04c1341e37285d906360cda682c17302da309a681c05105c61bc2668c17719a13406153840507a133fe2c08c0d0b0d33f637586bb08b933ee619842507020df267cc6f9084a33de34c868499eb13bc2c04cf382721cec0994cf18b121e4c2c34cef8d921a4c33586d699db1be434886ab19cd33ae25484af0e0933a634c869d0379339e37c868b0f3a1a1a672c6050c0e30a2671c6ed04d20434072812e99c30cec3724cdf8bc617943824cd58b22335266ec5d30b961c1266dc1b70372309a66cc6f50d5e13b4320862699af331c2b58cd58b2a30b2669c33f0dc933460ba8c26999f015408d4ccd87fe1de41fc4ccb815202ac6154cc983fe180c3794cc78de2159c608856a998b06c40d68c2699871b940ef804d011933060da81b3184d32fe0cd81a1185532f65b48b7898f731ec4e44cbb98f6271a65ccc7b138932de63d89c2996b31ec4e04c4f989e237a659cc4f11b932c662788da995f313c46c4cad989e235a626cc4d11a132ae62688ce995331344664ca7989a232a652cc4d1191312e62588b29947312c4584ca1989622ba64fcc4b1159327662588aa993731c44514c9998b2212a64bcc591091325662c8846992731644224c9198ca20a262fcc5f1031323e62f881698c331844054c5598c22022635c7fb18d631543f64c8d98d61fa2645c39507f932262008387079d321e1b283670e09321637984e10c6e183a641c4e10c6e1412640cc3105ae153c1664c7f81421b9a63ec9db09e2277263dc9bd186a26fa63cc8b5071e22da63bc46b08da11bc2388c2d0a7614fc3824b978dce1bbc01a8197172e028263ac04d009531ce410882318a30b843744c4b914e30cc4544c4d918a231c62dc3a107461bac06286f498af22d439788b698a723841de88e2989f234c61d88d498bb0c7403d86ec98df224c44888650e56219a634c87b013221f2638cc71111a21ec43e8c6318e2319c62c888d18d220ec425885d18e23164632888d18d2223c439887510ca219c42c884918de20e2631c84f0e522142634c87d10f620c438f883298e331c46348c59109a319c41f8c63105e317c40f8c5d189e314c62b8c5b189a312c5bb8b750f5d312e62587bc989b31343e54c5b98b61f5262bcc570fc5314e62987f2989f313c4014c5d98ba2042634cc5918ce319462f8c6110c2218c4278851109620ec41e8831106620ac40c880b18d2315462887eb0fda1f9c3ed8bc90fb131a63fd87f50fee026c6344c7198b2319c632887710f221944338c6d10ba212c41e8c6f9052208438d882298db219c432884f0e4a2142635cc6b0fae30bc3ec4c6b98a21f6a634c3430dcd31664208c391085319e6328c63105931966328c6718b2315462887fd0ffe1fdc3f587ed0fce1f6c5e387d898cf31844064c6598be206a631cc6318c231744074c6398be2072630c805186e201a62fc8131862205262ecc4f18b22002627cc53189e1fc2629cc5718a61f8262bcc5b18ae1f4a62dcc5b18ba2dd45b987ac98bb312c3dd4c5b989a1f2262ccc4f18aa1fba627cc53189e1f7a629cc5718a61f4262bcc5718b22dcc5b887aa98b3312c3dc4c57989a1f1a62acc4f18a21f72627cc53189e1f3a629cc5318aa2dc45b787a898ab312c3db4c53989a1f12628cc4f0f9a31446298b6d16d61e92629cc4b0f65314662687c0989f313c6288b6f16da1e9a628cc4b0f69313e3e18c4d8dc21efa625c6dd0f61312600487530015311e004875100153116004874f0015310e004874d001531060048743001530fe004873f001530f60028715000d30ee0028713000d30e60028711000d30de002870f000d30d6000870d000530ce000870b000530c60008709000530be0008707000530b637186df0e0130ae37086dd0dfd30a636f86e30df9309e36e86e10df5309636c800a98471b1c0054c218d8a002a60fc673001530762f9800a983717c40054c198a06001a60bc501000d305627f8006982713f40034c1189f6001a607c4f9000d303627b8006981713d40034c0989e6001a603c4d100053016266800a98070ecc0034c018762001a5ffc3af000d2ff61d6800697f70eac0034bf98752001a5fbc3a7000d2fd61d2800697e70dec0014bf18612001a5f7c307000d2fb6182800697d70c0c0034be98602001a5f3c2ff000d2f9617e800697c70bec0034be18596000a5efc2c7000d2f76162800697b70b0c0034bd98582001a5ebc2bf000d2f5615e800697a70aec0034bd18572001a5e7c2b7000d2f3615a800697970a540014bc98526000a5e3c29100052f16003828f00092f0e003828d00092f06003828b00092efe003828900092ef6003828700092eee003828500092ee6001828300012ede001828100012ed6001827f00012ece001827d00012ec6001827b00012ebe001827900012eb612f8008975705ac0024ba982ba00025d3c0cb00092e9606480049747031c0024ba180b200125cfc04900012e760238000973701140004b99808600025cbc04100092e560138000972700940004b91804600025c7c02100012e36002801f000d2e2e002801d000d2e26002801b000d2e1e0028019000d2e160028017000d2e0e000801500052e06000801300052dfe000801100052df6000800f00052dee000800d0005) (q (ReplayFast.packedGroup 6 0xd243734e4d86a21b9a725c34b0dcd391e24e86ec9c930d343734e11892e1bb2631c7950a5938be37986651ba636ea650cca11c5e226c44e8893112231bc6318e2f113631bc4488893113a0d74373887d110221ac708884f18ba2142631c6e5015a1b9c43d888110d6384462fc84f065a2142717ce2f18be21f443d8c6318be21ec7248e2f1c8e38444368853192637ec6398c8f18aa383464687e50e2e1f9a724cc5f10f638bc372886710d6391c7084c6390ca21ac6318e109c8f213c03188509c8b053c09d4e4394fa368c53f4e418dda12543bf84989c7f05ec0c08c269c7b01dc0398c269c7716f43ca85c29c73244c20489149a3334643794e3783fa309a71acc4904ca09da719c0a30dcd322e2008c8a97eb33345fa84051859383670687f898bf317c4424d3f9a7e2cf2718cd3f167538be62f888698e731cc4124dfb9bf620d2716c6e908de1132715ca2d034628ba714c96508e6259a713ca7d0b2e29fa712c5d91b4e16fc2848c289c4730f46154e219346326c4d04e1f92e625d44b2896712b21cf44a84e1d88ba1baa70dc4bd0925386612186ee9c2f1a4c34887049c2b164c2c787049c271bac17a8cfc98d70a842944c9b89821bb40a981590dd613243734c698dda05046c64c6d8dda05040988c59821e04346134c6785ea0d22632c39f07e931c60e485970de1325e0ca86ee993307e43794c4b985e0a5a626c6e908a21dd42264c4f8dd60e5c236846098af28b40d58a2e9c1f383c62b8c4f189a328c4618c4b1932325c6388c6518ce31644518891114a213c6368c6910a2213c44988911042208c04083330dc931a6414883d18d221444278893112220c4419809706821b9a634c84b1072212442f887318d2222264bcc9710b2326c637886e9933326c6378c9910e6222c63888a498af314c4764e0f91fe23f47078c5711dd383e65188bf195632cc630cc5311d5328e6518c6118be222c7078c9910e931864508c5f110a21ec43e889f11261cb44484c5f9c1e21c44378c6d1c23325442a4e0f992a325c42d4c95992a383c7088c5f18c238346354e1198e6209a707cdfb106d383670686e70fee0acc3fa4e0d8fea36b43fb4e0b935e30fc4d84e0993d230f44f54e0793ee36fc4fc4e05956217a45574ddb9bb61bcc5868669161d376e5868db1161d34fe69f8b391ba62cda69fc6f31a7e2ce46ed8b369a7f34fc37c4c9196b2311c5ad4e0396c231245b14c99992e217c64c8dfb18ce20ea64bcc971c0631cc6484e039bf620e2639c8210dd2208c6398d030dc931f637789dd13b631f40b486f49c03046c3754dff871a11226fec6eb073e12e42324dfb906234344194df99122224c1ba8df786de30b26fac5090bb20a7c2944df3987230aa6f8c2a307a137be1ca83fa9bdb1bcc6078c090c1137ae374838d0dd21a5c258844e9bd30b642294de7889e1ba26f2caf304362bd26f1cc5b1a1a116c08d4de18de6183c3c886109bbf15943784ddd888e1ba25fac3f517ea0fe26edc24f1ba61bca6ecc2470df1375e37383291bab12f41a44dd38d4e1ba26e8c6e7069a2f8c6e7c3571859373634a85f70d19372e19e86e49b931bb408080e504de053c0974dc780ca01a46134dc5841e08346134dc3845208c43814dc18a72150c6164dbf8dee060c3774be38dce0d345f183489b7b159c3784dbb8c161bca68dc58b1a3616026dcc37106e61c126dbc6390c6a18cc31b8c2d06d60db43824db595e618ec57a4db38b8a1dbc2e34db1845e1bda6d7c6ed02aa03346794dad807e1bba6d5c37706f21c12688c5631a2136a62838c289b4f158428385be9a7f2cdc59c8d3f0d361bc26d2c3fd0eb60fea6d1c5a70b4230b26b0c5d91ac136860c986ee9ab317ac6ac4d9f923224ba6cec58b0ec616126cdc0a50dcd366637683b90939365e10286f69b2b15bc3784d938ce2361a6c8c2050ded363e2c587650b11363609886ec9b1708743814d89877e0e0c1be4d59899635626c3c6f70e8a08926c2c1f30ded360e5908c431645360639c81309aff1b9c0a780a69a372f9c68d4d7d95e62bd43238649185935ee05386e69af330b426f856e9aef179c6784d75898a131c63f4d738dce1c740504d718d0e1e2c3464d0d9a1a0bdc3734d6f94a229926b6cabb18822af26b1cb431ac535ae3738155014135a623386ea9acf1bb418d86d1093135963778241032531166228b4c9ac731145a54d6184de09cc18785570b85357e31a86330e09357618783389ab70edc1cd8cfa9ab31b3436d4d578c561bd26a8cd51069d35566098c170a4d354e1ec83e3079535463ad83509a9f059427486f29a6f34dc3754d4d86160b326a5cc0117fa0f1a6a4c41d06f934d635f8d349a8f1adc6788cff17da30b26a2c31b0da2170a6a1c403080e1c126a0caf3042a2bd269fcb3704aa2ce2622cb47188a2d2269ec5070ac213542694d3b873e1892698cd310dcd34e667286829a6f1ae469ac39f08b934ae2af8d2a9a67101c2008d1d19fe30b2698c3490ece0d2a692cd250dc934be18a83369a5b1bb40828d149a5715746144d2997de2fec6164d2787ea1df41fb4d25866e1d9c19a4d2389e21bd2690cbf11859347e1e4877d078d347635686b50e09346e60c8c2c9a0f1b942538d069a33139434a860a9a2f04cc3764cd799ae1bc268ac12f0dd9344e25e84969a23) (ReplayFast.packedGroup 6 0x3caa7abc6f31cf239ec2708f55871630b27a9ce7b182636ea7a8c38b1d913d3e2fc85fb18513d3626d8ec09e97037c25083bd1c8d3d260368f389e8f18dc31c8c2c9e8b3b6c0f982050de63d0e34b8e5e98a331443724e3783f638da7a0c02b00d6033c7444f3f821604246134f3d81ea03dc6154f3b8a3614846dd4f39829a0504066813a9ba7374c12a86f29e6f00b40708e889e6b0c847294f3383c6177c3784f31830a061c6134f2f8bfe18046144f2d88321ba2795c6f10ba236f2794c6ed077212847344cef83e61bda623c5d7188e12bc6774f2795aa2b9a639cac9154e31ca792ca5914e534fe52c8a6c992328cc5244ddb9c0e287276fca09143938265048a229c17382c7044ee792d6260265bc96b130d32d676e8954996324fc4aa4ee5927e256a64ecc9d125d314e629890a9c4323cc4854eeb98a62412776c8f312093bc67778ef115293bbe7748eef15093ba67748eed14dd3ba67748eeb14b53ba663e8ee9149531f663e8e21146931f67038c7d143d381e7038ee5196232d44e94e079c0e282a772cee5196e3b9c4cc4ee59dc63b944c14ee39dc23b8c4b64ee19dba3b844ab4edd9dba3b7c4a04d33880610146994edd993a3b744984c9d994a327448d4ca598a632944834c7598622e046608c7498a732b462988f49a0b2df45bd8c2f007234140144c95986201940268103009535261e185fb18660e6c1c28d489a9b157c1698c31084e0bc46a64d89986618042188d889947328c64a4dfb994622046fd8ddb113132b66518cad1922220a6c1cd831a7d38167028d3e9deb360c77a4f239c0a3bd2790caef16013c7e5788afe9e3b2bbc57f4f1b959e2b8278ccacf15bd3c5e54f8c549e2b29ec5484f1394f22a42788ca7b151d3c3e53c8a8e9e1b29445334f0b945228fa784ca2b14813c1e64f8a1498f7263463d4f05931e31ea781c96312ed3c064b089769dff258c4bc4efd926e252a707ce0f124d3bee7078924992b22046564ca39946325442b4ca390a621b265ecb51197932865a78cbc99572d445aa4cb3969e2d5277ccef9121d318677c890c9c1f3be47078910995f32bc47b4ef99df231846598cab1942328c4604ef9995e23ea77bccaf11f132f65a98cbc988b2d146224d3f966a34fa77acb331a7d38c65988e309de72cbc7184d839616360a702cb091b0538365838e0c991b2c146464c55955a3152647caab191d35b65548d6d1c0a2ad26b6cd6d15813bc65408eef94d63bb652b8eeb948e3ba65188e21943631f67038a06993f276464f4ca793ae329a654c9d5195138264e88cb09c0f32d47038e09139e31f44ef4e099c1227b2703ce0713f531ee4cf8c7a9977267465d4cb9933632e2705c997196d32d67738cb51c16265471089a49c17382c4d94ee792fe3b964b48ee392a63b8649e8edf925a3b7648b8c9d9206329662988f0995b225c6fd4c539bb6314c6568ca51172225464e4c5398a623926edc87f1923214c4344c938fce324a701c7e5192532f665e8e0319222d7a701ce0316cd32f665e8ddb19222d726edce0316c9360e6c18b1f1bb62c526c1cd83165138367068b1d1bb62c4a706cd83164d32366468b1b1bb62c42646cd831649315662a8e05157131566b68ac4991f323c7028ab6991f35b45614c7398e638145594c739ada2afa64fcc9f18e631f44f34c739c1227d264fce071405329e6538c9f18fa279264fce0913e5329e7038a00995332a46538c7d13c5329e70489f09953381c4ff4cb1996232a463e89e0995338244f74cb19c0e27f263dcc7b196238844d64cb19c1626ea65dccbb196238844d54cb19c1626e265cccb9196238844d44cb19c1626da65bccb7196238844d34cb19c1626d2657ccaf1962328445e8ca8995f314c4744dfb9bf632bc6538c9f117537ee62988e69927324c6fd8c73191e31546468e0c9db7082c37a81ff0bfa1bca76ccb171c322c6276bc5ef0dce07c43774d598dda03546344def880237ba6f8c4051be136de618805b00aa012a6e6cdcd0df136e631986351b7236da624cc491ab134f661a8d3c990730f46414ed58df21a5c2ff86849aab081437c4c639826305c6318d549da71b9419c875f19a53b462df876d0b8d366e37484510ec2113a6b9cd731b35356e3038d5a9d9f11943754ecd88c21baa765c44d0dd13b2622586e89d8f118c3754ec588be1baa61fcc3f099d3b0e0de86f09d8330d42694c43988619d275fc60d0de53af631386f49d7718bc37a4eb98c521bd275bcc3d0a093ad631286f49d6718b437a4eb1988e09d2757c0910dc93ab619b86e49d570cd43724ea986721b92753c4990dd93a9624a86ec9d4715b43784ea18ad21bc274fc56b0de13a7661b82c8988331042fa4e9b83761bc274cc1bf0de13a5e0e086f09d2b070c3784e9398760ed2748cc3100953a3e04686e49d1b023c3724e8b81261b92744cc2f00513a1e10986f29d0b089437b4e8398660df2740c11d0dd539fe08f86ea9cfb183c3794e7b8c221bca73cc6130de539de62386d69ceb06643774e7383221bba738c6870df139be34586f89cdb312436d4e6b8d061be2734c49b0dd9399e22486e89ccb18243794e638d1a1be2730c6890df1397e34286f89cbb027c3734e5b813a1b9a72cc1350dd9395e09b86ec99e733cc3764e55869e1b9a729cc31059939461a986e69c9f))) (q (ReplayFast.packedGroup 6 0x3fe283ec913122a03f407f8c2a9b9f0d546e74ce98d2e33a40b186f2a0f708b4379838d0cd20f2283cc4bd1ed141de0fc86f8a0eb09cc1348e5e9a731be435c8d38a0e705a43774c73994632b4814887a9a270ca46894f518de23d447504f178dda0c6c3688e409f630c347234ed99db23ec2702ced91c093cce7998f169c07380c7998c72991b3b646464d6d9e6635b277bcc791ded382e7ec8e0a9c0f31e47ec8c931c0e288a654cfd919513b8e63c8c931dc6261a653cfd9194d3c1e7ec8f0698c331e46304caf98f232ba629cc9318f2314a77ccc791df1376e6498c791fb2376a65acc79192632d2770cc7919263b82774cc931fb231e47744c7d992631e47ec8c7d14913bae6498c791dd541c66498c791dc6260264ecc7919263272652cc7919263292656cc79192632b2651cc791926328a76ecc7919263b744ad4efd9df63bf2791ced91e45360e76c8d829deb3b6477a4e0d9db2383278dce031e353c667018f18991f3ccc6474c559e662a8462a506f9c062b2a836ce031599353e2738d4f0de136f606c80dd184d386e70d86ec9cff1bd40618e7ea0c31bc4614906109b236f2835c0e501ce309a834ce1f1272250a833c6e7177e0abc6e8506588fa11ec6164c4d8dd2104c2378c4ca0c73a843c68e9ea0c315442a98c28a00b1a54802505f87a21dcc1e54d039a061ba282ec6f908561aec735505b8dd61ae41cf8ecea0b3224c1ae8890a0af17dc7a38e7aa0ab09bc13985c29fbb3cbc7ee8c28a0a71bb406f814d1cad414625683c8a09f2bcc8158af4a09b1bb40a7805f1cb1412e6498c79194a38e46cf504984660354823c7471d094116376814101aa342a821c19d033e1c0a820c5090ba216fa81fc41908421bac083814d1a1540f67158a21140a283281dca37147238ac5028edea06f31147798d63206d40e676287811c39383e20d86e8a06b18ec10c86f49fbb1bcc34a84dd1b753bee63c8efb1fba24047f890351c1d3f766308e0e9fe33fc44774e038dee3b6c5634c7998f21ba276cced90ded324e64982ab1c053f667ec8fdd0de13cce5528aa31e661784372503796ae32f281accaf1df140ce19182ef1ca53f86376805f02aa3f82818c05f01a64072817c32705623d6a816c1471fee399a815c6590cae30b26d7c6ed00be36ba814c893015a2242607cc0f1d65409e37984e10a62305c732502583b20742811c6f307162f2626d8dba97c32f845e48c28a04301bc03685bea03f0c8c1938c289f473e8c375501d80724072608cc111812162a80ec02b1d112f465e88bdb1c95406e5e48bc71c9d406672a8bcf1c9d3e3e3728357054a3e3c80bc75d1d5140561ac835b0e093e3e7c786e49ea31d7c6ca500fa01e1d747a850138dce0d541748e54a0231bcc3748bbd17820e2c7ab8c031bcd3d46374846d1ea1403e374846d0716379a806c6671b612f66332838d1a3d36c66d886f297f7399c5fd8eca97bb2f745ec8eaa981f303c75a500b86c20d7c38250098dda050406a8d16a00f055437350058bee39c2801c2f508d140060d28c2a9fff015464a4ffd88020e1c644875907a13ef6376814d1f793fee2008c2c9ff3100c1fc4dfb95f62bf46a08ae315d131be1298eb09947328c6378dfa9fef0e343744ff5941a28827f9caf30cb22bd27f8c91301f224527f7ccd51b3a33c427682eb18593f3e56b8ae898cb31941cf8fce9fdb244c20889149fd724ec4a14fe982aa345a5fbcec717ee38725f6cd9517da36f27f3c17f02f2309a7f2c1010206309a7f1c14b1a2d3f863768141019a345a7e5c6e908da3f2a7efca5514b93f764e58d4f13993f6e35b825d0de93cce5518f3315493f664e584e713992f9e2c58be70b013f5e27286149fab259423d89669fa7051409f87029fa30dfc7414e138d760bd47098bf71d8d3f3e5e883fc9f8711ac7e14fcd871618e47324f6b8dd611b47b54fcb8dd2051c1c38de69f93224c44880bb017a30aa7e3ce8318512ff65fe8de69f8b1b9c0aa8e5a9f8711c43824fc194ea2a2a7dfc6ed02aa3ef606f8d149e8300ec7a04fbb97aa2f347254fb9829e34b25ebc3c917ae0f3a7dbc77107953ed65758afa9f6731c46154fb19e4638346228ef31966358c6504daf8dda05046d74faf88de30b27d6c14f0dcd3eae1db83bb18513ea64a189589f4f1b9c17a858719fe348472a4fa585ba15c27d1c46f05da3b1a7d0cc3518b13e7e37282a50a563dec5ee875d1b953e761698e529f371bb468a87311cb13e6614d8c4a9f2f1bac1c9846d1d9d2fe66018bf91d9d3e5672887631c913e4e2728f918a522f642984d798de2335c66a82dd1af13e3e15283571b953e36373835505d639527c5c6f109ca1a946de4f89855219942944f8785e2394a7c2c6e50bba0aa47c1c6e505be12b47564f818dda04fc0a48e589eff1bac1cf82f50d7e38727bec4a71ecd374e3548dd30de13cae37882dd1e553dee5ee8bd91d512fae7338beb1bcd3de6372835505b233827bbc6f31e8e3d5a7bac6f3071a19a473d4f73894236627b8c06700d6309a7b7c4a11eba127a7b6c5cf0bb6357a7b5c3971d9d3d260828f489ed312847b3c3b9093d3d9670c8e849ec70a7c6254f61878a0f0c6144ed38dca36e47a382a31da53d7e37987051abe197473e4f5d87820efc6144f5b8542312a7acc6f105ae1a94795c6f109ca) (q (ReplayFast.packedGroup 6 0x1bd475a879f1d793dce20986ed09723ca43b78f72a31b179c8c65001898a0e7c234509195e62bd4324909098af28b45178c572001463e10286f6a31b407c61485090b89462e1e88759079d462637482d7084e399a850d0a10de1461e201840719bd41e6368842120f140ae84f902a9747101414c905e9d031bac0a78e81174638028c2d0df1d5644ec8c24e4f85e2393a8c2d1391cb142868508cd69ea31bc42c88f50a30710041e64bb597622ed41db838307323f1a85bc6d1216d325e02990e69903109c6404e758dde39d438c8c96a30310942138c289b8328b46e08a2ea2ff0e1c23684011d253eb67d68f9aa2fb0dac1b88d7ca2f71b9c0f680391d12020c63f517988e23b3277cc9932272264278dcf1b1df245dc4844ef99df224828bbc913122a1cdc480509195e6424457a51758dd21a5c7334f63862e3d8a7e3cf2f1f8d45ce379838d09ca45c67328dbb8f3e36ea8adc4b9098a456c376516f86c60da4616516d9c3208ec759516b85ea40628b4c421040a1be28b3c5091f31407606b901ca2cb429463a51638de63afc3c78e7aa2c3108c374515f86420c94614515d8dde00f40f68e72a2b701e4373510b8dd21a64256842522154566376806d028236063768d811a2d3ee67dc86eca2af1bac35c84191ed63ebc76751558aba33d28a9ce27150d45462008389079d36b61598dad0dcd3d462718f50a29f136c7c4514d840e082487e4eff8dda36343938e569e073c0c77f896512ce25744a8873d129d452e37986971b754526374869717d5451e7548be91d594516082904ca2871be472f87891cc532a6373887b18be328a836ca2d0a8228ba6afc6f31abe1c143508ebe98ab31548364f1998aa3c6265cccb91951318663089209e373be4491506da0da3c6a64fd06d15b93bc66b68a831531380e7018fd9192631e47784ca7994e3f6464f8a16a283329c509506f994e28426b6cd6d20dd323e54e8c8ea1fb01f487e513f982a0c44373513d8d860974375513b982a0cb4373513989621ba289bcc1506561b9a87dcbbd21f5415e82b86f29fbb3f743794f878a8a0b5c7c351118bba4442884c20d221143ce2a490f2a26b18142768d3ca0f708cc83d51338df2108476a4fb18dda12f47d84e7f8d761bac35b8fdb1cfd40be1dd902ea26305040a38ff7079d419e5de9066a03b017480e5049a0921bda897c141028e3fdc1e4500fa01e1ba2709ce130dd53d261358f489eeb08b47ba512d9ee61bb279ac41f05ae3cd279bc1771e6d31d65bd8c74a25715647c3508b8ac2422a848c221212142d685a86eca0c7418c37851299c1e0ef42438d149c433bdc71051278baa0c3c2e15125a0ea1bda891ce61224309cc37b511f8dce014c719511d9936053c81cd0390dd5446e0a786eaa2331adc73151178d76398288ac2070412309a889c4211cbd444616f910ca21f0a94297510d89ca1a942b8510b8702399a7bec31b097210ac7be50058df2152435b9004a2131be476d82070dea441e35b8ce6a20b17146d98d17063e01bc37251039536323a87dd0fb0de5440601d8e88a1ff0e6420a90f8a1fb01fc61350fb9e8e0e2c75f50f9870a3a0a87bc6f50c6e13b475c50f599363e6a7e8c3911fa143ce34c90f188324262877c2030402309a865c6e92196399a876c6e909620e34865902ca1d707b40e84c5d80e201d46134c15982a31743724f339e663c62874cdb50de9434e86a90d30e05437686e8e270de1439e3738e330e3235ea872ca8721c741bc54b8d6ca1c3193c57a4d6b8dce00f46b550df8dca33843aa8dca9ff710147fd4c01980230b286eca7d039e29fa86dcb8b1712224c4488fc901621b9482c86e6a1b338443c38ea4a1af35046be86f4a1a728b48698a2ea1ab28bc51681a70ddd434e0d486eea1a31bb41dc84b91cd136a62848da8a19f09b436a86eca19b3b1c3bb8ecc9ba7374c37450bb862a0b4c20b90baa1971e046ee50c98dd6253c71490c792b225ba828c2a920a131ce372886718e543162e387690b79430e37983891b754306200839307f92fde375901917ee3e9a69acd350dd542fe37582f3085e33f285ec5550ab230a285dc55905e6394a85cc0e716f605dc01690a8a16f0ca48574e1f92ea387c4a78958a16b395c3918d14a1671bd42fb90b19e8e3aca857c5570bce38ea6a8cd510dcd42b637284ad214d373635b8dcca15701d474450a9984e371c7444c4b87760a7462550a78dca17641548ea89a27344c3764d8b95e62bd46f28d8a9a4725948328966a0e741cc69150a580b601746135091842a087c37a8c2b0c8e4242851d06d15b539de25286611ced3a5e3a08e96a1430b6c616509f842e18ec37a509d86620cbc6144e5d9cb61c8472e509b9a1a160284cc6bb0d1d359601e8d64a127424c37950978dea3aec3bc8eb8a12b00d46b94c5189460b7c7564d039a063142815d02b186e30aa849cebf0ee639e2848cc371859423e2778ec0a11b0904377508b8bfe3d362838f4ca1131bb421084a11c812f263798c291e5e2f22843cd110d1d42166148ce509de141c7604f299e521bb2841cc9b1d9d42061dc83ce9a0f1b941548d069d1b17dc35b868e9e5312e47944ba18662344260ac063065a1b9a7c8c5311f2230546164f8786463e1a707ce0f020e1baa747ce8f17423a3283fc6ed04de01b48044ff9896e) (ReplayFast.packedGroup 6 0x3d567aa8de0a4bf056c72d4fc59dae3f1292ac95112de464c92a8d22a4bb25944b38d2302460484711525b92ca259c0918121197d496664f8aeaa4af04f409d4ee79ac63b9a911c415244549567f68d9ea4a718f480a4bd597aa3ab2928c6ed1b8e31a2927ca21248d49364c48cbaa13f2bcc84f8af4a49724748f8524985ae48f2923ca3723e9491637c8699084e397a921cc3b22dd49066438f46a47f3bb46cf523d882e40ca915d22b15e948ee1cb8639071611b474952399e66440c7da52379b3e25126b1cd9f196141b65168a2f20da14f43824e319c62358a91aca0f144148ce51b91f514b940ee81d91f4a463261465c522f9b3e25144ac522d816e1c0a7dacf1d21463ed48f0522b843e08846155229854a14aa913c4e50d2a2fb2912c40107120f32911c39d21f13cde01b805d1e6d34160168d049923487c69f5167855a459a79ac2f11e69386e25e8e1b0f0638426edcddb18fa3244910ce2b1409487e76f8c90a43b1364847521b882a105c61452198b2a418a90bc1f90df137fe37486a51bfd34a64b28d2912cd39b625f8e6ca2371bb4707841922363452868c6ed0856434290ac14f00f234528ebd1d71ff53a0e1cc8e8297eb322c61682af17e9484e37680791f7d4846200838707a1483e3578704a41b1bd41ca86491fb1482e1c690caa41301e47dc5207880a0a8c1e552058c8e3ada901c31b061e3ee437351ff920247fa5eacbd519c147fe77591fe9f170b7c7c552019a5230aa8ffce391b3d40ee50c86ef141e288481d51fd8bda39b28fdcf8d1859474637984e323a13d467a890a09fb73f6c12d8e62a0cf373c83382af1ca31d8c72851f992ca25ba8fbc6ed027a052472b4e0785523ab276ccbcf1d5535b631f86450e09477618c829f1d593f8e376813d1fc53bce7798d6298e70c3c2f385c4a24f15142f3912698bf317c63951dfa3be477462f8d6c9c07477c62f91dd1c05412e8ee8c5f209547868f08ed89923477c6484ef9a3ba317c77c8e069dc7317c8ee8ee29e1b477c7864d6fa3be35ba629cc5f18a5376e62f91dd1bb532d662f91dd19693b8662f91dd1dc13ba68ef91dd18be3be47744eeb98be3baa838cc5f23ba41c264ecc5f23ba3272651cc5f1945367e8ee8d9e9dbb477462f8edc9dfb477477e4efba3ba3bec49b894c988b47846224d63a3c2358a8fad1df149947ce8ee8934a3e3477449951efa3be293a7c5c5dd1f15300e37a839518063f628f6c6f5072a18e47ec4faf88da3eba8f5c02f1a0947a689c8d8098fb47748ef8c5f143231f281bd1e11dea40da8f3d1bb225947961c2914a996f32dc65c51138df21a5c88951e389ca46ca8f0d1e10dea2cfc3608b40a3c32cfc89e8b40a3bf290c2ad8a449c3f257c70f4e6785b2399c6694d659aca1bba765cf61097a127a669cce10eae334a5fecc0317f934a623981230dd5399e7338d291d953a7e37885450baa3a7a8eec9291c1e24aa8edc6eb12a225748344e5d945a14e451751d787ae0f6c60751bda1462baa8dad1b5237a1be266eccdd1b29474637986371cf1473e0ef91cea36b46d43744d3d9dce382a8dac6f5236a46042758d3ca36b10843768557181a46d437a8bbf178a474436991d71b3a13b437390970b0a346c0a7805f1a1a3b5c2d785ad225239746d68f5aa3af47442108557236a475c37251d98dda053c62e8f9aa3af0c6437b86f50dda30345e18bbf178a367427686e7212e161468d814f1e8e343476b85ad0de607ec0fe8c5d1cb647566d68c4aa3a7461c1e851d18aae46f473151cf806206228e6c6f30c6e424a605cc0b182e425a8e5c9650242259a863c1231272259c4a190c6a3931bb40a780791f35471e0a780d50282017c134813a981b303460c9096a38b053c02f9044a387383c3c586ed04e646526cec6f509da425c60c8d9ca3831bb41379194994b317c373887d205232928b0c5850f32160a60ad00d1d093b0661490bd1d8132b662f8cad18e5317e427885118be30543734c13928a25648c94c099812304c84b51bda37a1bda707ce0f22c21bb28dfd06f1449377e37885dd1bbd46f68de91be9bbf0b7c6ef51bfa12e2f0c37a8bbf1e8e07e437951bd89da1bd28ddc41d083e30a28dac6f5236a13b484b4cad995a328c82c887ca3730a7c28485d90a5d46d637a86eb177e2f0c7a391b508321ba28dbc1f90ded46d637c86f703f21bca8d9c6f10ba23652817c509205d46c60fc86f69ddf0354649c2331d093f666ab87931d653dfe37584c51efd390637684a31c8131e665c896f130946be8d78e6a9adb3be46b68c791fb2324c7778a9899733be465c4e039df2380a705cef91c1532ee77c8cba9e0b3be47824c7b9df231ea6edcef91bb531f677c8c7ca35f1e1473151ad861e17642e451ab83be1bc2885c6e905be442a8d4c6ed029a34528d3c077006e3a228d2c24b1d6138063768269232942662ab9098973b07cc37b4b9997322e7470051a38dca17741548eaca3431be434c85491ce1467e0be919d8482361a67bc6f90a9a33da8cdc6e7007a3f128ccc6f90da2155c7355035861a128c24f4feb92e6387c7148feaa107345c6c09082a13f427c81a8c2a9db73b6c37b519785623d8a832d0650dd1465637690530e463ef27eacfd50dd1464e4b8893919614646806822d1cc940ae81a902a98032f5c60083ce9d7b)))) (q (q (ReplayFast.packedGroup 6 0x1bda81bcef5206e3bcc36a8cb2a66f0b9c7295335840a1bda7acc6f10a9e3d62999cd0d068e396a998ce0f084231a2997c6f90d6e4662796ce0f23523cb43754c6f846a31ba996c6b905d211a2764c6e90d2e3b22995c2a720bd4ca63748edb260207e410286f522e745cc37953279f8614dc63b528586524a12968c66525a14c9637285dd05523aaa739c6f90d2a39ca8d6cda92359468e16a91a29ce73cbc72f4bab8dce31fc5d58cca9acb17446d48ed097572eac6b24e3583d6096471a4da19b422eae5d58e72a64733fc7d752e1894e4b82990c05d1d114a1625d9284a63f193480a531d9b9e437a98dcd6f1e1d4c6616a90dea62f19947ee531583b6336c95f5313a0323e9a988d01d184d37fe16b8dfea61f12841c683cea61b0b74956530b8a8a179c97a530998d630a2983c5450d3e164c8f152af8bf24aba982c4050799366e34c8d78a187139434a92d11f220a8479790c2a2e71a948b94bff8dd20e1c1e78bff1b354ace1c392b2a6070b7c6ff4d198cca0e3468c53018df210843688cf6a2e71bcc3329172a5d31a649744e4b9c9a1dac72551918de619941c186011a31445e37c842b222d333e0ad8cce9b9b1be42a48dcc98d714246354fa58a8a3e926ddcdbb23214b2e06f92cb1e954bfe2f383291c754bf628391baa5f71b9416f8d069d4735e466a8ea2a5db038497652f996063832769ced31b720b6c86f4ec59d8a3b343c386eaa1c343845794f899b523e22920c6330c6a4902649c0d119254bde25091bb1d494bd62e88da90b894bce7108e3924954bc625d8c66a5df33948474c978dce02a464b528ba5162bca976c0db184d4bae153853b0a654b9621084a125c94ac649c894325621ba2974ce610f46397a973c6e70152447a972cea50ed639a2971c4a325c30c6c75252df92de32ea6abcebb0ef6355a96accad25a932f65388a0f19794b761528ea89c33386437b4ca58dca219c6524ddf8f2e377a96dca3b23dd4b6669e8e290dd132d63748cb51c5234f296bcaf30c922bd296ace2124954b4e134854d0df14b4627285289d671bac37a839f18ca387670e8eb31d9d4b3e02f9008a59b1bb408780711f353ace5f28eb2a5971dbc7344c3998ae30e46e052a7a54e2a2a8adcc9b22b63e6a864c9432191493e3778a191c56493a964ccd5081e38525fcc6f908324682759ceb3181e2fe46164cbd944248ca622cc4519793ec67d886eca58f1bac25c84131f2d4b1661483851bcd49863529218996f32dc9308ee2a58732ec782515f897a0f0c7b0915f1c9d486616e921897db2fb47c88d94a0cf2ef483352c1950e323a934c05f24d14afe03090eaa4f312f493c51598dda03548ac52bd8c3a0fda95dd14114494ae65448c8ea4c7498c6e04db7821636da7cbc6eb072611b47cb4fa58b2a3e926b4c7651ad14ade7a78f4d18514ad671e90ea9b57224c6d58890a567104c7d78d9aa5633b9483e52af89ba423a956c4131f5e114a955c4ef1ec132861cf8c0e996732cc6504f178dda10842518f16a55313b475e52a7a53a29d28fcc6e70dea47b42f38fd920ce3e347a350138dce179c8095255a4aa47e27cbcd690eca3e5a952d0c924614a8e449916f11214a86205840d0e093ec66518cad10fa219c2518fb0a4d305040669268a53f328c776529d947647ca94dca691a7d4a6602a8e90a52f281461e519394ee2a2a61ece0923ea286476f51b38ba246cc751c7611d4549564a886eb24aa30f48c950a197822eec850502b95e640ac57a4f0d87163a4a653c93918f945ee035817f22f545965c08b8322c92ed65dc842d176942e65bf8b7d21713c167828ca698f731ec6534f079e0a3c1a655cc7b1e0d31166228caa9967311465951efa3de3c3294ad1ef14c547ce8f78a6098c331848f94f1b9e3647ca65dc98b197547c648f91f0a52738dc37b5277a4ee1be2948cdc50df1386e70d86eca237108488d5227a44e1bc28eed1dd0dc9480e89d9202a38f04148e3528f83f21be2777ceef0ded465e1e29196a51b081437b5079865241e28cfd19f0ded45168a286eca1f72f0487d52498a9e4922911c5fb2445341602e8d049f173e2c3784e0b99a61b927eccfd90de93f461db8fd09ee73dcc37651eb81a647aa93dd27b1c153f26375842905e612e469a50958dce02ac84a4e49855e39227ccc2ad1f31378644988911bc23f226b6cd6d15e9378e37a8fd91d761b046f15071a0e2382a915d22b15e54a2e31f8af4a51325ec918526f8dd61afc25c926ea50f12e4942c413093d39b635e8e6ca50725bc65b507da0fa304a65cca6914e1419e3738bbf20cd3b8e7718cb898a3314437252819e8e3aea809c6e705ea1bd435f90131caa40647a38fd91d760e5c2768dcea4ff30d46e8c315063230a2728c6e71b9e39446e84d9f9b3e3b9293ec6ed029e04147cd527b927241c293cc2b107e949de8c091a0a4eb1bb41358105239149ce1788d50a4e31bac35f82f5098a49be1cf9038a3eb28e48fa526d941a493a83ed26112dd431e0c68188995332a46568fe110c930f66cf8c3d218e41f2935c89301662242921c8931122490c7e451eb80ea47aa934c155027548b605a922ca4cf3ebc22b8455181d49965ed8bcf07ed498e61d8c56a4c338a44a84ee79dce382a6f9caf315ea35f4110821f1be5378661e916ea40325944b381212401) (q (ReplayFast.packedGroup 6 0xb4c89553ef85520f22771c9391c723b8a9f6c4a117b1328665086f4a7d7371c6c04e839f563a0a9f4c38d27594f9e6948d3ca7cb4cbc37a53db9e8a1bd28cec171233934a669493daa69b2bac78f934ca7c7328c656887b1e6e21929f0ca5d24c6491a9efcda90b8136ee37b80df233d4c963728f85095a0b7c3b393249b6336c46dd53dd85522f629edce291a461bac61b91cb18553d6e5d78da91eb54f6615683faa7af0abc2028ccc9c6b054411f8e34a7ab383c0828f7ea7a700e4377535385ea1afc9a953d18aae4efa6abcd570de94f3e08290c98dd224e48644eb1828a3ac29e6ce43186e3eca8b2cc9b0972345a9e0d3c10df14f1e7979112a7874f0c37c93c70dea122424885571e8a1ba269ad1c70dcd4f0e9e382050de94f1e9e386f92786122424083290dce471c69a8d0d0dde40748b2810f1b8945968b28dc4a79342f49d053c7a78e4f248db86f2a797339499753c98912124466e86e8a78f3b6c244932ea7870c6c3724eb38dd61afc75953c19e5e1a5c7374e8b9d161bd499c93c10aae4f0c37c53c58cca3a629e1ce8b231e1bd288bc78f0a5d4f069e08e8b040a1bd29e0c6f327821bac2489116a7833a2c244849127820414198832f0dd21be49e193390de94f0e3798f2f0d2e39ba9e0ce8b0dea4f040f986f2a7834f0424484910dd20cbc37c83311e5e1a5c73753c1a26e03541348f3924061b92745d13701aa3a2c13493c1020a3ce490186e4989b1ba416c8c4ca7830ca43758e8b091a1b9c37493c1021a043c9e186f30636488c37286ef262230d484e53c383f23a2a9e0ce8b04d21b9c934831b0dc93a2e244832f0df20cc4672932e9ce71be42a68e729d5f1b947578e8b055644ba8f0c2050df246047a2536594ba29dc78a8f331e3a4d948f05385a70a30b29dbce0f276d3a6674c86f2a77f1adc88c87851cd54ef60268b9f03be33a2871d0e325374a6c54453bb8dda3f948ca53b9a6e21bca9dbc2451cd54ed60be93a69eb70f047ad53b3a276122468553b18df21d246ec53afa2fa35b29d6cf5d07914eae99486f6a753082437b53a7835e4d1a9d2c15b007a03ca9bed37d0a61394e16882e51ca54e8e084810b1c7d44f689e86c10de94bbe5e18bc120524a8c37351a78dce0c3c2f38d509b7b07e410286f522e61ba283ed13909463632630cc6112263c6c65788ef0e6a245270ace150de14d466d49350996f32dc374531582de4c52751cea30de13b8e64e8ee299a7334c372537ba6f61bb264ecc9d20f92dfe5bf8dbca5db4bb48d35227993a489a5dbcbb725dd457e8af86e6a6d74dac37953a18bf2423a9cfc20f0ded4b9697286eca5c34b8437652f1a5e21b9a971d2e30dd9324e64986f69f9b3f343795219a4321bc2930d2610de14e760fd86f69cdb19bc73650a19786428290ec547243939be37c8e6f0f36397a866d0cd0dd535c66b886f89b6f06d46db50338ac640ca6b4c6eb1ad23b3a999cc9b26654c1e98386f09c97392c37350d9a1b21bb27a0c17f1e8140760c0901c9e6b152c79a4fb39f6629f288cd1190df14e6e2b18f9ca7331bb47f28fbc97fb1ba4379838b23023cbc5fe9162a36746cc3785337859e4cda9cbc6f30bee1a5c7bb5395991e2a1c5448e2714aa34fa621c66d18854e4e76d8e5ea7233b6c72f5383a7061bc29c7c5f722314e3677b86f725e64d8447789091202090464951758dd20e348c084ad22e94bde97b86eca71730ec72153898c361602769ced30dc94566376826f22b14e1e6a78ec29f6729fc86e8fb2a70b0e2482b4e4d8dce373c61682eb1c99375637382b1064a37526c4c3831b120f5c1e7538382be3b0a807c6e90d2e403a716ce2d0dd14576377817d22b937ae374838d083244e46f58bd71f5d4576120915ca7030e04828537f8de207640268ec2a6fb1d5c2964c418b363102716c2d91c594dee0a78fe51a294de62518ea919c20a9416c8f46a22f445c37c53778de60e3434b8f52a6eb1be43688557222f445c3d0905ca6e710849b8c6971ce14dbe10786f6a6db07e437b4db7809a36da9b5c38d0d2e39ea9b4c6d50dd94d9e53b8f151e663c747918c451de638349b2cafb15d6428c881936399722a326ffcdff0dd136c63348db0a0c31ba437886990dca3e1416f910b06320c5483053619c72492a9afc20d041e0914928523f920223bc71c923ea6bb29fc53e84a9095e4d6e2ce85a50e0948462569210a31b2ecc5d78bb12319423e26d908ea06710bc8195359a05e356c61453578dca17647c753559c1e04146734d7b8df2106435c8ce6a187389c52a5227a0fa48c28f1c6f10ba21bcc34a866523c6489c861509ba13635ea73fc6eb02b639fa9a9c5e719e934865ea8d209ceb30ac65f81671ce93a661c6914aa10b155c84253119c7e4c427c9cf931859337634b8e8d8aae3a3270ace1519b931de5f58bfd18594c9e993853518ed440689c81411d5936f66de91009d2f1bc474b8e989fd7250c8ed895f1fd5482e37484ad24154d46614901f1eb54d3e1349122a0fb32b477b89092496251476e907d0dd14d3657d90379c1a40da9a5c3b91ff94d26154866507a54d1e0ec92bea68b107c729534384523a129a0cdbf0a5d32de7708cb6a67f25448384d6d9ada2bca92fc6e700aa497a99ecedb03f239c28d3cc271e62469a99dc6e710fa40a4775533983e6) (ReplayFast.packedGroup 6 0x77c0b193c303123d9c4a8895912de496c37754519dfa25f465489471e0631ec926913d1fd6053c96788ef195e4bcca0b919527c6040c71b52b192723bf483c887d19463bdc78d89471e061bdc47792f31fd63c1465d92b1247e037c8ce86eea89f1bdc13486f30da64f440f986f4a89b505ca0ad41518f5512e4a491daa893328c77b4e8b89424bcc47783b91d164a1aa1fd43f12e544f6375894f1c5244f2a23c0a9009e0252a22c2f50d7e40025d0c6d10942104c7b38d5b17421b4421586b9213a4cfc3028e6aa8873bec7818939128d5106686835d234d50fe4a8895ca87b3c6ca1dcefb12923c0aa1cc6e710fa40a462954379df63c0ca1ac939128d50ce4a786eb1df63c047818e291276251a96ccee125b137ae37486f326ee37aaa18c5d9063643f2a17c6e703da50ba76ccbcd1db14cfe368933f0de650c466e86e8a8631084374505fa0be2f34666533f83f21bda84dcc7f1dae426a96cd2d9267d50be373803d24bd388e86d926b1c4637e28a9cf2522a550b60fc86f6a85746047c34de18dce017c0a78c96987f12ac61f4bb78dce017c84a4d2b977234ac5db4d99865236627eac2050df1391e734876f1c8d41c669e90711faa378294dca551e4a4a6aa14c6f30d2e17dc9cb8c2d0f1e43ea6f1cde30dd535fe37282a9228d42c685886f499971b9c02f8ccb1afd3b7e89d831b1a293a0e61483811d0547d68fa8a191dbd4afe0ed92bea707337437951ab9a060b5c8d59382a06b0f0c81a54278dce179c63353738d6e4dca9d8c697276132a678d8c61195e3bdc4808ca911dd372e93986e698a31b9418d8c50a57b186c95e5017a02e372a9efc57927bd4eb65d98baf0cca0a849d65425a272128472c542383da01e40d781d0a84332cc1398c4499f70e6467d5065978a4192a0fcfe52531488650c86ef1e123c2c910906ea69b428c9a651fd897a1b3c35e91fca68708e49a151fd8cde47f25bfcc271c7e00ac5bf541d855e3a72a0dc509232d506606a8d80a82f240471c9402a82b3fac926541392723faa6ecc74b1bb1504637b874b1d51503e0a592569f67158c72951ffa3fe32c28f2d1e50de53b062778ec0a7174e2c7d9535ba6b629f2784cf09143228927f3cfe7274d503649c8feaa5531bd435f92a91ca1502e08981171cb53bb66568eeca8130c6c72054078de2013c0e281dd1d29501637984e10c6e39e292ad25524614de66dc9378a79f1bb44be93cf24614a2662c92891e7e4322a01c909249550069268cbb279e25ea73cce790de54ffe5798db504221bca98cc6e50baa0c5498c4f5f9db6081484b4c078bee4cba7b3c4b91ecd3a460268e9097cb2f945f78d50a20b035403c911b0dd135763728dcf1ab92e660a481510e0545c68b886f29ddf38647774d998dda12f46cc5209a4121bb26cac6f10a8a36526f1c4c505ea40e289ec95d12e53aee25b84cb0e0945fe1c9917ea7fb1bd437c82050ded319e37384c518cd307e6e286f69beb37d47a74ea98dee09040b88c92a7f305c47774e498dce3d1c9208e489bab34346ea4e558dce0bac72a8bf10b05423625185d907720e341548d072692451c1698ffb09c23e229bec6f509da30346058c82a77f4efc37c4c17982e4df283dc2f50bce33fa626c4a3189939466168faf05da11a293cc39524f13f7e7138fdea00712ec80153fba7f61ba2833c6f520ce0fcc1f58f471fb1355e26b8c28a79330a46d493c898b729f40e38a7ea1f30e249a44ecb87e60fac7ec53df8aee425a9fdd3fb0ded39e673c87751cf943f62e087990b7d4fee9fd84210df2107c20e848b226e083c10690fd18ba371c37386e50bce4f7a9fbc38d07a54f7e2ec93dea7f74fec372806900ca1bdc5c9cdc527b54fee89b84a327f61bdc9ed820f041a317437393f11726123c9fb85551d954fde24792ff0dcd2e4e37b93db041e083462e86e727e2371c10293fb17263b6c9fb86f3025a04ac89b90f90bb2316a87cd0f91aae394437385e709063e3436786cb0dea1bdc25186f30b5642f42d9907b0dce38648469278a0f73a1483d900d1f3e0a7c7a393f91d5214ac7ec86a1183e4052728c6e70dea1bcc72885d92319394661484ef1e99355e25e9034a0f71bdc742829d20f54f6e76d86f9265e1b442ab93da98b71bdc107820d18ba1b9c9f882050dea4fec62d86f7040a1bd49fb8d490de5316e3bc86f718b6083c1068dc7094644dc62e86e71ef2081437a8edb27ee1bcc6ab86e70dea13bc2768c29097a47b47284d579aae4ff47a34d57841e083462e86e70bce081437a8edb27ee04b40958129024e44dc0928d571d761bac89e86bd0d5e378c5cc8dc5185e42f461485c3220a120c3658c071caa0d641ad8f5ea7fb12f48334e51856239427afc6f3071a3d7a9fdcedb00fe01f49fd914d0ded4fee37a932f1b8a1bda9fcd00d1eed3e567ca86e69f3b0bc47ce4b938dee2e4c10286f90da2155c7a24b938dee2e4c76d86f527f201c46e2932ea7f31bdc9fb93f90dce1bd46df86f30bb231cc6a4919721794fe60be86eea7ef4fdc37c81f90ded4d6e9ad8a7ea7ef44dc9fb806500fa01c437286e70da2155c2f385d90b854fde9fb807f1c6e1bda9fbd3f70aae1b4497f53f78dce01d471b86f69bc3472c6f053f59eba4146332838d20a13a6e378825103963a6a9c0c3bf27014fce67293bea7e3))) (q (q (ReplayFast.packedGroup 6 0x36263328d88a52f058c0c4524fa49e4a5a8a8c66522a23fec9958c2c991f039c37c86ed08421ba28a9cf2522a62a346478f192699516607386ed09421ba29f2cedb03e64f925bec6ed0df21b449e5832f1d49333e66786ea97032e045be8cb69b37366c378545783f24f6a9e3d3c70df1515689e893b1fd5512e506944a989b31343744f4d985242f42778f4ca8a71b94373902910ce21f44bd8e3911de1ba493d8f7312a13d9e18790aea69712849a553c3821e41aa668ce3924f54c063328bc89c13283c704529b81be1bb269dc6b91a75454e8a9929a9c8b1b9c2f38329097645aa7f4c6ed00be3fa2745d21f0b4e498a9d8cdd327613d0e7a186f8a1931bb468587331cb15136579865515e9315e62b86eea7c74b0c8f7536795ca4d9a834ce391ac5444e8f992c39432288284ac6e703da425274ec2a31a492f763728c2d1ff60a8c5ee83751d394ac696c921e9b1b44e42508d8ca47f326c25e8d1498e7176463954359c7248da762c6f3071a1a8c33191709d8f3b1c1f48ec499330e3464c53ef8cca4fba8bbc1f30de947c691580af1b1536ee37b826f1b7532b6656924b23e245dc776543792721ba463c92311c5225446b14ea18c723d1c66a82dd1d41473637984e12399317e373887b20b23baaa16d24b1fe2328a7ebc6651fad3a8637886a51d4142666d49430a593164c95092c8a7d319949f4543ba83e476a79ec6ed078a386aa1fc4ad27b93a3e1508bd8a6633bb46b153e985424fa2905c6e905be1a949054f09855217642954ca39946492c8f89177253d3e2ea2494169bbf377c37852d591de38e496a4ddf89ca1a946ef8f8aa82b3bf4a0a54519dca507c78191db28a1419e1f7906698a7512462951f3947a47ca94aca3d252947be51e91eea28345047844cf7a282289a837d06f1e11512e8378a26997725c465d523192e248c2630cc61128d4bce63089489df7318477d4f1b9e36251aa0fcf1b12913b9678d8efaa097412c7724cb1a09632c2710d04b128932b66568e209def32b477b4ca399463882846d08d0dc9450e3329142a8872f04a214db19b621bca759ceb30de94b2e07192caa06b107481a4b7b96f6507a9f9d3f30df13a0e90d8e82996f38dc37b542384d6508a9e5d3cb0df1479e8f386ec993b327465b5303a6061ba27bec6d11ef936666cc86ec99f70edc67d5343a6861bda95fc16f257d32a60fc86f6a20b09bc882538fa71e1be29fcd3f90ded3ece1918fb2980f301c37c519da33a1bda73bc6a31ced4f169e286f2a767383c9d94f5b97623d6a9e8d3d10df14b3e96786ec9a572ecc69551afa35e1be280bd0170dc937666ec86f8a76f3b6c9db52af8a8e4aba832cbbd20c941e689593c8a867179c85e85c8a71b148c29083c89dbb1b9c43e90291db94bfe85e92fea2870e347a384e50d4a18529fbc3b91ff64fda9b0c507274315549d054439ff60e1c1e94f299af61bd29f4c4a127d14b962fb8d7a9f63242471c924aa89f513c78b944f0dda10841dc8fb11dee3c6c4bd886725ca513c36886eca5cb4b94794943928864d848a1544fa89e21ec651938d0dce3bdc78d94331272251c89e8f05249a41e44be538da89e1b9c37b938d04e632a4137913b215d5056781941499531bdc9c68733289e21ec6518ca912fa4bcc0a0944b0dde513c43d8ca30dee3b6c9c68ca925e60504019827304d209bc3738cf70de2077c9988e8f061e42ba998c6f7289e21ec6518edb271a32a49798233028200cc4be87331dee3c6c77d86e72662472c817943f289e1bdc43d8ca3271a32a49798b8d12fa3bdc78d8f3d282e50ec4a48c7b249a24e47f5543f81e202fc37989390d2e4f144a3912509b63c0c2b18c7b1d0650faa25cef71e36106481f9443120231ec484924d26c2512aa1fd43f24994cc6139826919ee1bc40ef817125e608cc0198cbf0312058c37986971cdd32a613790b70dcd4e3637786f7289e21ec6518ef71e3605c49c6943b129232a49fd897d18f6493449c8fea9953513c43d8ca30dce32a437b81711db6050482480d50dea360499886d1213250b466e86f2995341e497950998da24f428a1cc7b28964932a0cc14128314bce4be8ef71e3623bc979943b129231ec92689391fd5513e76d944f0dee450c84c8c131952017c06f81551fc2345c477913925e64f7462f4ca9a82e450c84c8ca912fa1bdc02f8caf11de050406a94371b0231ec92694352279304e654897d2876252463d924d12723faa84cd44f0d2e1084368909920f221f46518ef71e361bdc37589512886304c06a80df282e48fa609c14f0da210848a1944f0d2e017c60983b90cca050489792b10a3e4f12609c13b020a39ba91fd23f1292476c60992c2a2871bdca2786970aae09a4399827300be41d48a191131c1e1bac4a8897d029e4114685893911de44e465793dd1e36219ca1b8947195a31ec4ae92f320d24932a28d24d18f5513ea2789391dfa1bcc37b94510da225f465489471e0631ec926913d1fd6053c96788ef195e4bcca0b919527c6040c71b545180be24e4a2786f728a2383c2108d591f7e25f465488ef128e510c657944ca8a33bf4379945120f221f46518ef71e36251c78192b121923bdca0b92691e6e3a2c37581031c6d43267f592c30dee03540a08033094208b449c805f128643248e38e452602040408186f119a2) (ReplayFast.packedGroup 6 0x4d065798af521c2413c32a900a9f6b440c5968fb49bcf11ac6f34bcda47630b2838c8671dda1b946b19070a4d349a437b4bd389ca17445e98bcd26823aa42935269a65249a29a0cea926823052934d269094219941c69080a4d349a437886e50dde2ea4106820f1e9a0abc3734ba98dca49a43778ba90dea1bc476d820d041e423c7a686e706521bd46a482b11d9642f461491bb1ca63d1a934d269094219941c690809d8f1bac20982ed08de3b1a934cba90dea1bac37292710dce49a47b952ed8dd60fbc1f583f31f2e4aa25d4c2050ded3e462d685a91f213f9e0be934698ef458c7a98c76a2bb4e7c10286f69acf4e7c10286f6a7df1be435b91a0a73f1bdc994939e9797138430a4d9f9b3e50da9cfd39f0df210845e593ef07de128c37b826f1acd4e7e5e593ef04ce1bda6b8d1f514b9467e484942c97972f2c37a919f1ae24fbc3788bcb083e4e7c9f886e69ae31be434b86b70abe17dc6b8539f8dde0c4c1698c3109461bdc9cf915d1fce17645d48ead05564bb28cfc6ef1796107c9f783ef0de6467c37b4f158dd61afc7b5536394321bbc52a8a0d2656288453a93631e2a48e26b4cfc31ad14e8632f83caa5970944743519f86363d2c8cf4bcb8dea2f2c20e8da925961bdc9d091bb185e4fbc21086f908261bac377939f041a465c71e52cb9796108437992170ded2f2e1f784a30dea2f2c37b92cb180e176418d93ef0de21bbc120817d233e305476d94051f461bd45e593ef1db6423c9fa86f5180e0c6c1f784a307ca3b2c723849f1e924de27d1c6eb0d7e3e8c7b58c2d179e4e9c722508f8a0e15548474bcb8de64fbc1f784a30dde1bdc965919ea7df1bd41f784a31b5a0c6c2ec86f727de1b54a188bcb0a0e46ec75393fb04d21be49e590b70aae4e6c6a28d0d1f894fbe37b85d906361bd425193ef1862107c9f885590dce4cdca2b86ef0de6301c76d820d041e2e549888bcf1e8e3b2a5cac4a327b94fbe1f793ef08261bd435f8b950de617643778e73229e1bdc5ca86f307de128c9f784130dde1bd473993810d7e483c37c85d906360f847528dbf274643f41f583e507e6391c75e93fb1e7213b45e7934907163942752c6f308263a928a7cfa31ed6453c6df92290f1e3b6c8878f471d95443e5e9910ea4531bcc2ec9229185a13846fa9404a4532f4c914514f8dea1afc20983ef1ed63e8c37b86f309464b2c3778e730482176460a8edb280a30b45e982a50a5635246d453498d7e104c2ec831b09462f3c9bc8e511f5e3a4a9f7d3ef172a1bcc9a4841d1b5217641f0914ea7df128c5ca86f32692107484c848527de1bd490786f928221bba833c10527f63ce29a4c3ef172a1bcc18d934920ce0c6c2ec8dbf21fa1bd4379920f0df21bbc37b86eb03021bc476d8b931b6e4de476550678dce179c7c68edb20cd4d265ca86f30dde3a9437553798d961b3c2ec831b26f1453e251914f1eba4d229c0c66527013d366db93109d4b1bd41f784a30dee4b2c7398241182a4e0476d920f0df2176418d83eb07ca0fcc6a48ea51c8e3f647a686cf0d9604149fd8f39178e50ba7c4cbbd17823dda9c0c5d927ea4e0426d8f889ce7483c37c941127ea3b6c5dc8bb309b6141c7604b958dee515c2109076a8af515c37b538788421be2a2cc95128b137a67d78de89c0f1bcc35284dd212550be6dc9016a41f10843688cdca1030f848404b8fa46e2e3a612cc25241d38f63738e3d285e309a6f4cde918592dfe92392949b371bc42a48d9aa1f7335476d90faa26f2a2c81e8a749d4b176418d84a31d4a44dc84c820d041e30c41698b7f1c0d39e673c8dd3270d3976923903b1cba2e5289bd13727f63a92936d26d14b930ae64b8e2112b12e3e4a88959171e32ea95ac1d502de4ad26d0d2bb2079325e71c9436a65728348894b7d9c7248daa2cd23728b1489e91b8d9ea8a716648b052e18c32346a940c6f517ce4a02868d0fb19a92e566fc8cb4a4cf2f54933511399ee444a5c7c9391ac54d9652a9364a4db4a9493652dd840a1bda9f7c38d27dd4d261c69348979f2f3c96e4c8da1763d32718ce3116063232761c6f102c609347614b91977a2f045e294289dc721f465189391286256437486e71dc64a0c935925ca86b15243475059920221ec372886520b23baca1a4e6992ce10d43744d13991e07e437951f38a0e13646954d6d89b242129b1ca8b26c643749f0517da2fa435c1b98d6ca07b4a7481e91f2a8b32564a1b50378a8a35e2647c0e70dda323c81b80e70dda1be436880e1077a516468986e7191e39a45c88b8f0dde30bc5ca80d7120225ec86886eb12a24b84752945311de32bca0b941f23b64934a28887d1c72219c3729029244e45045078cf727c640ec50c8a21252a2df499581ed0dea08ec64d8c971b42425461591cb14d229d478a8ae5065e2cac73993c1213e45dc52a893b15a229746ed8b0322a540de9f286f2a65729a437c855711de38e419786d126562a4c37a8a6914ea3c5457286f90dca23bc43e8e3910ce1b9c814922720761b4459590371b121be281bc6f315a635047998f1d206e295452e8b0326cd4cae614932b22661ba2995ca930dea29d478a8ae50df221f443386e70dca40a4913903b0da22cac3798ad31a823ccc78e903714aa29745819366a06f1bd46a08a9315ca389c545910321462bac57d8b03206d)) (q (ReplayFast.packedGroup 6 0x4c841558bd89d371bc40b181df1d354eb653e8a7f038e07347e94e799e3a39e284ac6e700c24252805d00b08424eb437993e50ded34fe7898d3f1e324ae478f500b8dee1be49d681f90de53fc67f8940298a7328c7f88c52a7c34cac5068f1314423ccc78e926919664dd47068afb237a440c7e08f0114fe29c42d393e098030aac1e34fb59e1e3f047998fb49cf349a457d8cb31c1a4dd27b7cef31965360e6c18f5d9e42428c6a08ae297d72b5c5f54f5b9f823cfe79991031e3f3c748de8f2315f632cc8efce0d1de53ba67748a8923bd3bc65438ef09e4f3c9c57c4c9f993e3c7a7a0cc9f15d9428e8518f1e97d7428c5764f7194ee2a32789ca751e253c0653a8a8c9dcb3b947804efb9df63c0277ecefd1e013c0e7728f029acf3bec7814f2396563c8a77acb2b1de93bce5958ef2a4d32cb47915375965a3bca725c6d10df13b067608c289d433a8437853f789424fda986cbbb26194b8630d92e0a593163c9645443978a510a6d8c22d1b612df66518b7ca7cb07e49f2539b862a4e6a9f4cbaf27d1485690a86ec9a7734ec37a5035897a40d25bdc07116f53ac61318eb0a5674acc3744e479c8e1bb282cd0590dcd492e10386f4a08f411c37b4c2b83e61bda7d9c4271f653d961de8f649b4336843774e21995a38827ffc1b11ffd329643e88ef1946219c6528c2a9e2b1bac35f8f14a75b4eb437b4c5398a6492a5e5cf47179630b28b4cd6f1e214a5e11b9296a65350b492353ada75a4ca413386f9084209c434b8e6f0bfe1804137909d21114ca699491691c961bbc9d686f126ea1b9c9348d67041a083c7b885e717d63d046e28f3f18ea34346eb4beba6ea1b9c9d686f103b22fac377817d035e0ca4106820f1ee2179c8b48d671db649a4250838d1cee4d843328f5b190a46ec7ae80e100763a241558bd89ebb1b9c6e28f5d1862130c3678f6e9ebb0e34250820d0de23b6c3738dc51e7e30c40268c751eba39e46868c010c6618d48054e4ba41e1be2805d00b1c952fae8b4920f242d45a637a820522d24f6a9bad32926e92f5e5eb8beb17fe30b29bad3ad0de24dd437a8fe7241e1be27f3c1af1fce1bba9bad16927b64eb437881af1fce1bba934d3ad0dd649a41339374a4d34ca437593ad0de21bbc93486e7273e1bac6cb9374a73f4e7c978526982fa4e9c9ba530d97864c326b3cd6724d14eb637b93ad2102483c6a493610df24274937906726163cf49d690811a924d8490786f9213a49bc98586ef0dce4074106820f1b8a3d3461886f1185215148204d698dd6104c6b44f3d9e7a4bfa985d08126164d846a4915d214a179c8af8dd705e24d42985d0a521021bbc93793611a92427490786f9275a4074106820f1b8a3d34618930b0de1429684086ef24de4d846a4909d241e1be49d686e7203a00f4106820f1b8a3d348528c310de2497c2a28ed725e949be84093611a92427490786f90dd64b1c7e4926f0d7e3d8461482ed22ce30b47a384ed1ebd42068408d910df210842ab8d98a103081437a4d918dea1b446c886f8a0cf09a48334e9b997e410c0278e9aa2bb1b4437c86d522b94eb6250838d275a42041dc918b07ba45f4250838d275a35249b091bb23cd45f68be86f7040a1bd28bec6f922fa10841978f68a3cf42747b451798dd61ac48bc5321807a03840c09320a2fb1be421093c0a1031bdc250838d275a19943b786d10df22f641dc90810556462c20483dd0dde45f46a49361185246ec8f38c311f923d2c72786f7048200f49d280c11c7e0834854517d8dee1be410286f49c9f1b9c2f38e4ea5e3179c978515da2ba49a273cce791cf54bc6373832925e1314637285d518a14ebe9d7836d22f93cde37282a51e6d3b8e72e8ee2a5db405480b4eb18456094c0f08eb0a73f4e7c976544d9df63c0c49c8c60a65b3ebc99650e1a1c251346439340a0d341a469e4c91a1aa324273bc6cb1ced3f3637984e50d4a3054a1c8fcd1f253d5628d8f8ea3a31bcc35291d11e8e3d5292ece5d24b94b0e96192949cbb224c1ba8890a077253c375903b248e397465a8bc1211d2f4e8b986f097172e2c93d52b389422ef45e292b29e6f0dd480b54019a1a3a425c5cb87171a490a832c96720ca25925c6cb8d1716315aa16cbbb177a37025c3cbc3178a37025c2cb85170e315a9b9c6f90bee4dca6ccc6f51e8a1be2976d2690df21a5c21086d10aae4e425c9c1f30ded49a69348b9325da041470784a11b312e4e97692691c1e2e4c7bf86f4a87330546c38edb28092e4e10286f6a5db49a437292ed02161b9c70786ef172612841c6866521012e4e37b901d17254bb697688671dee21f43729439285a507c89e8ee51e0649a4a008f051e6e281483786ef0dce1bdc80e918f17a61bc452a8d6f25124ed437a86eb0d7e3b1c9078b2d19522b4458186f51b6a2b8c5028a6926c54bb6250838d0cca42029dad3b515254a2637b820d25112f4e8c786ef0dee034493482411c1e2f4c9764f378dee1bbc4338ef710fa1b94a1c942d283e44f47728f0324d2500478286eb1c52253c373902916063cdc9d58ea926de4db498a8a5511de2b4454989391c42412c6589283228235bc999897b1a7a283c88992dd0dea2b8c6da920f165a40ec9b253338dee043c6e24f159e2a4ccc6274e778bae39da847d0db24c52ea617382d126895036a0f940d2801) (ReplayFast.packedGroup 6 0x46dc8c786f30dea1a9427290fb2219432e86586f303f21bda865c6eb0dca3a342ee86e905be1a9437b8545221a1644865826704d21bb4251831b28362f541c292aca1971ba474686e505be1a9437586f71f0a42ec89f831b06321bb4a1f80d520fa432c1c293c9040a1bd2746c6f71d1a1bdc720874b21e21b949ee86e91e2e50fc06a92031b4d3a360fc86f2a2971b942ec8fb306aa36a480b83850a1e14348a5532d873e13149964da78bb2369c34b8557176246046cb8e8d0de9390637b8e4103f21bca720c6e51c8243c49ee86e9287e1bdc9a286ed01aa480c7ea85d91526295487e8a69266f1b94374943f236e2b4450c8b0312fa1bd46da8ae3140a219477b93370dca1ba428486f526c242ec76d8e82a66f254499b86ed1b7e0354120905301de3a1299bc90125724d6ca28924d20de35bc9f093370dda03540a78fb9259a01d46e25337a0b2317c4ac9254a68b1bdc9ee86e91faa1bd46a486e50636128c2ec9099083e0b4c2ac9345266e2f5471d857f0afa3d1c7af4e418dca4f7437b86e904d21bb418d8e41083a107c84c51ad9b6a1bca878c6f721e207e437950f18dca1ba49ee86eb21e246b27bdcf7b0dc943c634b8557217643c45d88f2ea35b1bdc8d690770de546b637486eb235a14242838d970dea1b9485d8f4f1d0546b637286e90dee1bac8d68315063249bc9b08f4f1d0549be10286f49aab1bd437290bb1e9e3a0a8d6c6e527ba176487e541ba176426281accb922054f7637b86e90dca099c9ee90350dce506c37b91ad0dee1ba46aa8205241e1bd26aac6e50dd250fc81a86e727ba1bdc0be86f1035e099c6ec8d551c6a4feca1180d524de075c5cc4d558dee1b943748d550dea352418d84a30bb2390420f8da926c24f247b0829f1ec6459c708914707ce3d1c1f68edb1fb146b60fc86f2a8374724a1f81f90de52e669a18b98a06b1ba4372903528361bcc0fa86f51a9a356c8d6541b8dd240d4372918f0dea353466e91a5884a46b281ac6f727ba40d4376817d0de206bc13386e50dd241dc379943f1bb238d406a91f72686370c0e981e503a201f403f8dc49b87099c3818dc3234940d637b86e50dd241dc3798d550dea0c6c81a941b26c242f49e491bb1f39376612482571bb12e665cc92570e0546960eb814323493e3e3728f8f23f54f7637493dd0dd610648c791b727061bd27bdc2a51f3e3dec88b50b38de61bd49cb90b31c3230529eec6f720ee1bcc37486e527ba29a437b86f120ee2b4437986e90dd638a44328ef7129e3b940be81af04ce295450286e51606463c37a927114321b9c43e8f4d0dda25f490980d500f2508ca078cab257224e49a1926f1f36075ca0f94551286055c92692a50e0641bc506932b049235bc5108fb51bb22eb453e8fc11e3239e49608a7114ba30f486d9246a7bb12b49ee50db9a7a436c8ff4f4d8dd6128c18d8d491f924a1c1e293c89a5f1b941698d2e9ee33f047068cb0a49f21943729247249e436c93d50e9a1d22b42871cf2521c532e665c8f709f6b29a47894fe79f824b047f353e1940a4cac9f08fb4a1f3100487c4f8d8dce179c7c653699c3247b27f3cf191cf14ca63768c5d1f71494e6e7864324a53d6e56986f321ae37047ad5253a4a6373a712ccc503aa0742937c1e724dd39d673a86eea5374484368919d25361bda85bc30f216e42bc37691211c494b0e96193291fcd46b62f3855723594ac65028a190dde29f453f90dd0b4e4ac2890d12126d1389637b8dbb0482037c6c3879d1b7e31ca985c6f70482037c98551198a924462781cf1b1e054e7e52e939e975f38347e04bb197622ebc18c8e249e7b41ac985ce3f1b0d481637a8319062a420487ad0f5185130366068c092409420618c9080a0cf0f6c1e54d838b760c646c1526f83a607429cfca71273d3f7e1758d50a5874b0c7898f3f17fe3f7c7e0511f8dce02c488f5081862a3392978c6f51f563d9487ac4ef1a75468e372831523454e866a193a10e09481637a84ed18164812998c9012661317e4328c5f0dc9436e449889121b60dbc9314f5ba53a3d6a958ce3924c64ac273cc6f515c639e2998c8ef1c724cc2726c6e7185a3934175913f21ea34c29cfd10315a63c448728f191bf5360e18a8d38a4d749ac96c52818bee4a027a0cad91e8138369358e5d2715382e1aa8e0aa1d335048744dfb95a61bcc56b8f411bf638347798d8328413f9e7898a5517fe3cfc52e8fc1248e2e149c54bff94d23c4c5388f711e7d4ae677b9416a3bf440c62a8c9f24b23c8c57d91df28413b5637c85611da9379e37c86bb1bcd4c8637c86bb23414d6e97991da9bcf152473054358d32106435c9434a6bb4d746f3935aa39f06848e753339de65082640c2f1190141a669490689c03440c7e08ee794fa29fc0e485a11c723b9a8d4c6ed020246a278fca7123264b0478c8f1e9dcf34a47734c6d841a083c3768dc718d932061918c80a2d7179c8b54fbb8a8a3a8a7f8cff1195936be6d78fbb20161bdc70092709f633ec4a1d53898c324e22679d18119b94d4e2aa9352a7c329f486e93e09f771bd410286f69c031bb40828e0097a32f447dd83c69cf346f46da8e789b5f1bdc80586ed0dce017c0aa8ce304d23efc08780df0dde090471f8daf1b0e1bca6d7c6f720161bb413480df0dde1b9c6d7805f1f7e055467991392666))))) (q (q (q (ReplayFast.packedGroup 6 0x3e6c8038c9b257207cc49c8f6b283e2b8c7f589431b82286492692a51e1635bc53493cc9abb1bdc74681f30de941ee37c8bb127e5384e7de86f90dd61aec20c85570dca176437384ad0552384c83d8d5ca73f1be437b86eb083207cc7bf86f4a4d721f43738e3924d547668908b810dee07ec8ec4dfb8dca176425682a91a5e4d628efd10318aa477c6da8dfaa0db1bac1cf942d20da12d48ab4c0f81aa09bc0be8edb1b26303a8adc6ed04de456a61cc6f90a9a1a6476d8e70a79b281452a932b141a2b4c51092c315e62bd411093cd18723f04923939ea58746fc52a8a0d26564b0a8e4d21f21c53a3676d8e8ca0a315fc82a4e8d9f7a1b9437986ed0dee46bc37786e50de650fc3768fbd0df21bdc06a8e8d0d2e3eb482886e50de650fc7468fad1f7a1be434b91c90dce4d5c2f391b50dca3ef437c86f30d2e3a348e486e7234a16e436686c90dee05f4a1f86ed01aa35347d693570bb208ec60a914d247e41f47c68f57182e408c3268653221a2ff28d2c6f91a9a469473751b58dea2e449b086b719ce46d48c082b11c9941467b386e7029e3e6c03880751dfe44e488a86f526c21adc8288ce7236a10945ef9428a35f1be42ab869704de44848928bb1235e109421391811b52422c2bd90c49ecf1be42ab86e50bb21bcc34b93571a9a3d9c639918d0dee1b243668dbf0a0e452c6d4918101aa0e1467391630d6e1ab437a823b182a47947a9850d185a4c7c80b4e8d9f7a1be437986970dd6106435d8edb19cd3b7e8da8ce69f5b1bb489f830f1f59401e18790071dbd414637285d905b2399c8ee9180a5cb1be434b92e4a187439486190e2a65b2f0c9964e0b9c161b928e4d1c9242a0ef482852c394424b0a996c4192659400e209846d072e400a7decfbd1d1a1bdc8a386d120ed451e37486f31f7a3a343b791470dea35248464bdf8dca17641528bdf1ef5451e10286f69ccf1b945dd8bc31ccd3ef63748fbd228e1bdc6548b91040a1bd28a3c6f703f21ba43729147287e1bca8a3cca9228e3a3486786ed0dee03547de867b0cfa19fc37486e5234e480c7c786e50de631cc9ab914b185a463c9be4f8f8dce49f40a792cd00ea37128d3d1471d1a433c8e486e70dca1ba47de86f30cf619f48c7937d1b9e17642f385bb26ae469c7c783451c99451e7468fbd0dca451c340900f236e1bca709c6eb098a384a807d00f0dd52f7e6978da8a28f1bdc0fc91470dee1bac7468fbd0cfa1a0433b86e90dca1bcc5ef8de921661baa6f4c4ad055219941c69377078e37a42db8bdb21592f7e37986eb1d1a3ef433e86810cee1ba43728bdf1d1a3ef433b91470dee1bac3728681219e1bb406a8eff227238b437486f30cf619f42ec90bb0d921b349f18f9b19363c241528f7b06324b143c7852f040a4c9c82d86f49e131bcc616820526f92f7e25682a90cca0e349bb83c71bd22f7c78450b38cee1b9434090cf0dda035477f91391c5a36fc379867b0cfa365c2ec90bb0d921b342db86f51b520e7c1c290b322c60a94a1752c58a5614a499384db25894f8e03a80711b89451e37486e7231e49c437a4e0b85b2382a60bc6f31eae30b42708c169f7b1bdc0fc8fbd0dd21b94a1f86f29f7b46dc37b8fbd0dda3a34867914724fa01d40388dc4a28f2b44379897d140a219477b89391e0632ac78d8e8d219e1ba437286eb227a49348378b03228e4ae44a192a5141a33dc9f190130dea2b8c6da86ef143241643748e8d219e1bdc7de86ed01aa3bfc89c86eb0dca1bcc80986f51aaa1bbc1cf86bf0bb216e48ad817d1ef640e41768f471db64df4858916d1f5e30b43378c151d9e48ec7c4841507aa1a8c6465059952629a482c93e09aab1bcc37a93610dca0c646aa5013840a1bda8a3c6f71f7a1bb474690cf1f7e01d40388dc4991b1bcc37285d9280a0e7c646829f06323e6480b852b228e3ebc6dc8c1d1eee30b478686a1254141669058a549f7b46dc37486f712fa3a348678a0510ca3bdc3798ad114d23f5437a8fbd12024ae482c86ef2026317ca0f8e1f12a25144926895920de2c0c92a86e91d1a1bdc37290cf0de6377c8888fd51f7a2c0c43292b91dee25f48099451140a507c82c8e1f249a41bc4808c5f0dea1bbc37680d523ee29a40d78e3502fa24e46ec93432836370c50690d518b633dc9f18f0f22e629549958fe714e229749238a191441495654992551e9e45cc52a4fbd8dde3a3437b9111219e1bb47de8a69183e3b6c54986f30dee3a3486786e50dd23f5437a86e7061e4d5c2ec905322723de47a385e71d96434452a933718e64f7c69883f107d23f627a7c6f51b6a2b8c5028a0d19ee4f8c50c93e0a1a31bcc35290d0a0271bd437385e70dca0c3c85d901318ce0ac47a74c1f80fe01f460f51118dce1ba493886f7040a1bd27d3d0bd1f4d404e37a86e70bce1b9418785d9098a319c35f901326fa0f7c91d8f8ea1a31bcc2a284e521a24442956c6e5275e437a97dd2fb0dd931be0eb814318dd506e71c8d9ea21b405414f90169d1b3a3437750fb8dd60bb423790cca1971afc1cf84b91ca13f9e5688fe70de54bee62e81551f353a363748e8d25f6432c37486e524ea07e437b51279ada460293ad43f0de5432e37690cb1d1a1ba493a912704d21bda893c6e5224e1b9c93e913f1f0949d686586e51d1a177437482df24ea1b9c2a2830f26ae) (q (ReplayFast.packedGroup 6 0x1b9c372830f0bb21be42ab85e720aa4fc6372830f0de6176437c86e91aba383c2ab918d27e23cbc7b34f719ee21ba46ae8e0f27b53dc637c86e50bb23dc4379817d14aa1ba46ae8a0510ca3bdc376897d04de4bec39c8101020624e478d8f03195636ec48092b91fd6250c926906f1ade360c37a8ca10df21bc47b886f30dda357497d81010206360c37a86b70dca1ba439c826f0aae17640be8e0f01aa4d0c6378edb1b0e32dc6c993b7267a08fc03f85bb0b62374c6c093d30df2155c7b886f30dda357497d81010206360c37a86b7276e1b342dd8dfb0dd14f4e37381ed27a635cc72d82a91e6e343408a81112202405c6788d47245a48346844ca191de0aa42568e391dda34bc6cf8a0d265650cc37381ed00f229a465090a7191e38da853c6f516061bcc6c98a1914421be4a19887d0dce1ba437284ad0bb20aa469786f51ab636a471c8ae315a61bcc52a8d5d10ca429c6bf911f0dea43d48ea940aa23f447c4a89091249e297465c8f1f14e238349588d3e99431be42ab83190b764fcaa19c6e90dca12b42ec82a91a5e1bd46ad8da9061e40bca1986cd1bf5360e137823b03ee3cf297dc6ed0df2155c37285d91ee21bcc3748d5d1c1e1bac97d8a5512fa28144a788651dee1ba43758e291dca32ac3768f710de61b94378939f1b764ae4a0f9455249a41bc6b78b030dce01e40f686f90d7609bc2ab85d915a605f46ae8e0f01aa07cc6378fe31b0e1bd45718cc9276e4cf470c823f073e360c6768d3b0d921b34650907320da28648df929d19fa34342b98a6914fe2e5c64d8ecf08821ba46ae8e0f1d9e3efc70e4b9794321b9c4be8b971c6624e48f8926ca5f74bec15484ad0dea360c9788eaca4db250c9368f1e99fb1bac37a839f0d761ba46ae8e0f19fa4334221844124cd3dc67b886f90dd21a5c6ae8e0f1f3e1bd42fb86b719cd3dc67b886e89f3f1bb411d826f0dca176437c86e90d2e05f46ae8e0f0aae50fc06a81f3182a4e4c76d85bb0b723e7c2568e672022305a746c6f91d1a39aa6aec6f71aba3ef437c86e908424f6a6a2c6f90d2e108436885d90aae2ec49e38d451cc215fc9cd4f718df210849ed4f1f9e1e3c7a694cf1325863cfc7138fc0a1c7438c5f5538ba7163f02638c865195a250c4ac8a691e263cfc7e08a7d14fe389c63885a11a523ed443286e525863cfc7b892829dc721f44a888651dda24e46b186eb0dca3b8c64e4d5d9aba1ba2746c7a11cc135763778d5d1f7a1be437285d91d1a44fc70984ad0dee35fc8dc86b723b21b3468981f30ded344e6fd8d130776459c7fe8c2d1db6302a689c6f90aae1b942ec84ad055234bc6ad8da9287e3e143788ead1a061bb48ec91211a26171476b86e7185230d489a929900e201d471b52998dda1b9c0a786e5095a35fc68a83bd20d63ff402a8c2d1e6e38ca8dcc6f71d1a07cc37a4c0b9812302c8dc4d138dce1bb403c92151b92344c66292991c6d37ee37285d9095a0aa46978c47205e33946fd51d99db64f42709cfbd0df244fc7098e8d234a30e436486cd1db635748ec86e71bf71adc37290ad1bf644d42779253212d301635b8419073e0bd48008ca108da394261ccedb27a1384e74691a50de944fe6ae8fbd0df2155c37285d90dda44fc1878319062a1b9c0a78e13095a0aa461c91210b6e16bc68a83bd1ffa301435b90811ab63b046148c1122aa13bc6868be721ce3fec616918b06ea461422291d2980b1bdc74681f30de9474e21d8e7098733ef43728319062a1be437b85571d1a4fcc0f986f49c273574372830f0dce0c5418c8fbd0df2155c74691d927e61bd40f986f69abb1bbc4be8a05129e219477b86eb1c523b946558fbd0df21aec20c86e52176155c2ec8e8d0dda43ec6ae8b031c2650fc96a84ad0552311c7c290ad283e3ab452a913d249a41bc6b78c391ab636a48e986cd25e2448454985c51432178c8df8c051d1a07cc37b4c0595c630141dd91671ffa390c6e0929d1f6a29a47ad4c058df21bac20c8ce521ea35ec676866d08861c14602905aa5e31bac15484ad0dee42ec2ab826f02fa4bec37586bb083243ec76d8745267a4bc4221844520b6475c1e850f599ca43d28e9c6f90aae39849f985c90d2211141dd91d2a5f707cc37b4c399d1a1bdc0f986f49c273ef47468e131aba2c0c37b86f90dd61aec20c90fb12fa28144a788651dee38a47728cab0dca42ec2ab85d90dda469437a8ae325ca30e45698a5525f61bac37a839f0dda035437c84190dca01e4607826f22b63b6c83e905b22ae3efc6bd52fb952641ec50c91210d921b345c08edb1af607ec62e92fb12723e6c95c8f1b1fd6250c64d924d254a3dac82d906f141a4cac6e084431ade2884956923317fd3efe2218bd4a34b07cc37b4d5d9f7a1be437584190dda3a349cf887d1c2625f4502894f10ca3bdc7148ee519561b9485d8557227e0c6437b8b031aba23bc96a8c471c72507c89e924d20de46948408d8320f6356c9908ced1d062a4c89086cd14aa44d47df8d6f20da24047768b7d254a28349958fb503e62b8c9028a190cda28846d5903b196a297490f91dea34b1bdc74681f30de9477e65c90e323bd46d637b81f30de935767de86eb0dca42ec58186f7227e1be435d841921f625f4502894f10ca3bdc7148ee51956155c74686ed01aa35749728c391b0641ec52a8a932242) (ReplayFast.packedGroup 6 0x7f462e52fb9e3a4bea8d6c1fb0ded4cce06f919c9edf2fac7b752fb9e46440c97d9420a4bb1b942ea925c993f327c77ad2951dea4cca7b7ce7b1ede2b8c6a091aca1031b942ea86e9235e42047c186e90d321b9416f84ad235e1814672918117f63482935c87d12721ba4432926b0dc9496692c8f211e4643a46224c55a20629c48728c551cf531263598c489edf327c7b74c2381aa47ac65b81fb00e24dea73dd2591e423c8c65990e99de64a5497c90e91f9d4bee97d8ef29edf3c8c94a8f6e9e4f2bdc8748f269d7f3f0477c4bef8dce1ba41c686e5095a46bc6ee8bef1e8e3afc73d865d19a6405461184791812373a97dd1bd2529415637286e7061e4d5a5f7cddd0dca1b9c1878bef19a543a68748ad29acf3fc46b34e23a5e6359a7f8cff125e5467e8cf92f2a72b489ca1b4cbd9a7a32f25bdcfc11972389c5bd5247a48e32e453893949cdb17947364ed9977a3b645ee51cb92723c0a918c8652572254437586e51f5231e491891cb1c4647fa683c3951d253456376810f00e2345292ec3191f05319e63386e6981b3d1c8bf4cf3a6c233ca7aad1af1ac24f147aa9428a41b48346068c2ca4d74b64935925c9edb11dc7b64d2ba43e491a8d1cd6f265638e4a2c4fdf8dce0d547ef510b9c1235c29f3cd0d19e94c76372830f26394c6650c92349e23389c7884d218dca175418a8d2126312e1e23c86431d25322e6f7875b19152e365c68b8727cd46be37a91af040a1bda5bdca5524653ebe7d78c2d072611a277cd10318aa3c749348ef9284147be53491ee9df346f494a9374993b327496c8a0f1df14cb65dd932c9fe33bdc7f892b8a33f3e2ca24919ea5f32bf497c4ef595f63bd294acafb25f13c4e56c8ae899ef283c67b5269960649a2791cb031e4538165818e04a5b74b6c78951efa3de3c4a6b7cd6f1e253c3e96d8f0e9c3f47bc7874f11a3de3c4291bd2371c3d47d68fa9294a48f491c52f50cb8826432a87ad0f50de93cf679e86f698db1d2c6364fad86363eb2801c6bf20054fa60f986f69c4307e437c536984764da288cd1190df145ae8b586e69dbb3b74373887d205238825d9cbb327d12e0e5c18b7a9f0b4e2c8814f839f061b927a8c6f10dca17542a2831b17aa3d428d7c6e90df246bc37b842127b549d68c08fd0a6071be420c937098cf0ac46334de78df21a6420c8de6a35f1bd461586e90dca1bcc376943f0dde1bd437b8d6102e21b948248edb235d497692e8d3c9d1b1be435d84191d193e0e14e8f829abb05c48248edb20e934be37284ad055217646974d619ac21bba7b8c6f90d2e3cbc6735281a5021bd26b0cd611ee21ba437284ad1aba383c98186f303f21bda6b0c6e51ac21ba47b892750df212b47c2910b2346374437b8da909b207cc69586f49ac33dc43748d610dca0b7c6834d619ac21b9c7b88d5d0dda415408286f90a92040408186f70dd21a6470792fb1db641d297dc6f70df21a6437692fb0dea3b6c9f74d619aba1bb482a81050dd23dc47078d61234a42326b0cd5d0dda415408286f90dee1b942f38d611ee2383c37993f1200a3e7c37a508d9db64fbc37a50558dca3dc43759055236e482c37950558dd63dc43748d5d1c1e3b6c9904f718dee3dc40fc90551ee21b94376831b0dd2463c37a86f31a92423282acf71236e1bcc3748d5d1ee2041408786eb0dca42ec76d82051b8a1bd461793611d053dc637486e50df23c5c7b886f90aae415437285d90dd20aa42568d2f20ba448483d81f30de9417650288651dee41746ae89391e063c6c99788ef195a3fac78389430dca0aa47b885d90dd212b4697810302021be42ab9055152629540f986f515c641ec581930b0da224044be943f1c723bb49268d9f20de35bc5348a19140a29549958ad31a524b5c9e6532fa0aa1ba49979121173a3b6c9e8532f81aa41746ae8101020638fc82a8e0f03e61bd476d8cb7265e50cc01c8075215603b46c054338df250cc3734b9d973a1bd282ecf710df2155c37486e50dd642ec82e8f710dd21b9437590bb0df2155c82a8d45224241ec8da505d8dda0c6c36884a320ba42645f990d89a8b3dc437486e50dd61be46a28a55140a253c4328ef71c523b944778cad283e51547838f7d12fa49348378d6f160650fc5698d5d1c1e1aec87d9055273e21f43738a931272250c952932b14d24ce45718a1918e2435c9e64d459ee21ba437286eb21761be42ab90550bb2351476d81f31af630e470c8d3b09de356c6d48dd10b8a15f467e4c3994d21ba47b89055273e1b9c6ae8e0f1a8a1be43758c3922422e040fd8c5d03e6295450c894f10ca3bdc7148ee5140a1b444be8cab15c64b945698b030d7643ec06a8a931e7a361c5cd89391e3644f4926906f1ade3d9c52a894f10ca3bdc37486eb1c523b94502897d19563c6c89e924d20de35bc8df86e71fc621f437281552336345c0f781e90316050c6c58a2d25864a749528fb512863cfc5d78c529ecf4ae44a192a5279a4b0c86bcbbd21ad351682a81f30de941563728f710bb21be43748d5d1c1e1bcc34b8f17287e41542ab8d451ece040408191070dea4bec89091af22463b545d8860127823744828939aa20f1be42fb9106a5f738fc06a90472212445462e80391b0203ac8554f679aba383c37486f90d2e1bac35d8edb19cd415637286e90de650fc37c8f711e2e))) (q (ReplayFast.packedGroup 6 0x47ac881922b1cf643748728a6914e13cde7ef91af073e1bbc6b091f90dd24b943798c2b0df2286449c86f702e2482c6bd841919da4f443668cd310fa219448086e51cba3bac95c8fed244e1adc8cc897d286e38a437391ff246a3bdc78d8feb249a4aec9928a551b4238aca0a8f0b0d262b8c56985d9054a3cdc80b93af06e20dcc8f58e17152619b40ea807903da49948758d75036200e471b51ff9fda1b9472e897d1202219469e92d923fe23bc611894e99a71a4c20c91af0dca0c3c26294450882110c6698357202a19b46024fdf8dde1bdc6b08fdf266647e437c86f719921ba48d791f90df24dcc6ad86e5095a35847ef8c2b0aae1adc9e88d2f055236a484b86e926e634bc8d791f90df2356c6d486e5055217649e886d10dd637ec373814f095a1bbc6b08fdf1856155c37b822d02e21adc5de8bbb177e32ec37285d923f21be436886eb0dce053c6b086f70dde05c490586e900f207b42dd8dc91c4a3cdc63f4cbb99760c6489d8dd11d8230d4277851d1a3e481c1de8f6522524dec75a8e710072354c2228bdd2135425e84b86e926e634bc8d791f90df2356c6d486e5055217649e886d11bf61b9c25686eb1ac21bdc37781710d6e482c03c81ed0b7648546e48e251d5a4d5461784451d82147468f509799760c646e885af1d8213bc28e90971a96346a65dca9326e61ba4372943f15a64c9452a8d610dde38ac49c895110ca4ae47d48ef71e363fac9988cbb11de240471c8dfb1dc61bac8fc86f9235e4f44368897d24d633dc94e86c90d9a3c0c78291411fbe30ac57186f7215a4ebc98c4c7f807231fa6fdd1f90df21ba43728d4d235e37ec30293589bf747e437c86e90dca0c3c8d78fdf18564f443668dfa9f074b047c153738dde3f7c8fc91af0dd230ac37586f90dca3b6c9e886d10d9a308c373830f1bf54c6698c91ea9fbf1bac6b086f70dde05c48d791f90df21adc37486e50de61a5c2fb8fdf26aa4f4436686c926e6037c1208ea9200e305477f936b26ee0e346dc8ce1270a0a8c68f53738dd21bcc3729373287d338637491af0dca0b646708f6d1bb948566b086f702e201e40f692151b92039c71253738de64dcc4328ef712723c6c95c8feb249a505437491f90df246bc34b86f70dde3f7c88384250bee1bac35b9355192636d456889511ac205c4715932514aa1b949fc9049220a3eb49b48ae31dbe2a4c6fc8a192442382c43e923123fe368495d91eb246a34f49b093c91a463eac8b351eba3de47aa7efd1f90df246bc37985f70dd24f4436486cd0dca1b9c1878697220e179c35b8fdf1ebe3b7c1c690551ff63d1c5f78c2d086e341a7afc6e50de61ba46b086ef0dee05c4824943ea6e747e437c86e9235e25f42ab9372a3d73ccc91990351de9324e37c84270abe39c28fcc6f703f21ba48fc86e5287e1bca8fcc6f71ac21bbc0b891f90482324a8fcc6f723f2358437791eb1b8a1ba43728f5f217646bc35f82051db605c4379839f1dde43dc75a8fd909de3a0c7d593d9189a3d1c96682ed22394f665dd8ffb27b1313637491af0dca313460690caa3f31ba47af86f7040a3b6c37986e50dce0c3c2f391af0d7e0e7ca1384c51fbe47e487b82af07be2f3275fd31b26563afa7afcf5f0dca1ba4a1f86f2a247442c70491229ebf1bac08286f7041e083437791af0de6482c3748d610dca03547af93291dfe47ac6a48dc5198230c45c18d030bb247749e44f5f8dde358437581050dee4fe476d86f326d21b947d691af0dd21b9c2f38fdf1ebe1b9c37286eb020a3eb49ab86e89ebf3d1c61684ed1ebe1af435785d9280a149432d866125d93d5650c8f54a4bb18e48bf4f559fea3d52891ccb925a747bc77c4f55a3de48cc65c8ef89c1746bc37985f70dca12b47058f54a64b1ba437b91af264a09a413992d30df24efc35b86990c0a448c92e9180a64b4c94374906122ea2fec92e8e070dd6053c37c86e5095a1bdc34c91af0d6e175416f91ad077a039c07286ef18563b6476d81fb1c6e3b7c62e80550552349475592111bee439a76cc14f177a2eec5df8ed917aa4c7489d90e700aa4a4a703d1af0df21adc3728bf9217633925fdc6f701aa46b637b91ad17f545d637490610df21a642a286e50baa0b7c8d786f3271e17dc36686c9095a49748ba8e07255e16dc7695061a0c21ba48b991ae9dff44e42518efea64b1ba499286e6a0c307e437b520b8de2482c37c86e50baa4182611c6f7184635825fdc6f90dee46bc654ccc922364fba905c6f70dca1bc490586f70dde1ba46548bfb0de2314474f86a503f21bca905c6eb241607e43794e9f8de2151437285d50dd212b416f86f7235e3a7c8508cd70b26163c1c38ddd08ea3b6c10281f923a2300c379865d0cc6343a628c14f0dca175425686f704d20b7c5de8bbb177e0a8c76c8bd5263a314489d920319c6439c1de80e700aa37c4613838124fd32a637b826917f61b9437486f105be358406a86ef02e2365c8f58ca91dde37143798edb021e01c435291ed20fa3d44905927d0dd52fee37386e50dd21bc416f91af17f61bcc69086f90d6e353434c85490baa0c3c74f8c2b198e12b492e8e9d21be420493b93f3072a13bc36686c924a63ae2690c6f717f607e43794e9d8dca3a7466b4bfb8dca377c374520182c248027c1cf191deb46f48518ef49e87109c7a151ada35a) (q (ReplayFast.packedGroup 6 0x4ddc7fb8dff09ba3eac5eb53a59b5e1be49d28c9f0de21bcc2728edb27894e9637793a51b5e1be464f86f10d324a6c61586f51db64462985d1031a831bdc7998ef4a74b3b9437593a50dea35043778a05201625f47728daf0dee4c2c1398c9f0de24e9437a86f90a9a4ba4212903f10fa51248e58cab0dd605342e884271b52408449c8f1b1c1e41144778ca323b6493483785c71dae4b9c56986f315c62a4c34c8a53176e29a450c922b1c4e486498d91bf24c64bea985c6f31dca1bac805930b0ddd4e9664f8daf0df24e947ac91e303e61bda9d2c6f303e61bda7c1d2e9084a40fa780c6f71e023e0a772cee51b5e4e928f1c6f10a9a46446d491e29e533b6c0f98f289dcb327c3788daf0df2153437984190d321bdc35d933c993f327c37a8ee50dce1bdc06f8daf0df2402c9dd826f00da3cb46b59159172641fc37586f31936155c2f386bb05ea3a342dd8bf69ad736bc37c8d6b0d2e402c9dd806d0dee037c1378f2d0aae4e446b58daf0df21a5c80593bb00da1bdc06f826f193e1bd411e91951b5e4b546b551958dd647048d481031e62361c8ca4d6ba7761bcc6dd86eea7774eec6b5814d1dca1b9c37b80df1b5e1be4a1381412766402c37b8d6b284e36bc37c93bb0d2e09cc8e1910920114ece857832706464ecc9e054279dca4eec1c68daf0df21a5c6b58c9f0dea1b9c3329427232a3bf637c8697215e0c9c19191e9a78210945e451958dee037c6d786f9201609cc8e1919502023b6c1038dc723d24682a13c6f7193e07cc37a53bb8dee1bcc64f81f30de940260a6900900d24eea6b5c6eb1dca36bc37c86e70aae1aec6b590b70bfe180480f94269ad71bcc64f86f503e61bda96ac6f90aae3b6c85b54278dd61b9c6f183eb284d3f863798665176a40bc5e44e8d8df2155c7464fe990f61b9c71c9070993f327c7f48d410de53fa637786f71dca402c64f86e71b5e36ec985827327e540fe37c92e9084e35929f9c6f9215e0c9c37c8557215e0c8c9f9530b8dee090406f930a97d743945f5530ba32a361c08081031c7d327e77292710dcd35066d786f90d2e155c37b939923864e3a9ccd3990df12fae37b925917d62b8c6a08c9ea5d31be42a692e8a0d32bcc57a821f0c8e41a2772cee50ddd4e6634b91069dcb3b946d786f90aae4e6435b930b1db64f429dcc6f90aae42ec83d530b82aa1bdc06f900b04e64c2c08190b4a617017c37b80df1b5e1be48058273238646a49858edb27713b9637793991b5e3b9476d93d0a1c7438c94a4ee5a73236bc37592e50de636ec54986f714d2253c714927110fa51247728eb10df21adc20c90fb15a640fc52a80df201625f4139929b1fd23f84502813f12724b546558f1b1f52515496f8c7920de4cac6b78f3314323fd46b581e903de362c77e933915c535ae8058fe111de1bdc06f805f12723fa401e887d1b5e1be437584191c52253c814897d1e2a35ac6e0808724662dec4338a71220632c47b78d3d243e430a688c6f90d2e0e3481786651a223d0c5e44d3984e61be435c84191a724d3c81982ef088640029cccdaf0df2155c37786f500be1bdc8058edb03e64f1437984db0d2e42dc3759399185e40748f0918104e6300473850b78df21aec9814efd940a253c77e8cab15261be447792d5195e507ca2a8fa9249a31e48378f858dee46fc6d08ff51ade47ac7998b85285a3e1477a52d591de4b546518867216e21f29ccc0c31db6081c88a8fe52732333c1398fdaa5f74a747998fc125f54e9637c86bb0aae3b6c98153238d76116499151a18de60e345ec8665054e31da81fc6f71b5e1be434c903f234209cc76d9118a3431bdc06f805f201636bc37c903f1e5a3b6c9f7503f8dee40fc6d786f90d3215348d08273274a3b6c73151a18dee36bc37c805f01be402c79686ef18023b6c8d053a58dea36bc37b82731bce1bac061823d0df2153406f86ef274a41d47078425084e39fc5d286ef007a1bd4139826f047a017c0aa85d11aca36a42e38ed704462eaa83ac6f70dea09cc6d78f450df1300601e900b0dee037c7f4913902aa42d437a823d1b5e1be435d86eb0202040c061930b1c7e4e9492586f3182a42a4204838d180140fe6d786f90d32017c37b80df201605047f0903f0df2153476d9074a3f346bc37b91f904d21be413986e904de1b942ab8d2f20f53f7e70491eaa3f31ba437b91af1ac247e43778fdf2416037c8ce92e50de5482e76d86ef1ac247e48d786e91fbe4b943798c2b24161bdc11686f90aae1b9485d839f083205c435b8d7b27a233b434986cd19a61b9c77b8cfb1dee1ba48fc86f91ac21bdc37781711fbe46bc97286f3045a482c0b18c2b1af6106467693d10d9a334c373839f0d6e46646e980d517023bbc61181fb21f6387462e920d22ca03a47434cfb895a33ec1548da9282a358461586f702e246bc0ea807921d606c40d6906b2526364c61790f4a82b50549088ead063248146e88ec109aa14748338e509d5b1b9415484ad0bb217147569187088a462aa0ac6f71eca0eec87a4ef78dd247e437c8d610dee1bbc7ef91af25ca1bcc6158d7b083233b49e886cd19a621f43738a191c56219495c8ef712723c6c35b919912fa50547858feb249a2b8c56989011c524c9452a86e5186e39747f68eeb244e50dc6d092bb23fe48d48f7923319723c6479b85bb1526) (ReplayFast.packedGroup 6 0x45ae89d86e7098a45aa71fc6eb1c7e106486686bb21f543363758e3f1ada1e748668d6d1c7e19945da8c1915a210141538dc10cfa34649b58fc314aa1bac50293a5120238a44a78efb0da225f465584191ada1a5c36686c90dee0e348908a931b6a49c431986e710fa017ca248f8b1ab250349e78e1f20de512c9958ae3143229a47fa8b7b25b648cc8818f1914e2428c8de92951c0a32cc7188af71f9e4d748724fc39c3e1bd2866cedb216d3f867d98fe098331bac35d84190d2e1e7499e86f6976b1bac71f8d6d0cca1e7434b8bb50d76106436686c9071a30b42708c191ada1bac71f879d0d2e1aec20c933d0ded30666f68e6518c6192c60c82a117920bcc866858d0bc63f0a984c5d119aa4c242e882d70ae138fe37c86f71ada448471f8e8f040a1bd271fce3f0df24e9448086eb1c52253c77d86f71ada19948908a0515263704a1e86e710fa017c7c5919f28aa3c1c96f8bbf054e10149fb897d1ab24f3c92691411b1e2814a258ad10df21bdc6da917314aa387c9958ae31ea9363e70f86f4a5bf4e9448086eb1c52253ca1e887d233e3e2ca2a8e3f15a235b461692df1ada30b471f8665071a3b6c64252df95ca4b7c332838d0d4a17442a28cd51bda409c2d68d8ea5bf2954534887d1c86413c50289011df63c1c6e086f715264b7c7c589391f514b7e96f906f26363be47e0929d143246fa747c6eb05da2f0c5dd9271073e4d8435f90cb0dce447487d805f259e383c90d94251d1d3566332838d1ab22f641e683bd1b19387e10286f6a87b1be437b9271040a1bd27d8cc79279e35649174e3f8df207e437b4fa58d4a17442728fa49fdf35247e48bb32791329e373902910fa25f46534d6da24235b2a0fd34b00be053c0828fb9284a0ef47fe4ceb88020e1c1ca8b871ffa322c3368cea9adb1bdc3798d6d09164f92947c1f50de940d681a8d409adb1bcc6b686f3251e507c7f786ef14d22864502897d274a24045db88ef195e505c71f8fb1249a46fca1e8cab20de254471c8e2715a62a4c6de918d10fa378494f893928b2358c7fa8e1f1e662e347e091031ede43945388e8b245641a45c28d2a9d1735040f98ae2a85b28144be93a50de62edc4778caf282e50f46558a19285a3c2c48092f31fde38e47138ad31526463443e929f127248dc9ca924d28963fd499592331e22464c799910314d229c48728dbd1edd35b60f986f4a24f07cc37a4b8d96fe2e348fa518d9ab615142e8918d224e356c2a285d1231a3e1c6b69358a24f109c8934e3f8de64a3c7f786990a8a106435d933c9fdf1be48db86f2a493492426285e70a8a1afc7f793531f564f5aa0fc6f70dd64a3c379941f0d323ca68db8f28a83f1bcc8db86f89d7f41bc75f51a988da3f2c841528f8dee4a3c3774d438dce179c5fa82eb1aee33d42cd8bf10b46350c6a883fd0736407a947c6f3251e46a413986f3140a4e9448086d112fa2edc4778e39195e505ca0f943d195638fc8ed924d20de3a2c37a8ee7274a1bcc13991a90da22edc74586f51ab628144be88ef195e505ca1e8cab1c7e507c8ed924d20de254471c879d14aa2b4c549890118e6219c776945914d2468c7998a1914d2219c37a86f304e607e45028a5526561bcc5db88ef274a2404776897d1c722b4c49c90c29dcf21f494f893903f229a45698a9314323b9a744ceed253e219c43d805f26f636040c0803901163a22745cd850de531ce6398d4d1b513b9e4a88a55140a51648d1932b1e66430e5028ff514aa1bc46b18f85197229c48818f6f21ca430c53e8a7f21ba3b9c7454f85a4662e348854e3f8de609cc8d486d1176e1e745028e3f03e61bca71fc6f515c62864534897d14aa1bc456986f315264e9448088ef1c72356c65793a1282e507ca1e8cab1c7e0ef40738c3f0dce21f494f8939246e4e54926906f1bca3e146db90ee9c7f25f44778caf274a505ca1e8cab283e356c9d08e3914d21bc43798eb114aa2b4c5498901216a04140818101022e24e471f8feb1b26361c926823f20de349c373887d00be4a7c6c090e7272a04fc05591f11f092ede0a080d5170236040fd8dc69bcb1b9c02f8de115e62bd46f2922b043e08741108035176e332c0f481ef022e3f4c8644d27873e106426294450bce349c1579322987f106426294450bce4f5c99153a18832326c0a786e726a6511417a85e7203e406499151a9a3521bcc0fc86f8a35346a40fc86f2a42329fc53e85a50b3a350c15484ad24224e84721846b187d46a637786f323521bac35d93a5083243ec5348a05120238a44a78efb0da225f465586f10de63ac41398a5515a62a4c93886e710fa017c7c5919f28aa493483791c103e61bca8e0cae31432470406a901d1fc64b3c6348cb702ae2e7c49c8fa918f23e1484893ff280e362a8e0ca1915c624044a78efb1956467c7c59455249a41bc5348a5515a61bcc549922f18f24cac7c28d6f212243745498f3315c629a47e091031ede35048728d7d14e250b49198a191fe946a60f986f4987f0dc425a8c3e9dcb1bac714894f24e221f49178c791c7223bc35d841921f62814480910b196a219c15492111b8248cc50c8ff4a45f3e2c48088ef1c724a7c91753a58dde1bdc9d2826f1dca1bac80580df00da46a48e081031e62053468b913922b236bc37c8f2d193e1bc434c82411b7630543798edb1d32)))) (q (q (ReplayFast.packedGroup 6 0x47d488591ef19723ccc88190a324d231149ba8ca721c54ff637b86f5040a1be27d7c665205e0eec15086e7225e4512843d181210d2ef615393f69cbf1bcc34b8601084a155c72f4bc1840a1be2619d3c91866352410692509bab1b9c2f38c3118ea37549e44ef98dee1bd45718db51df14aa663292a89f633e2c4be8fb09c7f38fc3774bc5978a2f045de84c51f5d38fe71f93fd1ce22e445728d6d15a21b444be923b1fe630ec37b93a51c7244845028a931202315c71f93fd1ce22e4457286f51ada2b4434b879d0da248ec7f990650dee19949d28e39224228145498901205e3b6c68c902324ea29546188d4d10ce4ae48ed8b91040a1bd28edd0b723b623bca0c80692229315e373887d1bc240a402f941f1f16467c62b94191272304c477943f1fd64a7c433924d272a3b8496c906f289638245c691ef1a82440c5348b7aa3b725f46b38cab1fe2476c926906f12a23bb4a2c944b265640d469e89391ac540d6704910b23de40d2912c665244a49d25c3c6651e5e48967d582a1244939c66b68e3f24764ff47498d850de949d693a8c289d271a5c3ce840117822ef4332838d0bee0e5435b93611e8e3a4c7388401071a2f045de8f47072a3a4c23a86970cca17dc30a8b8726c2356c36686c90f3a1b4437b91210d02507c37385e726b2407c5db82f12256372c6bb843f18362f6462187049ce339c4649918108663eac15094429887144c62153fda7fa448491d8e3f0dee1be4a0f86e71bc635b476d8f7788020e345e08bbd1e8e0e54749902f0cca3ddc21c84431fa241e2a0fd1c7283d378e37c81f90ded3e5e37b81f90df148ee71f86f71ada199489086eb08da0e4c91d86d10d2e10647e586bb1f2e378c7668c9b0dce0bcc967805f210639641de80e7244a0a847978e831f423dc291dc6f71c7e1bac37c84011ada48ec10286f49c7f1bdc9d28e391ada44845028a93120238fc7c886d112fa31545dd8fa51c8629546f68ae5224e3f8402f814f2832413c49c88ef287e31846578867282e3fac9268edd0d2e1bdc332838d205e3ecc5e48425229244e4a128d810206492c8354edd94d23b727f0d1271ada1bdc71f8f9118aa1a5c3688665071a448437385e7205e0bac7d98bc9084a3f84a0c913b17ca35445f48ec89fc328147c886d112fa4e9443d8f8b289235b41c68697224e31543738fe128a224048cf91db249a41bc4a88ad10dee38fc6f68ae51f4a29545dd8e431786348c9778e3922422a4c477943f245e219c63c927b2656442c8b48cb91e66440c73d8d6d18aa3e4471f86f71bda081437a4e7b9cf643945348a70a24f1bdc6b68e3f1f2231546f691270ded37b634b86d1224217dc35b936126aa415c373805f029e5064827942527322f641509180a09f0e348908681020a50948a450579f664d6262acf910da21b343648e3f0dee35b48908c5520ae1bd4827941900ca01a488a504f940a3e44368897d274a24048908d6d0dee38fc62a86c90d9a415c8278ded289a32ac4a88405054e2efc5728ad11b821a5c332838d1c722a4c477943f17b20f34657886722720ef41dd83b7282e3fc47768d811792476c5c7945900be44ec213906f28961b9c43d85e725460bc47c38d51203249ec52a90e1193638248fa8e57020a47aa6f6c405054e2efc8668739020237b4a0c92cf22d537b6332838d17b20f3489c83bd1b02492c6e3504fa24235b437b8e3f1f221b4436486cd18aa415c5728ad11b8225f434b879d0cca0e349d28e39140a2a4c4808c2d209e13849bb8ded1cca19f433c85ff0c02318c98482a9054229544338bc925723fc46b38cab19fe0bcc17891db0dce21f499d924d2052017ca2c906f283224e4a25932b11de4b647ef50578d2e19941c685f70d6e4d8482b936b26aa0a9c2028d5900be44ec37385e726b2490493951e39eb2478a62acd6d1f2238fc37b90b503e61bd276ec97d1ace32ac837931b1dda1b9c43e8edd2052325c49c932b25b23f048858c54a16b1a5c36886f70cca0e3489085f70d6e4d845e59355054e10146ac805f22762edc37383cd0bce4d641de82f1216a326c80c4f919c7e1bdc6b6912115261be47c88bbb1786448c37c81f90ded448e5688fa51c8629547ea86f514d2448c37b86f91faa1bd46da8ae31c864e9471c8a051202432c4be820d041e371ca0c88ef287e32bc43394171fe2359c7768cab246e493475f89392729448e891876f1a922ea45d9902f1a69448e9d28901289a2a4c6b68fa514aa448437b86f9020a3f5437a8a691b6a2b8c9778e39140a25f4655912301aa471ca0c90b510f644ec64d8f8b233e3e348ed8867249a3bac5da4ba9a17a2ea2891ca051202513465586f71c7223bca1f8caf10ce505c7f88eed23b62e3c5dad4591d7d2ea65d493c89f233e446b686f70cca0e347ea86f5176a3b6c6424bb59f2238fc89086f70df204147ea86f522e629546b693611b6a2b8c56893a512022ed4a2689510cca28145498c2d1ff60a9c9fb8d5912fa017c89d8cab0dce21ec2f392a31f16467c8ed924d20de448c06a90b5193640649eb82f11f55448e37b8e39140a2404477943f245e4a7c4338c9724f6512c99591229f231be40fc86f6a60b0a9c9824cff99fe3e448b04bb5a2421bdc37c8105219a3f5437a86bf1db64df281bc5d1206d43363328c2d1ff60a9c9fb8d5900be) (q (ReplayFast.packedGroup 6 0x1be46718c991a920ca461790b9217a36b46668f951bae2f8c7fc840705e23d1c6168c2909da367426b85751d8a357c60e8eb6a88b37546e25441a7f61bdc0ef8141006651042f38c2f217236b4a228dd6a88337140268c752882330aa22c2f12791507e37b91bb283e4aaa801c6f523fa0ee425e93d70942104c801944505ea432c954928508d611c4276866d0d96514c38251bb9f9249c437a54058cca50127e4cfc90df2081437b4fc98dce1bdc7e492ab283f1bd46f393a51a921be467191c7193209a4a0f93611cee46ec84e84831a9212841dc866527da2ecc8c5938d260a3fbc288851f0a3242f482f8f471b6613b475b859f230d3fbe5d98ba8a5530ee437a8413097249749544eef807242e2955c6f70df207e43794fc999c61bdc37c82690dea4e946f386eb1f92104c9558eef1fdd4aae37b86f903f21bca831c2dd0b2a418a75ec6f70df2081437c86f10dee1bd40fc9172a5531bd41cf92a8a0bf30b47fd905e9ddf1bac25c86f5073e1afc37781711dde3b6c75e92ab1d65379e6f386f6a883510404a4c9792a22404477922f253e325a81bd0370de13ea64a889391f513eee7dd86f0a3070e1c8c14de79bce295437886f904d225f46718a93274a240471c93c317821bd457186ef1c5634143798ad10cca29a476d820d041e50146e3941911de50fc6578867282e3fc46b38eed246e493463d907126c209a47d7810524ba3a0c8668c310ab20b44835923d26521b9a838c95128b2450483883bd20d63edc6db86e710f63ddc9518e431df141c64be93a512021bcca1f88671ace38e44778caf282e3fc47769237249a31ec8a08dc70cca50146da8ad10df2041454993291b1a1b9c43d893917b241c47bb82a719ee4a8c6918c9d25a53be698d927b1df233dc9534d0583f21be2747c51f17b14f0e37793c303f21be29e1c6f927861bcc33286f91db60834a028e8ea787081437a4e8f8dd649741348ce31d1e49c486686e718b24f0c6824de79bce1be48b993350de9379e0fc86f899c7338c6f391e30dee2fb46f3842127c9379e37b86f917da338c6f3918f0df23e5c947518f8de63d646d48d49231e1bd26f3c6f91bce38fc0fc86f89c7f338c37886f309ca1a9413485d11c7e19942a28ed09f2f338c7cb4de797da338c3758de70de63d6496885071b523d8476d90fea5a3338c3788de717da174437986a50dd61284968838d0cca4c341539027258e30b26f3c1f90df12fb64be8ce314a61bc471f8a0515264e944808e270a8a1bbc50c8bed1bce43cc37b4de78df24fcc9748de70dee373434c86e710fa383c21386eb12a251343798ad3243240a402f94491f1641ec6f0814f1956498ca1d8867208a24e4785924d11de32949988ff526563e1466891692326487c79991031e4a2faa879d0f319c61bc483b826917da38fc2e88a53231a31b4373941f285a366a879cce30de241dc71f86eb1db643ca83bcbed19c63e5e3788f9722e52fb637b8ce317da1bd437c81f323c52fb637b82050de93ede15384051f6e4c128f1d1e30de53b467688bed283e1b9a671c6f719c641dc685842127b5338e83b8d0b19c6483c37b81f90de5338e37a82050ded342e6858e3f19c63b6c9e84ce38dee338c71f90771a1609a463681f90de531b67d78cf299c7342c83b8e3f0dd6106466e81f90de5342e37b90771a1638fc37a8ce318da42bc89d941903e638fc3a586f51dfa1bca685cce301aa050463686f520ee155c71f86e700be053c6858e0f1e89338e71f8ce30dea388c77e81f30de53bf61c6866503e63bf2711c2050de9338e67181f30de9338e37a8c6d0dce338c502897d274a24044778caf1c72500c7118cab25e621f494f9237249a41bc49c9395289640a471f86f31d1a50fc4a888671ac64b6471f86f3140a38248fa91ef15a22b9454986ef1432378481a8a551f4a498c815921f1a8229a492350359c1247d48f78f331f0a40d465c909f22062e148e4925899c7053c02f9077188e155c71f8269020a36dca0f8ce3228a3ee4a1283bd01ce41ac0fa8cc1186a1bcc9d8838d0cca3ebc898912f260a46048169149234230b430084e117c2399471d8651230d31b637a90770aae38fc37584191e8941de37b907718da2f0437c928728aa38fc3798d492376471c373902f25fd46ee9b08d49213a39dc5d983b90942199485e91bb17524c3c6fe8e3b1ed245448c383d719b14a1e37a8bc10ded37f65d9930f094246ec1ed849e98db38fca2a8c6d1bfa1bac20993e50ded37f637586bf082637f41cf8e6d1f9212e496386f326c239dc6a48f611b524f2484e928721fa3e64220843d0b9a432c6b484e10cb645c2969c6f716fe2dec9694c6d8df21bd410286f6a8ab1be437b81f928a94ff67c28a70a8ab1bbc37c86f704d251549fe941901aa01a463653fd8de64ff437b8db515a22a4c8b98a5511de4e94480943f10ce3bb46578e39280625f475f893927293afe9d28901140a23bc71c943f10ce25f46b38cab195e500c7f88eed246e49348378bc115c64cac5348d6f1d7e3be453e8a7f21ba169c9318b7b14323fd2a2ad3fd24e21b9c37c9455203a0354636545592fa4e9448093fd24e221f48cf8f8b28aa493450286f9129e1bac71486e700be09a47d8944b1df632ac83790290de636d45688e3f152623bca1f8e3922e6219c65a8a551c12) (ReplayFast.packedGroup 6 0x407c9894f3b99c61bbc79d86f318562b8c8cf86f702e208b40b191cf15a625f49d2890124a223bc6578e3928064d6c92686eb1c5646eca278a9327e621f46f08c972456450492d8ce3233e1bbc3758f3b0de625f4928913b15a6490c9f993a5120223bc71c887d192e1bdc0b8822d02c624e44a8929f1ac6053c02f81df1db624049e8912124f6286491a525ba616286495d527b90fa40a44be8d3d24f6259492d88670312022c042904d0222439a639ca191fe94fce37b897d233e4944377913b1e761bcc56989392376155c6718c2b15c605c41168163239e4e9448088ef195e38e4a01935b249a25446ad8e2b289e2a4c62393f318e6463481786cd10ce2954707928b14d23bb450c922128b24aec81e930b25b648d47008d40a48746ec2ab8ce318562b8c37b8171045a058c8e793a5120223bc6578e3928064d6c92689511ab638aca278a930dce21ec64b9141188e4fcc639918d205e1b344338a5514d2286495d903d25b6383c9458d412486440c5df938aa48729a496d8d412616440c91a8fc124f629f453f81c924854a2e5798af5251637cc3228c87080a0a9ca0e4e0f8bce155c28a850b0a2e421419185c49e771bac37b8f3b029e017c89d91bb0bee49441c6869727324f44707842722425094894866526c237b49128d011795431e01690c721713cee8dd86e722764e642138dc7a6c24d6289dd1bb0dea30ac379913b08321a5c76d86bb19cd44ee67186ef0dea30ac37986f724a246ec375913b27523b6c1038dc71e763bbc0a78fe5284a3a3a79dc6f70dea338c89d93a9040e371c76d86eb24a230ac379838d23761a5c3738665188e40bc79d93c522c64ddc26d85150a3e46045ec8ce7227212a46108d81077a4c14a2391831a3a337c616836118813a3e74793c497732ee45e4530b94d22dfc5bd91ef261544ee37b91210dd6338c37786f518561bcc8dd8697047605c42ab913b00be3bbc0a78d111bc23b6c10391151fb63f9402a90e71d0202ac73a4d118dee46ec2ab91210dea30ac3798edb1e8a1094688513ba3761b9c2ab91210dea30ac37986f71db63d142128d10a88f197420383cca4a34944890944700be44ec37390af2375511e3778ce3233e050437b823324a244843a5944701aa4ba4132826302e232fc76d92971856397a94bc6f724a244843a592969cbf46ec72f8d10a52f3b6c9e886f4997f00cc0ef86f3197e4a5c5c4804f1d3602e404a544799c61bdc377817124a2098c13291bb0e96448406a8233006605048cf81df0dce511c65f86971db63a3437591c51c1e39ba65fc6f302c64a5c65f80bf01e203ec5d392cb2085494637b8ce32376494434b86ef02e24fe479490490dea50d467191bb00be3b6c70c86e71892415e9e284db0a2a1a5c1c69057239a4f14623916328523fec28f92412839494637b80d519c600cc8cf81df23761bcc377817127f23ca45c0929703f649440c693bd21514ba637b8ce323761a642a692e90dde3b6c9af8f130dd62edc8909125248a33e470791c51aca1b9a5dbcce323761bbc974935f1e261bac37b8171176e41248b986f4a86b1bdc8dd943528324b9437552e9a376153434c86f325d230ac8db86f51e5244847c152e98de64ba43734f298dee3ca45db86eaa6bf1bdc134935ea33f467c8dd93031f161bd461586f1205e464498053178dee4ea41c68699077a0edc98b842705ae081c81693eaa6bf1bdc06a935e9e5717dc6ad838d0de2153434c8f59205e17447958c471fae450c33284e51b524adc7fd86350c660abc9758ebb25793e2e8cf86f1231a46ea981c6f323761bc461586f5231a467aa15d42b18514c5e1dd9316a33f1bc467186ef0dce017c8dd854d0d32467c981814f1f16441c37a90451d4646ec1dd83b726030e3437886991eb24c02822c6f7208a3572751c6f10a9a3d647518d190bfe2e1a883cf8b22e61bc27c5cf8b0dce4c0c0a7919f0de2017c8dd869918564ba437a91071b9a109c8909129236317dc378854d26c248947514f8b9f1646c48b986f09f174a3437a5303a33e1bc48dd854d0dd61aec98191bb1f161bac35d86f10a9a1a6437b8419267a45cc3784f8b9b2e1bd2981cedb2605467e9d28e390de2389c67186ef120221f48cf8f8b0dce46ec2a6869914a625f4a2786f315a630ac97486f515c623bc94f9237249a3c846f08939272a4504702906314d24c6c5498901253e38e47c59395233e48dc92686f11c4e294c6a091031f8228646d050638de2418c848513794d21b9c0a78ae30dee37946a08a1922064aec89b4e058de607e437b4f218de246ec3798c2b0dd61bdc37a86b70a9a1a6420c933c9e27153434c86f708324b946ae86f4a5d3017c8dd86990dee30ac37a92e92242506479486ea9d470e3437886650ba213949828ea29e831bdc7a08f131e424be470294211e4e38c2a1ac6f704d21bdc06a935ea5d3017c37b92e923763b6ca1a52e98dd6471c0a792e9208b383c82251bb8df21bdc10286f92376041437a8de719c63af47e486f7255635249fd941f288251146ea86f903f23b6c7e485e7274a379c1dc84bd27ae338c64c84a11a920ca46e28c2f2172199485e8dad19124b846eb8be31cfa0bc46ab8c2ca88b1be437b81f91db6507c6f38ebd0dea4aac6a491bb020a4feca228fc9274a379c1dc86f51916179c8fe84bd27ae))) (q (q (ReplayFast.packedGroup 6 0x1b4a0c8f2f1ab625f448088ef195e38e4a01935b249a51444a886e710f64a7c64b9141234225f4375913b0dee09bc036941911de32bc9d289011c72500ca28935b249a21ec64b9141253e1b9c37785571e5e356c4a88cef0de62b4c6648cef0de61b9c37586f71e5e356c8d5902f189240bc89d81db01ca039c2f38cc51c6e30c40268ce519d2039c89d80e5198a1adc2ab806d19ce4d548c08c3519ea50048354c49a3e61bc2664cd81199207e449c93bf1ac616e48178c49243a50aa624c6f7227605f41378d87047e08e40fe81f91b26312489c822d273a33246158ae31c56076c3788a5502c64eb453491cf2636286495d903d210a374c8638cc49ba7374c378913b03b601b48128ce926fe063c04490a8a10b40bc2ab93bf0d921adc6ad8ce71926421428e851f0a2a347c9458e69197a3c028d0ca05205e47cc3788a55265629a46b78fb71b0244e40a2813f1272358c8d08d851b1640bc5c88dc719e63ecc85a4d8b9b0e2b8c5698239047e28649d68ff51f0a29c40fc8f6ea3431bcc34b85f71b8e109c8d04f6f9f824b0478c8f011ede362c8348c911de13ede6ad902f23e61bc42f386b70aae0ef47db80e501ce44ec0368cc51c6e30c40818e9127ce4d627dbc6f31b8e19947d98fb7272d47ce8f9942a9c6f039c71b51ab83f21bda677d13b03b61b9c3778f2f0d6e1bac37b826f00da50649d286970bee0e349aa8cef235636346e3866526fa3cac5ec84272256324c8c482a718ee340c0d78ec2a3571bac79786ef19de17dc34b913b0dce1adc2ab86f704de01b4a0c93a5077a039c0728d9d1b8e19947958c31084e44ac7d98c931f6e331483591ab049a50a2677c69722761bdc137806d28324e946779047077a4ea47515047a2761bdc13786b70bee1a5c9aa86e70bce05f42ab806d1b2e411c91f938f1eea16ec36486cd0c3e395472453a980da1bdc07383bd27521adc2fb93550dce179c2ab928d198a081c9c7906b0b761b247488d0d19e216046a886210c46306c5f88d331b492e465c88e9319e53cbe37b86ef0dea3cbc37591911c061bd498b85d122761bdc13793a900da506433284e518d64f1489d817d0dea09bc1de80e7190207cc7514e0383e61bca640ccc5268d4c5e89d81ed0dee09bc0be93a900da50646778eef1c4a1bcc98b8ea2a3233cbc37b86e70dea46440f986f2a78b36149e25191a05e1bdc37a81f30cca0e348c88c809dd33c647748e031e812e2e43d86e712a248cc5c58d709e5f1bd4375913b0dee09bc37886ef02fa08ec9d48f2f1ffe4d1c0d68cc520d63cf461793c49e5f44ec37b826f00da506437886f527521b9c8178f2f0dee07cc37a4f2f8de64f1479785bb1c4640bc2ab86f50d2e0e3433293931b0a109c8f44f2f8de650fc373902f0bce1bd410386f30cca0e3434b906b1e5e30c45dc53c58de61a5c89d86f704de01b4a0c8d8122723b6c9e291a109b64602797c6e70de644ec0ec806d077a039c8358cc51862013464a8f2f24ea3abc686937722de35428f4c6f30d2e47a289dd13b1e8a46ec6d886f7227646ec21093e49b63483c3794f458dee46ec89d86f508421b442ab8f44a2771bdc89d820d237636c437584191e76338c8cf92510dde44ec93886e70d6e38a43798cdd0d9249742fb86970dee3bbc02f839f0aae32641348c591b8a30c463a8d0d1a6e45e488e84b51a2a4324a1283bd21da37ac32e8cdf1a8e33d45d18fc69c5307e437b4db199c6467c37b913b0dde36c47778db71b8936c689d86f71b6238a48dd92511e761bcc2fb86f7233e1bbc89d86e720ae40349bb8ce30d2e3dd42f381050d6e4e946ad8557193230c40328c751a1a33d46bb85812712407c7d58c290c3e18746a88d4305620fec5f891d69b63083471491bb24a23cec37986f70dde44ec82b900d0d2e338c64c8db1020a09a48358fdd00d2363428f8d1e9fbb1bdc6e2913a990332047ee4d438dce31242f385f70d2e1adc6ad855727ae350c5fa9281095e1b2417584ef1a3e406c84350578dce1bdc82b91bb0de61b9c6188dc6a0af083437b906b23761bcc2fb86f704d2338c0b88e851c32312482b4e29a27607e437b4f3ba2764a3437a513b99c61bbc89d8f3b25ca1bcc615919f0dee05c41168163239e4e948dd84191c524944715890111de32bc71c940325e625f4a278a9314323c2c89e8ce30dde38ac8dd944f274a44ec79d92e50de630ac50c8f0b24a2356c989805f2052155c5718ad30dee05c448088ef195e38e4a0192f312fa2a4c0a789391fd6493469c887d1bca4a7c9ca92bb261648d496c886721764ee42ec8da9224248148dd913b1526338c3778e2b1e764b9456986f318562b8c9d28a19289e3c2c4be890124a223bc6578e3928064bcc6ad93130dee24e47f5924d029e05c469c8de510fa4a7c9ca902925764c2c91a92d910ce4ee43669121188e29a411686b91eca3b6c9088bf91e1e295489b5205a40a43d462585c51b5a3b5c6b9940b010e413289ec94f227a3dfc926887d27e64a7c9178c7916fe48d469e89391ac52dfe5348ae325ca2b4c37984190dee4c2c5bf922b23de2dec86e8f33220646f47ae8f2328423bcc97c8fcf21ca29c49198a551db64c8269cc55725ca1bcc61f8d27077a0eec69c8d92a7e738a49178c7914324aea989d1bb0aae1ae420c86e7098a179c17a8bc526a6) (ReplayFast.packedGroup 6 0x45cc3785249a7d21be437b81f9274a365c37393db249244ec03693e90df24e946cb86e727aa1bdc13792231b1a1bcc1c692710dde081471a93db05ea131435f839f02fa07640d78dd903a2179c801935303ca34b46c081191fa6325411c8edb2522305487b8c2f17a2486c7285249a4921bc2911c6f327b64e9437384c51b2e0ef491193d70dce131435f85e726a6407c6338fa6a7d344ec37b86ef02fa4f6c137841927d24cb48188edb216e46dc5c093211b3942de9ed86f7227609bc3778edb0aae05f437990b7274e36f4378532da7d21bdc99681f90dee4fa4996855727b610646cb86bf187e1a6499e4c3f8dee1bbc9f4932d227609bc0be8c3f1b0e08fc11c93a51b2e364c4778caf282e2404979941326e22b8c6ad806d0aae4f6c20c86bf14d20e7c3788a55268e3ac49728ba1036206b4569897d1826286492692211a4e21f494f8e391b4235bc7778a051fea4dec4a790fb1b8240a491983bb14e243d485f9165127204fc9d68f6ea0534f6c6cb86bf274a106489d86f704de1bbc9f48c3f02fa1bc45d09347035a01b42ab932d1b26349c9bd90fb03623bbc53488ef195e505c609937112024bcca09897d249a488452a8a1910fa38e46d08d6f25ca2b4c57190291dca29c46be8c65193645948bd92929afb29a46be8e431e01367664086f0a6f701b40a7937b22f63602777c6f71dde4a4a693cd2724e130fe9f4932d0dde44ec37b826f0aae4f6c20c8d970d7e05f407380e519021bc434c933ca65b44ec37b826f0dde155c9ed8d9702fa1bcc2fb90b7274e45cc37853e9a7d24f6c9d28d970dce49c489d86f704de1bbc2ab817d265a4f6c9d28d9724e2155c1de8c3ea65b364c69353e98dce4fa49ed8d97265a155c35f86f30bee367461693a522761bdc137806d0aae4f6c3798d970bee42dc93884c527ae356c1dc83bd274234b29f4d3db0aae4fa43798edb251a42da5e2c6bb08320bd45e2537183e61bda6cbc6f70dea07cc37a93db0de6365c37c8edb0832155c35d93709c732404477929f12fa32bc71c940312724e529edd3a50dee4f6c375933f238e1bbc8db944128323cbc89d826f01aa05f49a186f3204a1b9c08286f11e6a1bcc3528d4926c20ca42a285d11f4a30cc6d48f611f9a3e6470c92791af1409689d817d020a0504137806d01aa04ec0a88149035e409490781e51bb2370aa20d4191e5e4e9499f93db236e1bcc6a4913b0dee1bac082814104de01b406a813b1936471c3738edb28821bc427286f30de21a941dc909327ae15147505441a36e1bcca2086e6a67f50649ed86f7267e1bc40fc9172a67f44ec37b86ef02fa4cfc9d28f2f077250649ed81d9242e508c37986e71a920e3425e93d706524d2c3328fef185a3b6c642533f9e5e506499f93daa8334f6c94686f4a7b73cbc37b86f908424f6a797c6f71e5e1be410286f514d2506437881f922e550664be86eb22761bdc137806d283223bc65793a5120238e4a01945126b6493479786f91c42482443d8c9722824a7c49c86e71b0205140828d8d0dde081457186f51c6a05f47c08951242e06bc81286f315a207941c68dd921a63f4c11c8c151d0a3b6c68f8227140a45cca1f94391eee0a9c52a88671fd24a8c6918e4323464cac704910b18fa3f0450c8a71248e3ba26eccdd90df1388679786f70df2388410286f517a629a437b80e501ce4e941de86eb22763cbc37c86ef040a2b8c37a817d04de01b44be8901283223bc6578e3928064d6c92694511902485c373887b0de62b448b9929f192e0e34332943f1b6a29548a0930510ce2e2c3798665071a44ec37b826f00da039c0728cdb02fa45cc64086e70bce07641de81051db637147bb8c85009a3a447578d0d22de35442da8d771b463a546a78e96971728148d1932b14323fd45c58cb914e23c6478e926928424dd494a91bd258229f453f8e430b3a322a710ce210ded353e6a78e2e9917322c3378cea9e5f3cbc4be93a512021bac89d86f704de01b4a0c88ef195e38e4a01935b249a51444a886ef234224e495f8a0520de478c7dc911b27321bcc5698d8515c6389c37b86ef227605f413791e31e5e1bac8d0806d1f72446c9cc86f31b0e08fc11c8dc91b0a2b8c5698d81027e05144be93a5120250644778caf1c72500c9ad924d28a24afc502906f1272053c6ad8fa912a24d1c64093ad14d206b4617917b1d1247cca1b8d6314aa28649958c7326364ff2713c6f114a6389c84a8d5b205e47ca84ac87d212a378494f8c97245628646b1944b26563fd47888f8523263c6477a92c114d229c29fed3fd1edd478e95f86eb23421bbc89d86f700da37240be826f01ce32048f181f91e5e1bac89d86f704de01b4a0c83bd0dde05f48d08dc901ce320437885570d32053c35b8d5b1db64efa95fc6ef227646840f686f70dd601b46e4817d1e5e09bc95f8eef1c4a336c3788ca90dde44ec8d081ed00da1bdc3758dc904de05f47778e250de2389c34c92bf14d2294c66d8e2b03b624e40a78f2f0aae4e94a0c897d120223bc6578e3928064d6c926945112a20ef47db921922e64c5c43e90951bc242441168ae3253e325c6b19141263646c45698a19257640f47808a71246648d493d92011a794efe37893bf26aa324c2dd85b9284a48747fe8c291f3240da8d8cf592361468689d86f70dde05f49d286eb04de)) (q (ReplayFast.packedGroup 5 0x4e1e37693871c9642243745387a70e1bcc72591f906620cbc72386e8a70f1bdc374938727c9391e72393c6a3f3391c8fc50899c8e4222725ce471c954e1e9c38e479c8e1ba2844d3e921121be29f4d3e91e2d47e62ab86f89c8f391c78bc6ef1e2e47e43764f179e2e1bdc6ef81f90de5377e3728ddf0dca3c5c37b8e1b04d23b6c1339409083e107484c4e1b877247e476d86e506363c5c70d86e72862358437b8d97041a4ad276dcedb23f21bb276dcedb235e1dbc8db8d490dca128c16c91af0bb247745d44edb9db62efc8db4edba3f21bb28dbcf17236e1bca5dfcbbf07723b6c37284a321f13b6e76d8c2d0dee3c5c0fc9405235d4ad60d792b49e2f47e437c8f170dc92efe5df86651779391e72393e91ee61baa723c6f703f2391c37393e90dda1bcc896841d083e10847ea86f5205e4f22896d3e90dda391c37384bd065244b2a04d4090dd9391e72381f90de5391e9f486ed0772391c378854509ca46cc2c792611eb24c1c9f486ed1cee174497b900b1b6e39b46a49361176636a484e8f991f763d1c1ca92a107fa3c3433684750e0936de10286f49c8f391c6db86ef203a37125d9cd492791391e9f486ed07724bdc2508e47083a107c0fc86ed0de62ecc9e482050de94bde97b81f90de54bde97b86f10a8a174497193e90dda402c25f84b30efe35249b08e77260e3d647d284e50d4a42749e48da91b2a38547cc859125923354336865b072a0fec5e393f6a5ef4bdc0fc86f2a5ef4fa437692f708fe4b8c3778db727da40746e253ed8dda35249b0909d1cee12cc3bf93ed1fde19941539151261e3d1c27683db07ae101c76d8631184a14d42cc8c82a5ef4fa4376877f25c61bbc9b08d49213a4bdc6db901d1b894bde3768bb325ed4b8e10286f4a8631bb4a1892e30a124bf26cbc20f0ded39b63678e6ca7d34fa46cb86f727b649743798d5b03f21be26add3e927b6365c92e86f30dee356c0fc93db08321bbc89d8bc50dce07b49f493a522fe365c37b817d04de01b41de80e701ca3204378869927de3f2c30b90c11bde326c25c8dad2192502c78a4d5ba74a365c6ad93db08321bbc89d8bc50dce07b49f4925d0de6100435f839f0dee05f4137806d1b26361462793db08322f149f48d970d7e0e7c89d86f704de01b495986e71b2e44ec37b86ef02fa4f6c1379347174206b49bd52b38de21a6495991a8989f313c78a82f31b5a43d41dd83fa978b4fa49ed8d9724ba1bcc37b8bc503f21be29f4d3e90df249c49d381f90ded4e9e89d86f704de1bbc0be93a70de245cc6cb5271a7d21be46cb913b0dee1bbc0be826f0dce49c492480d5268646dc8ac86f3204a) (ReplayFast.packedGroup 0 0x9c393e90dd1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088060000000a0000000000000000008004000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088060000000a0000000000000000008004000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088060000000a0000000000000000008004000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 99, 173, 175, 205, 206, 215, 219, 234] 0x400088060000000a0000000000000000008004000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
