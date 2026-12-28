import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762dc598a3)) (.fork (leaf 0xf21642b849) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19e3346584b)) (.fork (leaf 0xf61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4e891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1941a825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x116a2b)) (.fork (leaf 0x16a2644a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7506a)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c69857)) (.fork (leaf 0x20220430841) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf617c2d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e478881)) (.fork (leaf 0x15629451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3345686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394718a5)) (.fork (leaf 0x115195) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32835) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x17a2ec4e89b)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xf21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e43a869) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2c45682d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d86d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec5a8b3)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11318d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f899) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea19431845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023846e8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xde19c23827) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee35c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc568a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1b617c2d81b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1d432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c52865)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233448851)) (.fork (leaf 0xf21d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2844f89b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc578a7)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d44a835)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1422744c821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc39833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12222408809)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e324638c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457891) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6604c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744d895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c63857)) (.fork (leaf 0x2022043f841) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10f18d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1141bd)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac4682d) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2102202402803004)) (.fork (leaf 0x1161a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xee19c31847) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1422744a81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x14622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023e440879)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc53837)) (.fork (leaf 0xf617c2d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x14224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3446784f)) (.fork (leaf 0xe21bc35867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec3985b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1151c7)) (.fork (leaf 0xe21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235464859)) (.fork (leaf 0x19626c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f636c5d89b)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2e45a835)) (.fork (leaf 0xf21642a819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1822844f821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1b434865) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e434859) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1762cc5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5b036)) (.fork (leaf 0x1ca29451825) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c631c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe16c2b853)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce19431823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1b435865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca19431825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239454869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10d1d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c45688d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c434851) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56891) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4e01c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x114a27)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1101d9)) (.fork (leaf 0x19a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17a2ec568ab)) (leaf 0x1161b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf61742d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x340380600a113826048020) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239471865)) (.fork (leaf 0x10f195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1722a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c31847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13a26c4681d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043c841) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19416825)) (.fork (leaf 0x1622b45588d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da394668c5)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x10e1bd)) (.fork (leaf 0x1c61ac33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2f4568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b899)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x79072)) (.fork (leaf 0x1111a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2844e895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12622c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0x10216d) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc678af)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe15c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842f859) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234466851)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xe21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0x15626c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1161b3)) (.fork (leaf 0x1b21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b435865) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c48821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43a859) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2c45682d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2b84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803)) (.fork (leaf 0x10d1a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa33462845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x17626c4581b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a83d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2ac5382f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1942a835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b234464889)) (.fork (leaf 0xe21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11518d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43582d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1c22844f899) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1ee1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa25449815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c436831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c4578ad) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf616c2981b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18e31461883)) (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10218428821) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x15a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x3603c0600b11582a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2d452835)) (.fork (leaf 0xf61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219422825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45682d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b859)) (.fork (leaf 0x11e23445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c457831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0xee1a433863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043e841) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x110197) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc59833)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11218d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1161bd)) (.fork (leaf 0x10a163) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45582d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f22e45b899)) (.fork (leaf 0xba1542681d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a31461845)) (.fork (leaf 0xce18c23827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63897)) (.fork (leaf 0x18622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x10e1dd)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x85)) (.fork (leaf 0x1c62ac51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432845) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee19c2b847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842c851) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da394568a5)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2d452835)) (.fork (leaf 0xf617c2e85b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xea1a432845) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e434839) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2b45282d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1111e3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234467851)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x18620c21803)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23646b859)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc54831) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2744d895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x1de2bc5582f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac32863) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d236464889)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x110a1f)) (.fork (leaf 0x1822844f891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xc217c2d857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4f01e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43d875) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x1121a1) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394718c5)) (.fork (leaf 0x111195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1a233464851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x19222424809)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0x12781e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14227c4e89b)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ba1742d84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13a2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x72064)) (.fork (leaf 0x1ca2b452825) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4b857)) (.fork (leaf 0x20220438861) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1161f7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d6a17dcf9d0aea3e7a174cb39122a3004489412b9f5a04ac7d742e185c22cba173cb2f0c320b7a172c80f101a03f216cc98505b10b8e42d8bf910c10b863788bdf0de50b7e59788970d2a1bc216ec80b101203f216dc5a70b522cdc43982b78ed60ada16cc98301f906de0db8b3285ab25244a58b4e85630ac459c42cd96621e7c5f5879c85872bb45788b4e85832cec49e8c0112750ab654c8aa1055a2cfa15fc8d115ba29d215dcbe7057503ae0758b3c85772ce439880fd11f6231448a42b989a22e9c26942b7900a217a15ac98701f90ace1ae8b3a823b047439f8b3e856323ec4618914855b11bc28242ab9676040414f88dd12850aa659f84af096e019426e80fe854f2ccc0978533028d0a2e18f828a854b2cd457a882c85470fdc1f980fe85430a845a681dd037a1ef2150c1c103c61ef20d8c1b116650a7e4a6894702010a5636f8b2c8527273c14940eb81d626bc149c9d302010a463718b2c85170c5c07d4289972e2072075cb3d135603ac4d7428787320e5c07d428586c60da407f42839f9a3f720adc15b1c510a060ad8e2684ef056c712427582b6388a138c15b1c4102f605e8d3c84b302f469d424b817a34e211ec0bd1a6d08a605e8d34826704cc6974227826634b2111c1331a5508560998d28842704cc693413d827a3442108c13d1a1d083e09e8d0c841704f46854209827a34220dcc171195d06b60b88cac835305c465541a782e232a20d1c0bb191905860b08c7c8343058463d416582ca31ba0bdc16518d904fe62f817b027e31420cdc17b1899066659588e2832f0b5446b8b3e832b2b8c328881c83272ccc3e28bd30f8506061d080fa82ef2cec298816f85ee0d520b4c70f0e222d3a0adce1d0002387a0a3c1ad1665051659c833d006a0d120a0cc85190e0276329809d1679029633b80a5166904f668281091a0d04ce6918d25026304c43a78133166904c60988b328277344c5bf8d14827334fc6a0813782b605a4598876f166502f6698810f1a65002e0058cdf19dd002e0c080bd02e232c40a18ca302de324c0b08c83027604e409e8141028a04dc0058fdb1fb2304a005c00b184104de09b8c2e828b051461c41418282311a09ec13d18ad04e609c8c668277051c63a40bd82e2050c05d816102ca33146638cb5195e327c6508c97191e31f46378177027e04ec6278c51189630fc05e8c3c82ef317c0bb8c5a8303336c664417b82f630ec0818c3c82f704ec61f41778dda2cba0b8cca50216329a0a1c0bb02de324205dc17102ee050c09f813b18c2318c62d8c4f18a2312c61f80bb187905de0b28c7082e3058463f416f82de05940a38c7282df0584640416598d2000c635416198ee041463c41478272050c6324139827a04e462a413d828204f46224141828a050461b4145828a051c7ec8fd71821051e0058c1e828b04dc6164143827204fc6294139827a04e4621413d828204f461a41418282050c7eb8fd5181d050e0058c1c828304dc615413f827204ec6204139827a04e4619413d827a04fc7ea8fd3181904fe0058c1a827b04dc614413b827230c409d813d1fa23f3c604413d8016305a09dc137184904e609c813b1fa63f44605413b8016306209ccc27026f2ca4611400b964a3052004c0091792002a09ac009178e002a095c009178a002a090c0091786002a08fc0091776002a003c0091736002a002c00516be001a087c00516ba001a085c00516b6001a001c00516b2001a000c00116ae000a084c00116aa000a082c00116a6000a081c00116a2000a080cb2b164e2d2a07fcb29164a2d2207ecb2716562d1a07dcb2516522d1207ccb1b001503de581800a81eb2c0400540f39562002a078c8f7000d03be47a800681db23c400340eb91de001a074c8eb000d039e451800a81cb1d9400340e38ec6001a070c761000d037e3ae800681bb1d6c00340db8eae001a06cc755000d035e393800281ab1c8c00140d38e42000a068c687000d033e3428006819b1a0c00340cb8cfe001a064c67d000d031e3178006818b18a400340c38bce000a060c5e1000502f62ee80028177176c00140b9800e176400240b7800e175c00240b5800e175400240b3800e174c00240b1800e174400240af800e173c00240ad8006173400040ab8006172c00040a98006172400040a78006171c000409b8006171400040998006170c0004097801216ec0054093801216e4005409188ca0022046c30d0009022e185800481130c240024085860e0012041c30500090206181800480ff0c04002407d85fe001203dc2fd000901e617d800480eb0aec000407385720002038c2b7000101be158800080db0a94004406b828e0012034c1450009019e0a1800480cb05040024063827a0012030c13b0009017e09c800480bb02f4002405b8172001202cc0b70009015e05a8004809f02cc002404981620012023c0af000901160568004808302ac002403f8106000201dc07b000100e603a8004806f01c4002403580de0012018c06d000900be0348004805b019c002402b80ca0012014c0630009009e0178000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x161e48a8b38826b04d458b458592322ce21afc35f16750d561aa8b3a8b072b345a1457d95a22d0a2bccac9168515be42f8b368ad729cc59f456995a62d0a2b3cacf1685158e5658b428ac31bdc597455f820a18f22aec6fb165d15663788b2e8a9b1be4597454b8de62cba2a4c861166d151e37a8b2e8a8b216c59b44e990ae2cda107c4e309d22d320b2c20f165a059467d8cf119e61c1c597416599be05921e8cee107a23b8a2a1cb3710b22fbc42e4541966e21cc1ed418983122cc2195c323065603ea29fc589025e04ca18dcb2d0bf20c6a29dcd750fa235da15fc2bf167d14de23d80fa8a5f2d045d7850489c3138462e416582ca33a217dc2fb1f4514a617d8fa08283050464444b7896e3262292cb39008600e419f4523922e2ce2290c21d1702088228fc8d113650dae748836b1d2512ae08283990955145e6e288411b8d144e77089d51dc5020659c833d01020cfa284c7df03c20404283c00501fd140670181711c0113fe6e98dd51b8a371c6dc8b991b6113f6748894f1d2513ee4168b3486830d0459c44f7912e215a27ac6ab10ad139e17b84d4895f2cd42c480a1047d11d630e8b2e88b72cf41518413967a0e3421c83be836b06d4599437b91262cba1adcb3f05a215cc25742a58b1208fa14dcb35049a091a108cb350cea0a920d1c5ef122905c60b8889b165d05c659b829b166a227c597415f88b62cbc0a1c6750de104f620989d5167904ee1ad8b3a826714f423a411d820617a208dc11b023a2cc205ec3f507e22d3205dce9106f63a4a005c13b042202f409981611a4204f40d1815f001602ec0a181711a02340c66484e7196a33cc64386b51659139e6468ca109ce32d46798c970dce2cba273ccaf193a32b46618cd719be33aa0afc15f197a332466941a39992068c66b8ced0016340a108c1391a9504ee6af8d5d0422353409d8d4e8423058468e822704b206a609c8d4882c308440d4816519da05840d18cd8835333fc0b28cdf19d105960b08cd31991058609f815f197d04fe0d484e709ea05840b284e1027d13d60a08c8a89cf12dc64d44e189c22cbc62c861d18b5138659d84e1165e316c30d8c5889c32ccc62d805518b1133e70780071c21132672480051c95131e72b84c71cae0c7472c44c79672131c72b83291cb1131e59d89011cb1130e5978f1506623c5a244c4c309122cfc7bb8a9b1ee9130e59c84c309122cfc7ba8a9d1eed130e5988f750a3e3dda244cf75082e3dda17dc2fb1f3e11ac7ce42fb967e0bec7cf84891f390bee17d8b4283733ef409a8fbe835b3f140048fc68347057c66181b9096e050c64f415f835a057c0a081a282bf12dc64e414182822cb209ccd3f02be34fc09c8b370eea35020afcb311a82057c5a044c19c7a0be471d423f847e2cd2154cb3f08de0aa225fc125037606d2137cdc504de371a25bcc95014a325a259ccf119e61c6c38c810089633a2c74f8ea11d223a4c7428bb11cf512ae047808689532ce44828a0d0bda2452253c101021603fa252cb39141a2ce42fc890312290c56178832305790b1e0008315058e0af2251c6930bd617a2250c97b0c8e18f224fc6eb0529127652088e487130e244a78b388937193c082897b0cc60c1224ccf5909ce3d6a06ccb3307c203643df449587160e0407f4493966a017c248c0a101fd123e59a8127084512360f0818689172d0c5648c0315a106061ce81808493092459a44898ac6121e2358b3e890b2cbc35588970de111de1f1807d07d111d617b84ca88e31e845984137826e1dd459b446b95c2159c5a14469965e1bd406584678e020402232c1e703d203ea032cb39068a051459f84b7095e022c03280fe88c721dc1478b3088c301ec07f445f8dc22cb222ecb6f043d1166598815108af2cc408981bb031d113612781130441112e2b682530439111e0f48086888b2cfc2888479095d110e26e84df01fd110659d835f06622cba21fc95f12d2040221ecb3d135e2ffc4d840cb965e1bd406586f088770a1419f443793562cf2214ca75167d108e127824680bf08fc122805f0843094407f441b90e62cb220cc9e513d2040220bc51316810f863dd8b3287bf13545c284ce87bb191c36d42b593120ad21edcb370ee2203442c43d9920603f21e7cb3710e60f3a17dcf9d1f3e0bec5728b3c875314c41d442b7966e21cc58582b687af2cdc449880510b90f56298850487a721cc42c43d193ba276408043cf966e1dac34a889705c50f362b983b687972e0c0d942798d2a2c2c13c885c86030c0459c43c7853e245a1acc35916750f166bd8d908787371412a8dc6878328f45a743b3946627f21d4c2f706c10e9e5e886fa87372cdc3b58860872326cc59e40df81be2cc21c3c7710e621ca21c1cf8902423e2a1bfcb0716390df677083f91dc50d7646589b286af2bbc57982d486a72b345fc8ad2814b029459743519d6a3b221a7cf21023e3c8a199cfa906650d264688b3e867320dc59a4337966e1a84584885c86171adc360830b061904ae0958fb2866704ac7d8430386062cf2198ca3f08be2cea18dcb2d10e61a5436e430b979e1be216bc2d706150c3635b86c10ded0c2e46a8b3e86132cc43d080dd0f3d037e07080df0f390c1e35c86c30ded0c16348863c86070eec5d083bc8603040414f88fb117e246217fcb330a7206c217ecf5909c2) (ReplayFast.packedGroup 6 0xa5c14e8b4c8d0b2cfc08c851d05a20d6c5de84ac8d07223443382e28d030b142e0467f85ea170233ec115031d15d659c803d0ae919ee16485c08cf306ec0df82a282a705340a984e8830f061c5c481888cef06ec0df80fe8aeb2ce4168851d067911ae2358575167d19b6147827f07ad16b65988043037e16b2332c6a30abd0cbe196832f01f5198e5288a5301f9198652888df0ba9065e0cb88d31671197e7778ef106fa3b5432eceb71d81196e59b87790d6213a232cc589025a132a32bcf3d1e9909d67988f0d04e919567738ef88ca7130476b464b9d7a3b5a321cebd1da1180674b8eac8bff068474045fb9cd63a02267ce6b1d0d131e26784c68bef372c6f045f19b96379a2f4c2291b69179e6cf8db48bcb367c6dd42138426364209cc1391ad9178e6a98d6c8a9f04e46b345099aa6359a280c4f50c023bea27ac4c90bfe3ba2264c4c10bf63b4a260c4c10bee3afa260c2710be23aba138c2150a023a6210ac1a109923a0a0d0c4c1034208541388e328983130473641a1894e06842f48df8894f12242f38de289130e2c2f28dcc871708a42f18db6845308a42a78da08453084c27a8d92842708241148d7c841304e41098d688273082409c8d54855b0ab45a043878716254c4ac8381094d0e0e3eb81d90a110c1659b8779112e1a9c42b4283930a191408287ff0ce20c120bdc10914a620341c3413f827e33940bd848919f1082609f82090506339a17dc38305f5181e1c186068c07180c30346419eae3d9a31ecf551ecd18ee7ab8f648c733d547b246379e6e3d2231acf371e8d18ce78282808c633b7c77a462f9dba3bd2316cedf1de518ae76e8ef28c533ad476546279d1a3a8a312ce8f1d45188e7468ea48c433a3c752461f849639da0adcded02b518766f7815a8c23370c6eb460b9b86376212ccd991b55002e0058d88844f002c6c3413f844e04fc65d4227996e33420d6cfb5035906a67da8fb882c305846b8419b82c235ba005c161001635ca0b2c19b1aad058630581a904b2089c0b281611a3d182e0cd8d5a8c13066c6ac41ad9f6e06b2095cfab02550bee7cd82fa8c0f3e6417d45299f2e14a2302cf950a510e0e7b983828c073dc41c144e19ede1382261cf6d09c112de7b584b685033c4c14042779e2209da1a7cf0f069e130c78d434f869e3c9a300cee50bff3b3c2fdcebb0bef3aac2f8ce950a0339fc264c4c11cd1092e71c824a847b38dc11e42239c6a088a263ce310429130613884c7099238bc2608e3e8993132472644c7898e396a0adcdff02b5082e6fe820a834f37ec0d344cf9bee0682138c5e904e2133c6fa85011c09133e2678e128bd3377c2f3cdc90bcb36cc2f1cd9d0a9f363c27acd7904533594109c1391aa1082667b817a8273122409c82290426345c67a8208827304e46a1448999c60a0e65b8ccc8283312c0a041b9989205020d6c283035a06e47e141ad835a3f2a141c283091206e47e04489835a3f221c1c3831f0e12247be438387063e42270c4e11f0a12247bd44e187063e3a25bc4b71f0612247bc44b787063e32140c28109863c7a140c34f1e5509de13b84c31e3909de1a78f2884eb09d42618f1884eb0d3c792424b849609d42608e4684eb132472a424b898e398a11ec23d04961304722424b8992394a11ec4c71cc1088e111823d0982390a11ec4c91ca1088e2638e5e842b085411184c11c81088e2648e4e842b131c72e415b82b608542808e0c842b133c70d420b8502082c2808e0a8417133c70c41a784ee069c2808e08834f133c70b41a184ea06842808e068343133c70a419b8336092c0b28d1b0445066e09c8d4682f705ec11e8215041634620bdc1391a8905060d384b7028206840bd819b09c111862fd8b2c868b3dfc29a8f808663294c39987fd055d0af61988b2e84f3000459c8345028a118415e405f80be2cd2094c17104f1041e08481630252041a273cb37112e13d2251c57f09cd0c56000831489430414250445d820a1a44250444d849e044c22e844c888f040c2514423820a111a1bfcb350246108a004c00906fd0c2e1858b2e87bb2cb434d83dc8a570414182430d861a2cba183c307165d138e6798cf10e0e2cb2090c52b0242138c1b7854e8bc30fa45d383ea831b2cb436e8bd70521052608784df024a06ec08a814883172cc40c58b7b0319177e4508009154a28f458e42e385c62cda05fc10b017d17763e28b328bb720cc59a45d98f862cca2ebc7a716610ede1db8b3c8bab000445e45d394ee2cfa2e8c93b1675173e36d8b2c8b9b1b6459645cb8dba2cb22e4c85d166d171e42c8b368b8b042c34745c3935a2cf22e0c001057916fe4d78b3c8b7b000c31845bb923a2ce22dcc91b167116de4a18b3a8b6b042408343b5876a2cf21dcc3b916790eee1dd8b3c877f0efc59e446d823e11b21dec3bd167916ce0878766810f0414043433d867a2ce2019c103006506ce0d98b3286770cec59c430f800a0c3a256c4ad167d12d625a8b3e8b63043c0a441af835e2cca0c8c191166116be0c58b3080ef000c03b4187830e2cc22d6c18d1661063e0c78b308a0b14145a042af82121ca2121c243166909161228b348483090459a4007800e0aba123c247166916761a28b3886870d0c59c433f867e2ce22ccca7b167d165e3ce8b308b2b244c59c45938f3e2cc22c8ca7d167d))) (q (q (ReplayFast.packedGroup 6 0x1a9437541d99aea35dc0ec81e101fd119e37f8466904f2ce4168850f0679018e0c480630b5d2086597854717b6153240fcb390596167240dc6190a8d1a061c782f50d0111d604680fe80ab015423a8b3a82af2cc408c803d02ae062240cccdf027d1ae635387730c2a1ae240bc5a716810cee59c833b17520d0a1dacb3d076a2ecc1db479b966604940dd81b28ecb043c0804711942a28845a745c3967a1d942e14633966e1a8458485428a931a542a44165868a358c5998b311a9e1c740b28d6b1afd12de3cd863284eb1c443cd8274837306e425b434f8f360d3a304c3450c11131e37b84c683430d1437b814103423a1a111c6f7044512261a281410912379a11ec6f70479187e37b861e83370d140cd4815868a059209cc141068a04e20b0c34502c113060a086f7068a13047684215868a1bdc0a082148bff05041a286f70bfd17a61a281410bd10e2e1a28141071513260a086f7068a1322138c141068a1bdc1388eac8a9f05041a2854e894f0d140a084a6902705041a284891bc1084e1a28141042508261a28141041104fe1a28141027d08a61a28141045236ea12cc00b04b1194e1a286f70282194a301c1b90c050bee0dc82fa8c0f06e430344e183721382261c1b9098518de38886368c6b1c4431a42778f3609da140c79b1e0e0a02408c7111e6520263888f348feb1a6c34f80fc85af288409a4197832e0b5c59e45b5825a16d23f8c0fb03020bd41f147ed831200c40c747eb967a0b4421c838d076d13de27b8b368fd304bc12347e5967a03f43ed88c3086d1f861e18dd288d32cbc059860d08d11f76426884b02011f6e4bc897b01f911c659885d717ce11c23ecc1af171a06da3eacb3d071a0a8c18143879d220e1c74944059b8a09b46e343fd87fa10145a647d39686201457a85788fa31b7c2c4880516691f3e679870719e11f366598cb50d322cb2394cb3d1d720df439447cb966a162409782408f8f2cdc4028b3707ae224c5f688568f8b3d8c7a58f4e8f8721ec2c947c19eb21e2c7ad47bf82820d1410483c5042614ec6b1436786ca0d9c5a647bd92121eee51789fc8f730a14176835e8f6f2d0428c81510a091ece09781b48f632cdc2a2856f0d4e0b923d3ce7d16763a7c75087a586d63a143d1ce651cdd1e8674d8e9d06d639942fd479f8256181419987968f3b23ec47f80fc8f2b11541c683e2844f21cc596400b868a089c3ce8d610e261e54005479d8336002a389c71d1a991c465a08f2d09063cba1a2cd13023634520dcc34516810506388814108c206e2388cb310e22050459685fd03711c4659c81b90096050237bc711167a1bdc3898b388f373c2c784879988922cb23cbcfbb03591e560b281608f271a94337855e8d531aa430986b88f2314ec6a7478f85ee1e3629884ca8f172a3454581008cfb06ec33e4789965e1a94337855c8f0b0af451883ec8f07014c5978a3316751dfe46284288efb0bdc22a83ec8eeb2bd42c583ec8edf2cb438085f508be2f542e547698e061c145a7445f88be2cb23b3cb2f0dfe19a42ae476597ae0e423b1cb2f0202183c2344761965e1bfc33485608ebf2ce42dc85bb0bfa1d6c0c4475d8cde14aa3adca9b082f105c59f475985921d5e17985c088931d5c511844916711d5e50f8b3c8eab00f40194753965e19d417042b988860ae2384c70b0e122d3a3a8c4cb09a60bbc3a7c06901fd1d2659c829f020223342dd470d8e1a16ea3a2c37101fd1d0e17e8f608e833d3c7ae473f9aea07446bb4735824a137c15c47339b8a21146e3472b8a76358c28447299d821c9e76a8eea827f332409f47259d361c8e7378e848e4335d43f18d76888f1854223471f9eb22a347ad471d9aea070c6bb471b9dc2102477147199aea1f7c6bb45bf9b36368a20ccdc51092371a066cee108323b8a064c0cd019216fa06dc5db01b613ea068c39101a210da0f8c2f5099507be0f781f101f51c5e75c8ec08e2b35d43eb8d768e2738ac16b8e2c8e2338ac0cb8e2c8e1f2bd433a821101b6176a24ec49d15fd1c365e685b88df7186459742af855e03f237cced91ddd1bde71582d31c5904f609e80fe8deb20f4080452d89b214b426946f38c8a157a378c55d17ba151a22fc5f50e02117a377cb2f0dfe19ac2b046ed967217e454c85868dd719c42af46dd965a28642fc8b2d0ca221ec2e7457790e61b72243c577090d1ba64ab8955169d1b9e59686ff0c9a0a52117c22d045e051a169c19705a62cf2122c24317060912371c0fd0d960472370c68703691b7e2bf858b0af11b763b5886281eb03d45a746db966216bc5be81908db32cf416783f3077d1b5e59880810cee16ba36ac77b02b213a224fcb2d0c8e127c29546d389d22fb42e446d18bda0472231c46304fe1722367cb35049e048c1e546cb8ef21ddc07e46c582aa03ea35fc0a50ab11af646088d90ba91aee3b9877101f91ae62f7811c8d6f05c405285588d6b2cd412880a104851ace3558b2d10da1bfc3268a0d052903b62cc80ed08511abe46285d48397059c0a88b3110d604dc2a441c5838a072c151469182ce0544598813707a51a3e241846f08fa2cfc56f85628aab2ccc34382a688d71554235409d813a2cb2346c17105321722345cb31037e010c0c543cb966a091c5b8824883632ccc1e581b08d131594235c46b0ac514de23c85368d0f) (ReplayFast.packedGroup 6 0x23e659b886d0a8523de59b87fb0a85125674884951d2523d60d38dcf1bc923ce03380fe87cb0f8c5d983e491e300f407d48ef8e5222021dfc3b700b20efa476c3f913690d3e3ec834f068a1bdc0a084f51dfd069e3ec81a684971f6412544c78fb2131a105c7d9041518763ec861c82b71f640ad42158fb208522ffc7d90bfd09c63ec827091d7109c21683e28fe72b543b447858d2e1fca3b2c697141a27f21f3c58901420f9a3a6c76501fd132e17b84a300c2132a198c74d06610e561ca89771679166615e878511ce217a076cb370eee139a072c59901da039408048e9968211bc11cc5110a0908d611c8235028d135e09784d691cf0fb402483e291cb15fc2c5857c91c717e459844b1965a28642fc85ce84333a2c25841ef823209fc0f7808f043123865a18b0912fe15e226fcb3f022e137c25a47979d823b6c31884b70c72180c0958797066618142618f611ea2213c4478eef0cbe23762898ecc8b7f374c27f85170b7d23662b9821891af13bc27880fe8907120c5a048d58c2622e2469cd750fce35da41fce9112b23a4a3a2c3c31b9d1776278883e8a37146c3ad8b388bb33a4474980bb0e8914d62ee85d900aa14d41aa40eb81d62cf2467c005020120fe277883e90971e34298806109a9211e338855881d7212c07543bd966e20141de4809967a273c40447ff825e211a129c253049a2d323fec7fd0ffe03f2463ce91087e3a4a45fc3a30af11f666f9828f1be105863ec8161117a35aa0b0c1611b0522f66ba8d771ac62e4c6b048bb9d520e8c75348b98d3e1b4245bc48715ba0eea45ac695165d154624385510af916d60f384810b6922ce5ca8216877b2cdc448877b09d101f603c807d07791a9e04680850779166659f85d317fa1662351c6a30d4e03f2442c1c1037a2d3243ac6470abd013e07f8421012a013c43a8885017d22c6099853d05ee2ef42664037967210e41688144805700ac01b81ae915f353c2f18b311afe360438e8d610a1121fe44986950ac1215e34a886290233bac77685131d9a190a02ac055165d202646785c28ea72cbc51c87528fd3087c5b782208dc30a8c3054611812a03fa0e7c10f08cd071e0e381cf0545182e59e83bd16de0efa2d2c5a7168110a6308860b1b8a371c6de8db1173236ba178cb3f15be10a207cca0512e627f2067c5cb019e173a07ac0f901e9004e17185450b4a2d0a007c00f00260604178845507c518de5a1856317ee15a231acb3307ea0fc433c86e085030a0431b4223850218d20d3c1a70445066e0cd8d828fb305846c24637901218da3b6c8091e8914061a78ee71dfd092e13a86f702820d14280423d847a1bdc1258e788eb308f473a4757847a39ca1a7c34f102109de78182768d331a64597428f851e2cc443f8b2c8d5b1ab4597432b865603ec29b885686430c841cb87588a932cdc44b85488b1b2bd459a858d0fd11aa63b686a88cfb19f45984469816211a2387c455062210d2357c70f16691a0e34a888d0e06151a330c9830cc119263fc86490cc91a063418b368cf711cc17a867a86470c8c3ab44ed862e11fc34041e19302078224cc9870d5d11e67ac8f5b093213b218ac479071e0b2418a46d38fb22cca163c473073a0bd4163408b8da62cda03dc07b011613322f1c6090bc522b61c6877c91572b8c2b348a995ea159a453c47f090203ea452c7fb0ac5228e2fa85b891432b745a1489f842e0464598489b912220142bb489591a22ce23abc47f0ead223e78082769117014c01948898bf2161a443c6470a551bb646886ec896f12dc31a43799cce39ba1bac37506f22d3230dc20904260f1438e8d6080ab015430d8b32910b0104023821c91073bac440c8111dfa0d3a43bca851eb509161228b3490eb016402e821c809f013c02d821c9003200c40080fc8f8b2cb43e78b2e870b3ce479f8f530c82180c0958797066618143e284c2826b2b9c09a43799d220de474943759d263a441ba838510e32cec27e8b3887133a445d88e9286f30e241bc8b3a8cab195413a486f966e1dac448856e90cf2d0428c886687b324141ec48678a0a1edc3bd8b3290cb2cdc44488690b9121865978a330ab11fce5198a0913f90646598819116ca063a379cb3709d22f842b743298fe619cc379431d86520c7459d89011671217e04480fe8f872cd46d785171b72373a269cb310bf21f0a258c4b10f4d12fe25f8b328843093c210407f899601fc269485d967e1ce4214485b92fa260407e42a9967e15cc16782a889ff375427f8daf1b71216659d813b17460d6242bc2f1071e19ea33fc47f0cfd21562f5811c8e671ccc20c810089db13b45a647dd9bba09f46ed433f9b8a1f746e341df96720d045ce833e83b7076c0ef8b4c8a4b020429280fe90a33bbc7b08f011ea209dc427c8091e8521365ce83ba9097193c08048478a66132a358c53309a50b4e59b86b11079065e169819716710f4e59b86bb07a520f60538099107a2cda421c89309f520e641c8b3e908321b432885ce907f1e2c00180fe907b21ac35d85c69073174c5f38590906f000c20180fe88772ce4189843a80cb2ce459f82d100c91abe52889030d5d20d609b850486ef0ddc5a6483383b6077c05e4831920e2424172477f967e03f4331877e822b045426f84b8905f02541dd482d9cf62cec74d8e9d105313f473385fa83c3)) (q (ReplayFast.packedGroup 6 0xe3e1c7867a83330be40cc460d8c1a1f0a408c8110e5117de4278384898f17dc2634843966a19d442146018bf61804761414f965e224c1384135943a04d20a5c14f029603ea409c813098d02fe04a80be929f12dc777894e808f08fc02382468e8b373c2f8460d933a1d12244cb2f016618320d3c489034d21064208b2c935b030407e45c58cd617124d5c3c50bc926a62f38959078917de2f483c30bed0f8630983e08e4f1c9c13b416582ca24ca457c8af126524ee74e893a8e9b1a54449874c934b2244379499d933a373a4d1cb331ac61c7410a485f90be0fb2392c38d087210d2294c2f70e490cce17d81b9025614a40d483330359192633786489343043c2ec499d8a2e36c2283c99d098d0d066648b2d1a9e2cc45978cdf0f9e0d1212fc03d0681096e6e28dc7067e097c12d8506933f1db47a8438192a60e042638959133b25942fb499b9cce2ce459d8e7d06d6250a30dce911d2620fc30d48218c1e20824cbcb331ac61c741c5482d9a9e2cc45998d630e3a25f21c4c93b071220b24cace851301101e3e183c31b9d0ffe7708ee307fe101c5a64993821e03fa14dcb35052e0a6a46bcde904151fbe7ac88d71eb51d363f7886d0b911026204874c90bf239c01c885e932335fc4994901830224024c7c363103d263679c8ecd1db218c425b8b3f1d82197c76a888f1e720d3c4278f591eb61c7c1c284f1131703344414383870635da4c0ce9b127525f628483c4906f3b0476a41db9dc23b8c41b840707fe076a4bbc363061d25c65ca824092d7086c5bd821c92cf0f146d24477848a11dc2104965878a179a4b1c38d12c30a8c1f447e59dc23b8c38d874c8cd319a43f2495d8a520cca293c5270c011d364f4874c86e33a441b88e928ec71d8c49d486395ba218a064cb2f0dfe03242ae414d966209fc0a6819091ef21b447b495b8fc2001439949599aea35dc0ec810b0fad1f0e6d287c282af2cc413f8156925300f40c447c39b5e1f0c6dc892889233b5444143e987da0fa4175849092af37940d3447587da239c23a495599922cb45978cdf0f9e17a24a8ced90c62197c25b894f911e18e44278f511ec2252e261879e86870d0c59c4949966206fc01a818a8e4b239c142459d8e4a24ea1a1c59d16ca0d0a253c4a7098d25162fa852281a3234456e80d08f173d643c58f5a90233b0c76a88110c0a3baa08ec6a301fa185408e45ff8bfe0854300836b1cc9250e2fd860084bb097405f486f966e20144374561965e28e433a856092831b3c24946e99d221ba474945f38be61c040c6480388ce0632339c8030ce51e866b087a116651c9673e8b3b1672399c1b587248ce719cc43a493f857a1d823d0c54f0f4110f6149864f087924f6270879e81eb28b407a48bb857a178241bc71b01fe100e77084031dc51e861e2879106891d8e73e8b3b1ce23a143d047618ec21d8a126c0b30ec509261268248819b3b84771871b106e03323aec6470eb9218e46884368faf1f5c3ef81008b6b04342da45818b1e16042b44067851e21cc03347e5816e02d4233855d17a21d823f0cdc504d2371a306c46708d218345ee855c8fb3042c08047cd824e16c23cbca190fc91bde2ff86008da31854368461b92a604020a0c655028218161be8eb6800f1c1c00344f58c0a0cca1a7c8630f2d0d163f087cd0c3509d645d87e10f9a0d3a125c8bb0f9a1f84125414191761f343f087d904ea1bdc0a0834509ea3be21c2c86307091efe3f087cd0f7d180645d860083431f843e687d9034112263e687e1091118a645d862886a322ec1a841398f9a04e2260c8bb0f9a1f843ec84c08bff1f343f085fe8bd31f343f085e887171f343f0838a899322ec3f087cd0fb213222a7c7cd0a9d129e3e687e1094d204e3e687e11025084e3e687e1042508263e68208827f1f3409f43c58fc20f12114c7e10f9a08a212cc7e104b1002e3f0800b1b3236b2329c8bb0fc21f343ec86528257218c095433390c60cca49dc8bb1d6124de3f08d9692671f846ca493191763aca497ca190bfa173a1d3cb2f1126119c1d3856090771a5423386e48deb20ec37a4271965e1a5451c86ef0ec508563f088bb0f9a0854300891b04e11e7e43186070f3d087e1e18dae80cf2cc4089819100ce087a3c5c8d702161e2a35bcb35024e2cd4127848f0d6e090a494cdd11b36179a492c02906c1248e46b84cc8fff16243ff492184ca2d322f8c5f1034d22965a18adf1149247e5978a331035247659a812f0795236608c88d8923739ec1c48e7c90c73e942c58fa6900f36fc27f41c7853e10fc59d8531064a0bdc22a835e838b07140e380bc852b1b2c44b886285230a545e5829084db02942ae426984da09a407f47e19b1607b46c641f5966a36c46de87e083db07d459b880703da2cd248cc5a11685245e44b87b0922b010c1b481de8877010c21d4913909e3d42484c907121203f2362c15d0d89088622682208a4f17ec230c5f7098d012e230804b166101ae1898367169a149c1af406180c201ac1e54221884203fc04a822092230fac5b883ec90b716845a045d581fa216c2ea41118222041a487c7cd165e337c3e78208921b1084124481990321f363e68b2e8e8b36946dc874492171d5c744490181f6028c1f147f78fee1fe407e4263850a098c1b34117822e086a354c9050d511d3620189e50e99) (ReplayFast.packedGroup 6 0x20142bc469383da1fec4b545f1837e01440d843c59b362cd46d883c30981087e7a58692834f20643048d6b132214241e284071b360e2c0d3821f0be11d06270874112963d7a071c32501c520fe35d883e8b9b2cb450c85f90b9911d622a805100a6060423a483996862b7441c40e381c62cba175c6cf05d6216251bc3d90ec90a9659a812f054928be32384b0941f1a0c07e40e381c611bc29f8a0e8aef225c2bb4a0f941e16845a18999166a16943e34a0f941e2cba39dc73b06da09ba507c695165920e6331856280db01b40a3473390e61cca2c7c6a10d21038e0718b2e8b1b2d0c2b1856903da1632071c4550b422d0c59f8add145e120c4cc8a370ad218dc59a858f0ac6203c0f68b2d01c614e417b848108fe04bc26686b5147622ac35d88c9107213bc2788a0e94771ad459a86cf047e0a14051836100a603ea51bca2f165a1a542d08b4301c626641d1896d12f625e435d8857166a289c45586cf08aa14e417b848108fe1624480852900a60d8242bc893100a215a517cb2d0d2a21cc2d08b43133214fc59a85a507ad28ae52f8a650b25289e0f681e507a50bae1b182ea8b2b28bc130c90913f904d654b813481df0d8c1b4826081c72cbc59f8b39153223445968a190bf2165443983dd0d2a033c2d08b4315ba03bc52881c70d76038a1bbc12301fd0dce04f824484df37146e3826f0fc209941b98376944b1cc41ec4a0b8e42234c08049f9814627e21b8c6bb14150986133826085d70bac1af40bb9302273c1b880bb0fc2118221ec71f087a1f02401c3cf1ac503be59f8b3911a203ba376cb3914321bb459c418d965a1a544398309031901b603681b2831b2cb4439880281df2cb459c80ef0bf20632511c589144504460f381108a9715345f1854a94470bdc26b4a2181f61194088485f80d2217a50fca190bf20ba21fccb4315ba0fe24a7c873129d215e439885691532d0c40288a8943b24243c244919d86124250dc12f0d61285e0b180fb00a60a9a4a7c7f50b8d02160e480fe80f3021403c48ab82e20a64509435980a20d62124c297049101e603c84cc81c7038c59f485d96861fec45547399cde086474589150c423b643148631129d15ae0a888e881c71ce42b580e30f5103be59c85f914322cfc56e8a99107221742ca80ef08cd068e59c8905034528562788436942721cc34a82e284af095c1b34a0f81fe0a1402883608473054411c47419e960bf43a04497892e13520b1c16b02c51c3628d850484d71c3459c426784d6099c07f4a0b8e62164a395c72b140f1c4c4c844cb8afe132a43bc8771eb1281639c846693ff020c21045f79d863ce44088ed511023bc444782230bed27ee02a85588fef21ac3fb85c68e57178c4c8872b0a69050e449814290b3124c028836910b1058e0b180fa93f31084122483f8ff621ac2b7c5c717c615ba399c6a10b8d188e73d8b3b0c4e188c7488e93107e3a244a987570e6621166e7820a84d321144678268933316a45a0445f9332117a4d7c757135d27d659685f50e02172a420cb2d0d3e21022edc6750bb527ce59788930ec1225674f8628905333245968b2f19be25543e7851788c2145c13141418982050216ece7104323a1431488291265084616e80d5042117a613185e9112920a64c08829127527c627e8e66912b145c23045878a36146444a858693df2cec73d84fd128527b620c89eb880a0e0a21bc5d90216231a075c43701d5279e59d8e7d06d6265221bc8cb0b8506b621b89b5071a06b24f2c7f511f11bee37d886093c7144408c857309710fe63318636835b0fe42f0412b825606b245ccb090765211e38d86548d47225c3bb86cb0d46211a30bc617117127860ea80fe891302c424443b38d560eca4efceeb04ed2776408827687c32ccc44b83e093b31d6474449d59dda09da4d0c9a1118d274605283e4855f1b2c15744a98a36146425445b58c9e274c4da415582aa16d24e7ce7d167639c44908e851cca0dac4c049cd814a0faa4e5c1d5032126e659b87fb10da18ca1c0ce671672260449d8e911d260e042fd49b78c8e10da420cb2d143217b442049b38f823d822a4c86d0a9126c609f8508935f3a244cece9f1229257623084ce92a30a646ed433f930224ec41f85fb067e11823a9cb2f0c3222743a941b99e823d3c7b184c305f604ac0d6895d03723d747af82fd12973ce432b49379cca2482499c92f12a1101e6cd8da30bca101a498cedb1ddd07766ba81dd1aed24862678981127613f473e85fa86673d7419942639b360e2c230821f10250986131826106cd1f5e12180a505cd19ce34d86728e7737146e3826f12410e0e1c18d748bbb3d642ee8f5a8da335d43eb8d768d271db41c28f5105fa3d84320894a8b671cec2d946698cd22cba0f7c011001a07ba30ec8ff0d261b4211ec61d0479056e0ad823c8c3f187430f41a982b6187a095c12b035118a64988628925f24c4763491592623b120cdc19b126d05860b08936841737ac10545359b0224ca035c06b1675064e0c985348b3328c42cc486390c62cf22f9c5f3165903460688b3c91ab245459c487f925e2cb23e1c77911a90d2628c8b390a3614441a482e88e9b21fc59746b987ee16241c6845501420bdc1f742a9803a0064154446b890611aa239c74d166d0a461488b2c864311cc190468391fe1ae233dc683165d)))) (q (q (q (ReplayFast.packedGroup 6 0x285c599426b84d61d7a114c81f1671084e109822892d3269459b40b3816202ca05dc0bb167510f621e8b3c929f253c59b46a38d462cba411c82316790afe28882be87bf0f7c5a0489f90da227a4a5c873129520ee41d8b38929314f4511456b8a6615aa11cc239168121f62d38b408493092459a45778d2a15da399c733166d050e0a18b2e90c3284c59b46178ef2185a2a4c549166d21265a1857d180a158a2dfc861166d0d4e1a98b4288f726242df42dd85ba2cc2088c47b0221152e2a58b2e826b21f409a4269909209a22b7c56f166d19ce4b78672827b04f4770493d967210e42ba4937812a0d2200cc019002a0212499c01f0036021248bcb370ff621b42b7490d82e2224c11f48d9967a0b2c1f9860a8c7f2c243e1863e8e9f0a8c48844b5896a1d3c0c7422791b2089c027463f856a1d92132c3e3014a2cbc44b8264807f0d7c0178354807700ec01f896a86b72cfc08c835a83b318fc0ec435b8a3a0d6a0c3c187166123ce49b8b3890b321645a148e7821e0f423d0c7a116751fce56c87f28f4314a417b835e8c1b1e8430647f78c8e0f4a3a3c1b510ce23ca396cb370d761fda2dec917166d0abe3a3872d055d0b2659f857305910f0659b87fb13c90b2659f82c9078113567ae8f931279134626a8b8709a103564a685bc80af03544d6404180ae0104120404980ba012412048e5853205c43d88b2e8b63093c0dd85b08293093c0a448b3823215cc45988d8842f094410b42cf88de03fc22182cf13c522be2648654827b3b8c38d813c8f5f2cbc23381010cd6153227cc1511661019e439806709f11d3e3f6874e8f531ebc3d4481f967a0b2c40f80890c1520be1928b3a8e5f2cc439784d28437025410d4217812a085a2c2cbcb0b09105659e856d082a20ba1bbc101087e251213cc1b1036a01441bb4071859201c413c4867836a00b40a348618a8a2fc4274484d971206ba411c09507ee0eea3d3c7a716850d061a088ae8fff243459a47cd966e2c243fd82d30fed1ede5a18b0912fe1e9e4548c070fa51e4e56e8a208edf3e4c10f4177967611540bb40ef850a03bc39cc09512d51cae76d8631096e18e4301812b09ea130c7b08f51109e223c1be8eee8acb121c2b2857c84ff079413f844c85672cec15e844116ce0aca20bca9d082d1b5659b869511f105660ac877b166d18366b08b331662353429d897c8be3275c4ed8b4e8b7f202c3c944ff965a28343b7443b854e06d40168750845308a44ab40839dda220202fc349076e020c07f80150092017a113c28f044e023c36287ec86db2ce428c8015002e10ea129c36d04a50bc639e82f089f31a2c07f42dd82a20b72245c1510daa2cca22fc75b0a09111659b86cb09cd101e59981510a7217c21efc5330f6d0f0659f8119088903e647e80f886932cf442683b8868318245998d631ad61caa19ccda303ea36fc2df42ff80aa18640bb42dd8a2219f2132c61910c108662c483ee834b03fc21087cc8213115417b88e680db015430c806c800f2cb45a082191cf6038c598815112da0bdc22a8e7d0a66167c5d7859b0b4e26641d1897912f6300c40289a50212120c27c848b11ca1dd447383e3014a001c59888b50681001e16e808d011210041fd84cd06c22214098812f00aa06940908b2f169a224c34a83d7067215741478265000d04265a085330ad62cfc0a8896d05ee11541d1897b18061edc1a4852f1672146c46885ed0fb6198c08488e5057e164447383df1096034c277867708ea1bcc0b882fe85bb03fc028894906c108664cc897912f62cb41e08cc913322d042d38b2d175e16847c98f4b043214cc7b4856b167e101c40c860902c21c74402897b12f226946b18d6b132236a44168da51b7e13fc00584291bb6235c11e8d4f05b90f0659886bb10ae2cba16ec8b505b90d060a88533097e05c42e4828f08b10b764b688050e3a25ec4bc89a51ac625cc77b8b2f19be1f3c23983d70682069c3ac8e890c420b721a4cb4102a21edc2978b3914320d2216ecf39167e3b3416e8f591eb61c7c43b8a8b15120f02203c5a7133225e44bd88050d76253c379817b14a6208c24543419bb61f3c2398262845320643048d6b13223694114860d034d086666488190c1205840058b2d168214cc6ed8f6912e63bdc4b683a312f225ec60188051676115417b80e302ee0d7c5988d4f00a22cbc66f8341121e15ac38e85e311261a543e784730a6a1bcc1eb84071b523694365828f12ae10a46df84ff1ac6235c131823d0eb20864433851909061164472852884333a243108e71043218a479c8b3f165a3b3459c8e651432273c39c89331d6e117c3c547399d1218841a88f39167e3b3473787a71d0a24544c689811d2625a43f2878b0e710f06597886513e621e451683c085eb0bd423f87fe857f146428d82bf1671269636589a4947f3d84333c4c30ccd122e2d485a1091528865a18b0912e6158a451c5f915321ea23fcc7f90abd0dce59a846508420dca2e5c7690b9520ee4a688a2816702cc2fa883a902736c440949ef965a28641ee42ad8a660ab23cfc53714411cfe73289ee8a4307b4290466793321e7a0ecc6670abd021e0478086810b35d46bb81d9166214ec599873f010904b659a80fb08ca04b41234a3b90da15cc04a889f851e21cc44f494b96620a3c08c8188904f2ce421c882690b3) (ReplayFast.packedGroup 6 0x215a326c8d30fb117c61c6874e8b27366c1e184a6849b02bc12642d790f22c1416b424d816209320d3cd6316662cc46a781a68a9b119c2c94547965e151c2a680a51219048e09181bb1485174659e838d087223622e7c9750eb9171629d8b308b2721b4148436d9672113428c836d131e03fa2bac5751665163e466858484830904598410d823604342c940db966a224c33a80da8aeb14f40a3455183861f8c598440f9dc2103c77145259a9a05fc6a7435996760a1429e83590f7104ee14282ed0275053600f801b1662044c33b814c843f193c10f452396862c244bf868e80932ccc52180490ced14563788b2e86870b2c1a144e78be23b8a0d3c71d034d134e22a8962895b162c2a8449f8e8e0f2a20dcb310a3a106c598442f967a0a8c1a4441b8cfa19e415180430db50a46326829088272cc435d8a990e7a134a206c6450b9d0f764c286ea84f3071413c43db9f261caa1dacb35100a210a19fc2d108250ac659e838d0db1099659887710e5d09062fc8592843f1bfc4e985c48403115449f8b3a831b2ce45968b3110e617e44f78a190dba0ac446586bb031907fe44788810502087a0fdc0a501c32cbc44b86ab0df5037606e80e1103906de07e879d0c2d05160b3858f166d02065fe852280df261c4c48b370d761f32034ce8500cb260419f8e92809b20644164037907e2cda011cb39009a2cfc03781e703d20a2c0118b310ad62cca011c023167a00dc5048b2c806f008c59e806f16662cdc0718b3b0d562c2451981ed12e627f44838036809711bc297403781162cdc5968873093e0f4a011cb39009a2cfc0378b3303ce07a41458b370d562c240118973104e10e40258037167e2ce40f381e905160b242ba8464806f2cc40718b3b165a28242a0887307ba2872011c04d167e15cc59c82d10a1e01bc59981e703d20a2c59b86ab161207b4040808b02e2209c01b843900ca008c010814508b612b40918069036d02060268b3f1672079c0f4828b16620b2449e8464809b01340f381e901f601bc17a8b32809b01bc5998b370d562c2459c804d074625cc4c4898703f6289c596404d84ca07ac59b8b0903da158c56e806f16722ccc3558b3d090e15e42c5816b03ce07a41458b950a6604bc0268b330d56224c117882b00aa1e0c2ac404d83fe015402680530f060084100808b083605c41ed85bb048202942a58081071a029459d812f16722b7459e843902060ed42068b390a2a167c0e2440d8c16103416589928103029459d8b3915ba2cf421c81030102166c2cf842d076a03fc08781c508190806599802116722cf421c816b166214643df808112a619da0ffcb33025e14cc59c8b3d087205ac0f381e9051607b415381b3165a0a743468873051e2cc42cd8519007a1d540c386d7085e07fc20a820083f72cf40b58b310a3200f434581fb05462cc428c81bb031511767a8863b147d10ee03484cc881b2b742438b09142e0274596852b08ce03f41eac9090d790ed656e8b3d012a012445b4201881a22120fdc1ff030e07ec0fc834883ff07fc100834884cb01bc5998b3903ce07a41458b95166e1aac58481ed090616241ef812f1662022c3e38171035a0902079c5d101e616da0d6cb33025e14cc17a80a102c610ea0a2c1ff04020ed205ec48307a901be20f8b37161207b4273876b16722cc428c86ab0a860a3c18280ed056a1dec0f381e9051607ac213806f007a14940c4833d165a04641008197167e254c41c8a0908ba191c56e80a50ce206b2037c1e703d2109c216859f0b362ce459b8b0903da139c3b58b310a321aac2a1828f0ef60a2c07d8001088a02f42c4847f0a0a14c459d867f00de09940f08647165902f659c8b3d058a051430582a3167a0b143058b310226063c0eb81d5017916be2c487f08a4b2cc459c803d00c614942d749299662146429b8119125125e65978a390285128e298847d09450c7e0ae831f0ea921ee59786ab1466032a435c86b16811b7650f8b388b9b2cb436e887b0ca22f7c2e6486b92f225ec2d485a7166e1fec43586bb0ade2cba521cb33036a2d9c0db405b808a016c12047d98e421f6404243d181fa237c2ea400387a2000c09e4a418e8e049407f4a23946623f43b24a1787760d243cc8b3911fa0eca4f1c9e31685229633188a494272d0c4bc883893cb2d0c4b6883893c7198c56f88488b732ff42dc457d8d3e1a6c3314553890e154c2be42b988de0ae2121c0a50cea090a3dcc7b901fd25c6499838692a72cf41c6882280cb2cfc59c8b3d05a20a1c1db83bf011e14dc032423f92e208fa178c2f1167d0cfe4c0833f12a63a42395cec10e55276e440837d1dd502fe05080be93af04c409784fa939f2cc435d8592935b1fec436868c934b16244804273851e09cc17140f9946603e24bec97b093d25be2d08b428f67191414845bb966614cc3d94585967216142dd482f96720c64413481f8d2a2cba40ac04b16711efe0c580210361196617b865882ef20bc0bb460d9032183210dc57304350d163df834516611b960cb833c80c72cc401e806288330f0c20c8b3488ef1a543278a190dfe17e443986e48337066c6ba8161102a353c6a68b911aed0bae2c58afa80eb0bac59d406790da019a038c07500e10dde23b8b3486e70ddc59c427984f22cca008c01106e506360c68b3081d72cf450c80ea8ebf)) (q (ReplayFast.packedGroup 6 0x5b45988159166516a650c88628a432cc428887ec89c72cbc66f84e30b7d125e59881510a321a2a24acf5915123d6a246cecd1021122e5a182d90f4d1006463861b16720dac59d43a18bb21254438439f9686260c3e9439d912a021c31443938d2a1a4459988970aee122c59840759676115429e816f035601d2127c38f104e353a08bc24f022d0b8e12887388433358440d4193933a215c043c91b1d0901760518393010d016659e897b136d00d62d3882b165e2cdc01a8695165900d617b853108de100402c8443064a115401a8b370b121894599874f112e1e3c098819305c60a3c02e85890c4a2ccc1e78b2c80bb2cc408c8b310a22123201ac0351249016659786b9167a0c9423785310cb201642d385a90b422d0c1ce85a1168616a42c4862508aa0c94599853100b2169c59b874f112e028417b83a10432017459686950a42108a1cec39f0b1218945998b370e9e115405082f700020e7424b85bd0432017444f8b2c873f03ec3788b310df62cb202cc5a70a620c9423786590142115417b858900b20fbc0c086f116620e7c5a186b9167a1bec59645bf92ce1e443dd4521966e13a413985bf0a4109065988a9904810cc63bb8330902b02a4055880f129d19de2ae8515139917f64398b310a22252a2f1c5fd102914d62d38b4087fb2014319438f8bc6264429a88bd0a110d3e75b8b3d1e960d3a0a3c3fd166501f6353807d09990436599814703620a741c78676820f0434083427984f22cca46dc9ab11ea1f8c45cc3c31171000e44080031dd50fce5978cdf0f9e153a13cc3f707e609e2442c45506221c923c6ca29140227f2268c9650e26179a0ddc1bf0376134a179c47f05e61e32200c53109a10fee33b83fb080222121f0cb330ef20f82465c1050d7507d62f281f49183250c2fb48758d3a21d245ccdaf12c922de59a8db1078636e4422485d8ff616844cc89e28f2f1e5c59e413f827e264429a88bd1361206e42e8d6b0a6a209c6a789b08ab31eec4b38d4f0a7615646a6425984b2206a458c00b0bca10a40fa88b08273217409c48579d42245241ecea1125d18a675086288eb33a7c49746218eb21882416c7591d151d5e3ab862090331d5c745420b9ba2082a3f1cdd112ad05860b08da68bcb05846d4400b82c2002a1a2c3450bc9179e1a285e68f770d146d245e39032178a304c8190c1104fe09f85e28bab175407e47b98fc62cf20d6c0a3035919f63dc8b3a80e72904599407180e601c2049c0930cf90f4648483d080230054008415b82b62cda28bc517166d102628784088f2720b45a0439592fe0e521e6c3cd1671012e0258b408de31bc45a046d38f262d0a356c5a11681185e4c78b388b3b02ac50940bb817616722b5c97b0da50abe52982ae84e71ab413943ff8ad62d020cdc8ff0c2d059647e87ba82b71a7c41e404d9ac6066c0b283ff1bb6056c46b804d10ad0ca64c28328903710a440d48b191ae056a40dc81b02b522861d1872a86832cbc66f8577027e0d02223c773088d217609f860890af36a46d28806909b2cd46d883c30db5189609788b089f30b2c1db43ff801636a4214423988de18920edc6bb04722cc20ebc0e309f107560ed81d503ae0ffa2d7c1550b5d204e1eb8a2d0cfd145e3bb84f687170e2c28b473f8e7e2ce2032ce7b1d0a2cec03283891cc916e62d389990de5145e28b88128a370a7c2dc81fc88132ce428d851111c60ba21aecb3d021e005c080840906b9210e0b88299011520fe59e838d11b120ee5a1896d15ea0d4a419c6ab161203e2416c51102a214ba2e0cb2f0c26225c28a4497892e17023efcb370d2a1f1a067cb2d0bf2033a385c1370ed60a9a277cf591eb62a2c2778d751aee0064326878b16621f7c2acc71d1665039e7ac8f5b151221dc597854b0ab2039c0b48b4f0e161f021c4c9e70712260205fc25107ee02fa415c5a116851bae17a86ea809714cc025480b8ef614ba2fdc9811276246c2fd475d968626143d346fb966e0f3c352c0e3166519be59786a50cde1bea369c80b0eb90f3650c883a874b2cf404783cc80630e641d288a1167900a601880290da50e3e208840b11090cb6196838e8bdf229c3c740999662029c04c8a990bde273a2d5c5ab025511765a1896d10b90ff642681468797078c1fe436f909e1172129cb35079610841b7825282df2cec22a816e8e9318643a445db95ea176a3e1c9050f851f664078664872b0e544b987d91221111659b82e5088913ee052858b09f5209e5998d610a761d5240dc33911ad1fc617285768fc70a8c49b80fe8c1b18342f347d987e62cf2091c1231665155e241858b0aae0d4a33fc86910f22d3a18dcb2d16620904502831a804f009c33f413d91ce04f2238cb310bd611c2273c4e71dc11f362878b408c4b0bb426e84d08c431884312891b1d111efe40d8b2e8a13206428447838cea1d2651c86fc8beb04bc2ba41fd83fa2ce2101cb410a3214120fec29f128a1d22040c83b129a17d40404187840607f40c347559ad62642157c09b015202b440682ae862f0c5c2e0475190ce1d440da474f8ed61dec4748b308e8f169c5a0472f8b52169c274472b91fa22e2378c15d11d11bae0aa80fa87372cdc44b839a8bab236c46085d48db736f46e946d7967639ec27e89948cff00941aa467d87e620cc4f0445388a60fc4488464f8d76) (ReplayFast.packedGroup 6 0x1a543fd8691071a012c28681c50606010415c40e5967e2b7c39e8a99047e20740d6848301c901e659c831909da01a459f8adf0e7a08fc14480a5025a24742508025040a081c39283c9069101965a0804d00de1fec02d8b2d165e1a54045817110da0f5c59a85890b3e376c6648609079e358c6b588c703ea235c34885bb1162171c7b4838d06fa3bdc766803700f22cbc02d806f168201343fd8b2d0d2a022c0b8886d07ae2cd42c4859f1bb6332430483cf1ac635ac46381f511ae1a442dd88b11ed20e341be8ef71d9a173475c817d165e2cb4436806f0d2a1fec2e3805b0a82056c3c987870f02019419b417d9a9a09dc025850f0a1a39940e2875719be1df41a888571cf616843158e6f12163e4c36b834f0e5207fa03ccb391cce0c6421c87cd0eae01e43c9878702fa05fc37282f080f335340348b3f1e720a2c4358eb906a2337c31586ad0b36215c7c981c50efa1902034c50f0095019656f877e80b733246a7838f16822cc40a8871d009a0df45968b2f0f9e1a54299806f0ff63bdc304886d1bb63b341698b351b6207d44588589025e235c0328e670b421d5c7c989990a8624bc6b184bf10ce167c0da80790a120a8c0de8b3b1cf63da43c987b319be2554485859b1cde131c1ce80690c56021c76c85f712860e841ba80a100b6010412e406593320192059c589167605dc17b845500a62402032cb3105a62cd45978ddb199218246a7838f03ea235c2c488b11b622d040a8871d009a0df459687cf0d2a01bc3fd8ef710da3b342a1892f1ac601e42848b3b1cf61ecc66f895509fa189c4ec84c7112a39c4032862b069e223c14087931e72103442785a11f263da41c2888101661ca2206cb411d9a1cfc40888810eda3da44608384866f1e4c59f42d3965a2cbc4cc847285171fec0ad85a10cb109de59f873d15be21b454c809904ca1dfa12fcb2d089210e42068b388427143c4cc8691009501e61c68455080e048c4b0406f92de2d02026cb2d10da2d04350804d00f22c243fd8337137201bc2a082d302e21a3c5978473166a162429f81ad16760a94415802280f32d0c2d08b40809b2d042998b2d10da2cc40a8804d167214641098b090ff60cdc4dc8171097e2cbc2398b350b1204bc011890d10ce12bc05181ad01fe1204453807900f60a2c12f4213968616845a0404d93321b9c79c8b3f199218246a7838f0bca2d04598871d1e962cb43508ddb1d9a20f44dc8d63009a14244b3880711ae22f459d8e7b09fa189c5978cdf0f9e11cc27f86b31066084c59a8db10f822cf475c88cf098e25541be83511db239c40328f690c563bbc394822304ee18e44278f511ec2199c460c5a11f2522f65968b31107a1fec436833702e226e45a081510a660bdc25f8b2f08e62cd429f8589025e0a9c2408475099920f64b78b408dcf2cc45a0851102a2012a12bc2570509197e39088d3117915365968695016a15321a7cecd069d0fa60918a43037e0fa21fdc44312910fa61fd83e8869f197c0438ed884db3b34317862b1db20df475b8862810f1d64043883c83a321dc24a8b4e81673b347388e85071220f476c862f1e72197c11186950ca23d2c4368b3f04da0744733834f143202cc37387c08ed3233c7668ed90c5e3d2c79c84b7131a07444c0426d9e7212dc7378e851d9a0e2441e8ed91182074679c8b3f11ce24543c581d084033d647ad88770e3e17743e08a8b15121da41fb860f040209b42f041d18fca0742467ce7b167627644674641896e39ec4858eb91e962cec76688cf1cde3b647428eef03fe223c394884f13023d4447389150c821e2c51f492f916a26b21c4ce711d0a0e2237bc9f10ded2496733894292370ad477b401f803e00741d04915815e02c42004907816e02e420048e7802a005c1d048e3968626144f148cf933a27c4431483b8cc620ea3c9cb410a6611bc3c948c7940e0e3a45ec8cf0109229673288f3099e20f2246c8810e7e1232384c48d110108ee7ac8f5b10ee1f045448708846f08dc11d814690e316844388888913f26ac1b7424182b20544120454d816e1532438c7fb16851ece6d887b31669215e1c78db1166a215c43848899332169c2e448719b720dba388cf591eb621dc544871090371a84584881a8f4b27643d248639cde1cb242bc7c50f751ece4b387b28fa72c240a245fb899e17ea312c5890c491cb64168192881b17e4206872c878f2d0445383de83a318e43e9407783a201da184c309078d0906598873d0481214644980468a37146c59c44938b160dfc249482b941a0ad4395416d91f605b2413c4a10c8e26ec4da481b92fe05923f6c5e708c2399c59c894312e208523e6ca51167e2d043e6815900951efe44b87be843308646b08b3319be2cb466487cf0a9e138a283cb351b620f0c283400380063cfa3d2c99d0f4a215a3e9c8510ccd1ece6dc836f878623d21a7cf4b0eb20d3c76c837d0c5a3bbc25b888f06dd1e666cd88da8f1f2b5c2b34739871223ca11cc531047118c67388e7d0ec63a14760883d1db618c41118eef1de2144c7668ed487df0a8c1c683ee8cb322945a143cb9aea35dc0ee83cb010918a643687b28c372ce4181879911122cb22a4cb370ff615222a6c54d16590f1e59c80cf078d059650681648bb30e1c4ca45bf907e03fa2dec5e70f89135e29984d682db23143304159826e))) (q (q (ReplayFast.packedGroup 6 0xbec13e89990a8621cc3428b3085f7055c5bb8b36842f2d04596815716ee2cdc59986991332150c4398b3d0b4235846a785091d7218246cd8161049e0ce43ee88d700de09642af8351167e15cc79d8da3086610ac20e8ef7042e2cb40ab8b77166e2ccc34c89990a8621cc5988eb90c12366c0b0824f0fba096419c88d70abe0d446d184b50cc9085e766837d12a61b641f48f690df2021425b888f11b60bea0f7c36f0c91055e5a0821716662cb40ab8b33165a0e944cc8577165d055e59e8b3f16620d6c0ab8b371332140c1688439059224a4147881f0a85055e598850f0ae6055c0f785368a771dac44885b8874b169c59b42c9967a0e641d242179682085c2d08b42842f2ccc32c853b16822cf41648b3f0a222cb423782a90cce266402e86c5165e2cfc08c85730d2a225c2bb8216896b2cf42d389990b422cfc2b9846f0a220aa417e81191e7612d459c8b3b10363bdc75c806f1bb60f0c439886f1b6236e47b488f500b63d2c34f44b5965e1a5444b8393042f118c10b84b48d3f3b0432b46678b4e2cda29dceb90cb20f0c3048d9b02c2093c19c8d611a9a14246d18b33166214ec4d5884500de2d0459d8b3909fa39ec732800b0c3e189c1a88b3f1e762cb417e866710e6169c6ed863311ea3bdc02d85a11d8226647b48f4b0cad199e5a085a7166d19665a086590cca2cd432c8b33165a2cdc44882b71661199659f8eb90c12366c0b0824f0672376c46b806f166a2ccc5968f69166e224459c8b3b09fa39ec732800b0c3e189c1a88f3b1b46358417e8665166a2ccc59b8891056e2cb2332cd4f0a12192402d8ec1133216843798665166e1ddc0cd8ef710562cba332cf4b0cad19662d38b408caf16dc59e46499b5e36e459a88f513da236a127c609049d16ae44782810892267c1ca8f61095f12bc2d544e19d722cf42af84e088f33d2c23c85008c8301ec0be440d9ec23cfc7a7840c89c3233c1a8859689ab3d3c0958f63095d103620684d488bb020c79f8f4f1ec60e14095834909c23d7422e88470fdd0bee02d82fa8b2f3b341be85968c772764208462f8c5a260425b862e8bef1cfc2fb462f8c723b041ca89310c5d0bee7608ed511063cfc214874309860d2417d45978c56165a317c12b111e135a286ce651d9a2cec02d8e6f06f20e741a783e90a1918a611185008b3b0e542ce433382e227ea0e4cec1126106d64898f61098618b444184b71e7e11247a78332824b04940e481b4827f04fc1c746078f8a1342301c60f04b90de63ac8379010d104644a839d06f313f41bc40c785fa3ce2062c0c5018d102e4bb840b08222d322fbc6430941000e7a58f611ec63d647ad871f1e9e13c40014597896e165a2fac4c90941173629e879a8b6f0df42d4c62d12621436111850c8a0318e428044f5872a13d22cec4af02550bee17d812a827f1c4c3aa4139827e1c4c09c44d79226135a194c69b0651165e37c850c85f70bec17e840c8adf059c09b856e8abf39ec59d862713e21d5a1e4c3e91daa12dc1e4850d8c72223c280c39509ff244c27ac12b09af3d84257c4c3069109d62648eed04e91286775850088bb195c7af44498eda18ea214c76d1ea51036427863a87fb3b6c77843e99db218ba1e4ced91de1002e0058428872b3e4c30143859f26181a1a4cf9309e90d1604e855e820f079c08343438b16248a069c0d3166d0cfe2d08b40835b2dc40d6427784ee2cda19bc33f167901a60348b408103020459c43038bea2cca178c7bf165d0b4e2d48b3c812f205459b409387fa2cda008c097012500360068010825b1a7c096421984322cba160c97510e908fe11f8b3480bb07a402e42bf85160d12053c0a70b390ae63d288ce85170e3c3dd417f91261a540bf413982722642144c17110a1016e59c8e6500b509de58388990b91097e59d8a390581097659d8a390b6d08ee5a18af508b9022e35588930115084e5a187fb13c5081e20b8504840b027c3ff41ff8e421fb2063c0c70b2d061e4cc884882ff183c380878282fb2ce421c834280832d042d3804082d325cc3c2412d8ee62152072c2ef0729035e237858905de137426b40d38d9613da03cc877092a05a411d406f9cca2ce459d8e7b09fa26ba032c053045d016e73786d6809b015430c82a680832d04596886d00de1fec597869500822cf43288ae3009a173459c8213167e1cf4435828900b6192433280a502521f2a02dc06f0ff62cb40208b3d009a2d0459786950b9a2ce41098b3f10d62664145404d80de010459e8ae3165a2cc40268a1900b601644688793167d016e598806f00822cf45718b2d0ca22cbc34a87fb10da2d04420887f0f2e26642e385c907ae035c0698171057e0a240c3891c809b18240058d4f071e17942148b411662054438e80411d6e2cf45968b2f0d2a14cc03787fb009a3bdc4368ddb1672399c18c89990b4206a42a185c907ae3e4c6b18171166a07d47b487930406142446b859f0b361a3c3d98757074639bc1a8805b025e162422a810907d1016e73d8e850ed101064cc8b2f00de016c59683cf009a0e3434a87fb10da2d04045869107ae05c459a82a70b1204bc03281050c8a01e4596886d00b601bc3fd815b165e1a5403280ab04be19145a0869107ae2cd41e7808b02e20a9c2dd802d025e16242a685cd0c521c040728b410a662cd42c4859f025e) (ReplayFast.packedGroup 6 0xdbe56e89990b72029c2b1897b0d950cd64ee84d6862f191c1ee41dd8b46077216dc64703c10abe4b98a1c84c309845a0427d8c960ff444782a10a2618b4441827c85433b341368643096e020c14acf3f09e909f625b876e836b0ff444783c911ba06d2130c5a7166d09467338e7b1676358413e8b3284370d3c4ee862883c7094410d41dd9ac216ac59941579672234454c86dc808b2d044b78045168103b634a88970965024e66485bc80e328cc47e863e808b3ae466486091b36058412783390016368c04988b7047a157c1a88db11b722cd41e180ed06de01145848b2d0d422cf473d8b3b1ac22ccc3a38ddb11ea27645978cdf0c321f3c44b8a33079e02d4011854f123e21ec5988d4f1cce11743838e6f1d82078c1b7874716762ccc5978619008a225c43d8b2d0d423da47a580ed16122cf4519843906323ae46b08cc919be1f3c2a78ddb01262cd41e18d9b049e368c6d88db911ea02d422e8ec1079e2cc40aa846902ae1f0448f87071cce353c011860902c20ce445b88cf001608f42af83511cf616840ee8b3d05a20b2403841dd9e720df42c48537017e18b449886b7096a0e84111864b0992277c0ee41e39d9a09b41a7837d0b1202fc76a86b707420e0c4ef827504960a047b481b881270dbc0228b09165a1a8459d8b33112220143a380930cb61bcc3bb82b5165e247c3378a330d9a09820eec4a112261122076c36f008a2cb459d8b331672169c59780b583362c24415880d01d9024615782950d8e146a022cef71d722cf473d8d9b1992093c6d1860902c20ce46b08b33165a26642d3859b0b3e376c12c88d70abe0d4405a843906fa0e3446c83171d9a18ac0488b3d06fa3ae466486091b36058412785a71bb6096419c88d70abe0d4418b8ecd0c562cb41c680b506de207c2cf859b0b42266477b81571cf62cec6d18d611666224440282db1ed216e42a18b311a9e21e42848b2f0c321f3c2ef8cdf0cd2140c10088cf0df2223c14081dd11063b5476081e31ac2142459e838d087223646cd824f1cf6368c599850307120e2c6ba8d77126602141e587ab0f5a105430582a1066a113c23680450749078e1c48e67071639bc49987150bb107762248f4b133d024659a8db1078636e45978cdf11ea1f3c1e788cf1662353c33283891d823da408a84b51aea35dc0ee80850796078c20a80a1017e2d3404885e0862f2cb459e80b506de207c1be8eb9199218246cd8161049e169c6ed82590672235c2af83510b42266477b81571cf62cec6d18d61166602dc59a8db1078636e447a88cf0c5a2cbc66f86190f9e225c51c83cf0a9e192425984891662353c23087c10a6e12d41c48f691d8224c4325888f11060a042248f4b133d045637c888f0502190c32a8ed5110606e2038c519167a10e42b9846f127a0b4414380fb077e04540388316896719ac37f874889171f3c10a43859e9618f47a78f63070a04ac3a0834888bb39ec7338e6f1d0a2cd41e18db11676366c1c483810b8a141a05bc8050f4e260c05b41b99e8210a47a584af037105ee257845c816f1d744b440b58b4e376c2d089991dee2cf45998b2d1ed2122c1be817b1d9a2cbc66f83cf1a9e3ae459a83c31b3633241278da31b6236e447a805b1d823b54441860902c20ce446b806f126209642af83510c5a223c1408b3b167213f473281571cf6358459684c1016a02dc2598f4b0ccd05ee75c8cc90c12366c0b0824f0672169c6ed88d700de2cd41e18da31b6236e447a805b1d822cf41be893104b2157c1a8862d1dee223c1408b3306de055c59d8b39165a066c73285a1133205b4172817b0cb2353c67086650e7e192c4418b3b1ed213f473d8d611e961f14333c99f0c7a11240dc84ef115d199659a83c31b62366c66484610b7919662d389990d2a225c06988890ce20f743608748898313043e2417b90e61dac2fc8a990de6253c0bd87310f51122e599836f02ae2cec59c8f69165a066c75c8cc90c12366c0b0824f0672169c6ed88d700de09642af83510b42266477b8b3d1b463584448880505b616e45988d4f0eee14242458ecd06fa0e3431586f9111e0a045978cdf0c321f3c34a83d70a061d9c43c805b1d823b5444185df040211247a5899e8bbf2bcc2ef44c18c12366c0b0824f0672235c03786f904b2157c1a8862b111e0a046b08b3b167213f47328e7b1e96366c4cf863d0372112432a84ef0bba1014260464992ca1e442f345ab905227ac23045a38832118229bcb2f0a2a032c38380bf070509f610a87150fd9031e44782810b56031c13e45118cc61af227ac4290893112427a45038c9207bc44f8791057d12d673d8b3b0dee08521b7c36f168112be7a5863c874b006415185e084fb3cfc214827c86df169c59b42fb8a0e1cfa13ecf4b0b4618f47a783951ec612ba0abcb4112322cf40ab827d16822ccc5988b2d0b4e0f3c597427d967e15cc342415782ae09f44068b3b16662cb459c819b05f620ac59742fb82ae09f45998b411d72366c1278da30c12058419c8805116e002c11e855f06a236c46dc8b3517f23bdc2d08b2d078633245978cdf0f9e0bec2d383ce85f73ae40378d9b1a9e179c3a2805b1d823da410b42278a2204642b9828f044d09f65a085a7166d085e79d8b3f1e960bf432b41579682055c2d08b4282af2cb40ab8699167a2cfc2b98b33042e)) (q (ReplayFast.packedGroup 6 0x201444882b716821bcc5988159064a11b629888e8882b39bc37c8e85111e260441b829488233b04201c64b1262277c14a43c9810e165c32e83c887e7169c5a043819cca39bc1c042c988720b2204ec197013a269c1dc432b80ba0caa1c0c8f30f8a0e2a19accc906690d6e596869d145d0bee6cd88f31302007c48382fa866b366c4a1801f11ce1f8419a40f5999203d4596435799922cb45978cdf09150a563168883096e0a5219ac7c504290bee4ac850685e333241f98b2c85ab1a8451a878d0cfd09866a78b311b5e077459a425f912a0e741b587a284a3007c48389a8849b0f0c47a85a71bb503d65978cdf0f9e1832022c04512de2d02041c8451172082a022cb410b422cb41308083100a2d0459980450a762cc2022cb2d008a03d459c8b3304c22cec0cd8083100a22445a089990b721ddc3ed824d107215ac597424d9666098459d8b2d01ea2ce40cd80451682020c44888050b721ddc3ed877b1332169c50c8b3f02322cbc34a856b01a6177c1eb886508c61e74461887904d60b541ab878e81eb020c07a8b33165a1d4c59d41b795ba20ea07acb410b4209840418805168201145998b2d01ea2cbc34a856b0b4e26640a0c0a701a503d67a58ecd04c2020c4028b3311223da45a08b2d167601146cd8cc9049e368c30481610672358459f8f3b08de0bf459787cf0d2a15ac2d389990a76166c2cf88891bb60e4c28b82af1662353c147825911ae3bdc08c835b0a1206442af8eb703aa0d4431584b70c720e54095834909863d84489888f0df2233c66f8502819b3b040754083968216845998261165e225c59686951676186402280831672066c066896d0a2a28e4381870505ce19c407a8add082a20e43318b050b060b0c4e38aa304bd03d60418b39165e03347a58b2d16760984022851310663bdc73d8d9b1992093c6d1860902c20ce445b8b35078636c46dc87cf19be18343a289d900b60de4005823d0abe10447b48b41167e3cec17e80eb1d861cfc23085a71bb503ae4cc85a8819b26645968b2f16822ccc0758b410b4e39ec6cd8cc9049e368c3048161067222dc59a83c31b6236e45968b2f0f9e337c306874513b2020c02d8e651cde0d3c005823d0abe2cec208826d008a098459c88331dee223c1408ecd09fa35842a78b331ed2376c1e784611a9e1cfc7618ed501ea3d2c06681b9133e0504277844881eb2cec59c88331dee39ec4ec8b3f1e760bf47a5850c81d72cc42d383ce819b3b3417d86051105020e5968b2f16662d041268999165a2cec02282610e8e2cbc0418b3314720b9c338896d0d2a03d47b48b351b622cb41308b2f0d2a2ccc44b8083008a25b459d8a3905ce1d1c6ed83cf1a9e39ec1e18d9b1992093c6d18db90f9e337c306874508c20e243048161067222dc4ec8379001608f42af84110a2618b40db8add01d63adc7a584b309121f045a081550ce218644e484ed06a6159c5288663082a1a8c3d88103019a0a3c07d8f39011e22ca126cb310b4e0f3a075cb3b165e28e45968b330912011428987cf0c32337c1e18d9b1ac233247608931111e0a041df864b096a09444df87150a6e03aa0dbce7b1b3633241278da30c12058419c88b7166a0f0c6d88db9165a2cbc3e78cdf0c1a1d144ec8b3b008a020c13087471bb611841c4837916823da459f8f3b08de0bf41ad8eb71d8226645998b2d165e2cec51c82e70ce225b42898e7b1992093c6d18db90f9e337c306874513b218240b08339001608f42af84110d2a3d2c2d480f59dee28243de83a5015a1112066ce7b1992093c6d18db9165a1f3c30687451cce39bc7428d610a9e2cec5998ddb079e0e046a7837904a23b0c2d4408396822cb45978b3305e2266473d8d9b1992093c6d1860902c20ce445b8b35078636c46dc8b2d165e1f3c66f860d0e8a276459d804504c21d1c6ed84611ce20e241a78ecd001608f42af841106f20fa412682811e960cd459983cf1a9e2d040aa8f691ac203d4407880d055e3bdc0668b2d16760114597826116662d047b48747166a055419a8f4b1b3636c41e18cdf1cf633241278da31b721f3c30687451bb611841c4860902c20ce445b89d91ce20d3c1268ecd001608f42af841106f20fa414080f5101a203c1578ef7079e353c28c8d6105fa11bc08c8639072a04ac1a484c31ec2267c0418eb706fa0b442b9888309723b5426e8ec304a212d40cd81b70f3a25643ed8510819b3ce4489863d072a04ac1a484c31ec23d8c7ac8f5b0e3e13bc7a784f1096a3cfc066849085e32cc42d383ce80f301e40e88a2d05e1020e7668ec11daa220c041871b0806190c04284b481eb2b7459788970d2a145c1c98543060a029c43488790fb603f42b38105093611b407a8f390a0109365998b2d079e353c6ed8ecd0f9e2cec664888f13ba3bdc05a825081eb2cbc7ad88770f8203d4126446d858e23c42fe43359d9a39ec6cd8cc9049e368c3048161067222dc59a83c31b6236e45968b2f0f9e337c306874513b2002c11e855f1676104402282610e8e376c230838906f20fa4738834f16660f3c6a78f6916822cfc79d846f05fa088c1ad8eb71d823d2c31c845d072a3bdc58480b50256094419a445d9d9a3b544cc81b4882b203440783cb82da06da1dfc51311061dba1d2c6a11412165217dcd9b1106020c7708ee30e36190c4f4838305f5) (ReplayFast.packedGroup 6 0x267c4cc84488be7135c21bc94312661c5421b439196862b744b689bd0721178614083be84232cd44c1821105b1176e5998589025e035c023849e8a033b0411185a30a011766111805b09ff18e476083950b4613fa2e5c019126617c210bcf4b1e76085c28985a88b2b165459745c9933a18ba2dec2f70a7a1332288cb33025e1624288409f813e03fa2d8ca151301104e0b684128b5b16845a0429f967633245968ec11d863ae439f815708c2353c2f34291965a251c14f8467052116ae1be89de8b473b341be87268b1f2cdc40080d2887f192c4ed4373887e163c1b9455586fa24c2279c37d0c590eee08985b0876f25ac1dd89ff076d0e066cd8cc907010cd619a89431bb609fc1d044df89be2cca273c67f0b95137e0df8051036508665968b2f0f9e337c6648da30272086226ccd4f0516366c28181a686b72cbc51886ee85772ce45988a9905d20aec46289ce859b2cb4598887316721bb40ab82cd0d4a2cea166cb3115322cb42fc835b144a0b3221ac7e701a90dc61b887f4883735345988e65167217fc4a189330e4210da00ac0150811106658486a90fe1102659a801d0d6a2e0c4a04315856e216c5a142b7856e2cfc18a879316610c5620482b7165e2cb459f8095166e26643ef8b3505731624163812f168201a418a82b8882f332466f82f109a10cb659a83c31b62366c6648b2d19be243c2f3895d0659104640c81928813169c5a04403965a1a5443985f284cf2cb45048267055d0cb66cd89810e72007c483841884cf2cb459b8695101e25f42e4414d91ce099c1ba40618a3a04642d68b3d05a215cc19b87eb08b619e41f883f508360534279819100c10b2659e82d105910c5629a80a303d22432146cd9b166a36c41e185a284fb10e41438434831b33242d54095812a2d0c2d08b40812b2cfc15b8793065a0f0c59c828d0b7a2cbc04a88331dee2cb43e78b3f05fa13f473282b71e7633243048d9b093605845988d4d031a0c545a0838f082e36c44268f4b08de14cc0718da31ed214bc30f8e7b1b7222dc0b386271216376c44a88f519be016c2f3837908c21cfc76189990b4209f42db8eb6865b0a342de8b2f012a2cfc15b8b350f260c52193cb350f260c564498b2d166206345a0841708de14cc29a852e812b2cfc15b879301290aa6112822d0fd107162ed8b34813b06b415240959cca18246cd849b02c235341c783390c3e368c59685bd166221cc75c8b3d165e1a5459c828d167e0bf427e82b71e762d047b4846f1332169c2cd83d71bb60f3c29d8b35116e3bdc088875706a20c9c75c8d9b199235341c78da30c12058419c8b41165e2cb459c828d0b4e16f434a8b3110e626641eb88b71cca376c1e78d630a1236c46dc831510c639bc24d861f0eae0d4415b8b35025e0f0c29d8ef7175e16842998b3f08de3da43418b3d0ae61f3c17e8f3b012a105c54f82ad15260aa426f883502d614d43488681115622640f682e519be139c00085e70f3e1184102892100323b041ab8402812b2cb459f82b7051a2ce459785bd16622d047b485a70d2a21cc4cc83d71bb60f3c6b180951472169c34a887313320f5c59a83cf0a82166c2cf8baf0a6611bc3418b3d11f61e74172809707ba19c41c98129106a01342dd8573071a07142a5809d0d86102204ac53b1dee168475c8d9b199235341c78da30c12058419c88b71cca14245988db11b720c544318e6f0936187c3ab8351166a0f0c59e8b2d165e1f3c59f82fd16720adc79d837d01ae025466f808507160d5c20843279d9a0e341968589064e39ec22a82f70d720fec4a4805108a6240426c84db02d61552208c92108211716190875e8b7b2cdc2d38b408b570cac3e245a38c0e11822c1c6950b05035638080d48b2b1c044104583912619a22a7c695102627ca29dc6830d2a2c242a0882a8a6f262451140d58c1e0352258cb2d0d2a21cc34184b105ca1fda29ac16702b2218228dc683161220ac054864e86132ce45968b310bf20c22221cb350b121ad220acb3b05ee11541af428d856e0a343c98b3e851b14d459b828d056e2cec59880e31681081659a820501fd0a3614682b7167601440bb8b40864f0df459a8db1078616846dc88f503f10ae65a0816300d104ee59d813b01fd0a361468b430b422d02146cb3f056e1e4c5968b3b167a0ae4597853516620a3435c8b3485730adc59f87930a6a2cb45978b31167e110c59d82b7168211bc146894916690a364cc87de83f30ae420a416f967614f4029832702dd018659a828d03f21a1c0304191966e1f1c33688051126054c0c8441d8c122cb41c7813f1006353a20cc64d0a0d0cae6cd8d4d071e368c59882bf04120c5647a84051b36236c47a84190cbd0ac659e838d0ae6208c15880fe822f044459e83150ae6014c028879f0656023c20e81170fa914460dd8a4289eb28c44bf8a3689bb366c4c08739003e021428344d799be39f44148334898339f43f187230175025659e83b9012a0fdc1c681970c350ee659e8573012a0fdc1c683b88973366c4d5808285b70abc40782da88db0ef42368b4089673bdc1b587590b523b044428eb68937058400542b796820adc2d08b42856f0adc0228b41006a2cfa248c6010b6d0c5e18b80d2831f0a3c439818e891700f41b3834687e7201444885b8856f0fcc59b8999167e01145998b2d166a))))) (q (q (q (ReplayFast.packedGroup 6 0x101c5998e650b12050c00a8eb70fde3bdc7b4879302d505d67a58035133e3ce40bd417399be33245968b2f0f9e179c2308e65059e2ce20b5cf390541050e2cd8b330a660544203816a80672cb44cc85a7035a00cc2398b2e806702645988b2d0b5a183c0d684e5168626643d3875d0065030639d826f0382142c0904033966614cc4b68b3d02a227044e18af5100a2ebc4cc8b2f0e9a1a54449866d0e0e050c4eb85b900aa03040a381b304221e6c11b82350cc6089415481bf017e03fc2a9821d02e605d4177808f0a0a0fbc4538425006506b67328b35165a16b430781ad086e0f0c2d38ddb1b6202646a7838f1b36368c6dc88f51cde18240fa88d7105a179400581a90eae0e745d789991dee2d0c59c8b2f19be1a541c288970cca024c59d84c10912229422a853105ee00fc3c5813d07fa399459a8b2d0b5a183c0d684370786169c6ed8db1199202646a7838f1b36368c6dc88f51cde18240fa88d7105a179400581a90eae0e745988cdf0cca22945978695112e12245d78b3916860e1459d853108aa0bdc01f813d0c5a05dc02a85150dfe1e2c04984c11cfa1f3c4cc8ef70d720e0c4d089431d861554308888f1ac20a04329888305490ff675b8ec11ed23d2c01a8f390b510a967a58035081906b659a860f133216b45a18b2d16662cbc34a83fd0ff62b7c4d68849054a120c0d643fd9672358c6d88cc901322cc4599871d166a169c6ed8d4f165a2cbc3e78cdf098e39941c785090f6639bc490860903ea235c41685e5001606a43ab839d114a16244cc8ef70b5a2d0c6cd83c3002a268c76183fd16663bdc20387ef0c222cf428987931e7215f21fecb3b1cf613f432983fd111e186c77b837d11063d2c7b480ce8c372cf450c8add11a2144c4b685b51ed21e4c2ee8f39052918461be81e31e7215f67a58f6901d51566325843f019d06de5a18673036d13965a189990b4e02da21bcb4315be1fec4cc85a7109215f447c432186421bc407d4385833605b41728658859f10dc1ab41e3823205240f182ce83b33d044cc83848133026459685ad16862cbc2d383ce8133169c59685ad16862cbc04c89990fbd02660ec8b330c1e026459d80e3167a0e3408b8b3482d70e3422a816b166507662d38b2d0b5a2d0c59781d913321f7a0eccb2d165e1f3c6b182f119be02647668cc90c122ccc09f85e5001639942d38ddb0352183c0208d9b0672235c3ab81571d720d4459e837d0c56368c77b85ad166a36c41e18db909a223d42308e6f10c623cc37c88ef111e0a040ec838d022d076639f86430caa3d042148999070905ae17b812f122217c431a84e5077504564cc8114822f11545998539064a14fc17a82f7025e162424089a5099a05ac02981b110be0ea204cc5a7165a16b45a18b2f013226643ef4099965a16b45a1860f0b4e2cbc59c809916761a0c0b68157167a0df475c84fd1cca376c66486091666358c09f85e50f9e337c1788559100e235c73d890b133a002c0d48757112a3bdc308871d0f66016c7608b351ed22d0c172869516663bdc7a5861b025e1e4c07e82d91e72076408b80ea8c2336c459a8b2d0b5a2d0c3078b2f16722cec7b484fd1992182409f85e5001639946ed81a90f9e337c1788559100e235c3ab8e7b121622540ab8b3d1d72267430883c31b36063420b805b08c23b0439f864b087e3d2c067411788861772067c55509e6223c140844905fa266479c800281332cb43078b2f0d2a21cc2d68b4301322014449888881332ccc04c8b35080e045c59685ad1686183c2d38b2f0d2a2ce40b6868305ca3da443982771666038c75c8e651bb633243048d63027e17943e78cdf05e2156440388d701321c743d988631cde2cd400581a90eae0d4459e837d1dee186c35c812f0b1203f406782831d82366c2838920822f2cd422a8539064a0bdc097858902de16f41af40998b4e2cb459785ad168602644cc87de813333243048b331ac604fc2f2800b1cca169c6ed81a9165a2cbc3e78cdf05e2156440388d70eae183c0718eb906a22cf459c85ad013206344318e6f1b36353477b8b351b620cb41e184171d8211842aa888f022e2cb42d68b430c1e169c5978695167205b434182e51ed221cc13b8b3301c63ae46ed80991cca1f3c6a68cdf1ac60bc40c68e6f065a3b0459a8cc90c1204fc2f28559100e235c431800b03521d5c1a88b3d06fa3bdc35c812f0b12033a08bce7d0836192c59a809901c62cf41be84550a720c9477b82f70d7205dc01f87ef1ed2045c79c8999052916f659a85390bde01ec4fc40cf965a2cbc34a88731e9618942de8f3901d63d6c38f85dd151609c4067888d0e2118a654c85f9168626643d3898306e31d744398371168620143ae83d2813321cc5a1873d0506026442e461b9666054443987710e6222ac45181c30b750ca619484128c230a0c209460f9682169c59b459d9e72165a1f3c3f7071a0f9a252cb39153223142524397980e159a191c397064510d62fc8434800713cc2aa84b7111e244c31e80030b39147e59e8add0a3d18364478281167a0df475c8ecd1e96112427782630e7e266408a440d933e3ce420645f39ac22ccc7328b391cfa17ca2fec7ef111e23bc2fe4607922a1e2a1bac01f11ce0dd40a6856d0fd225ac08986108c0b2b7446887db0c8e016447688ac8c03223c2fec2810893) (q (ReplayFast.packedGroup 6 0x24c59e8b4315ba2ce450c88d100b205ec053cb43100a26642d380a712d105ee5998099166216b45a18093167a2b745968b391432234402c860f02022014597889301862ccc2d6860f0202024c59e8b4315ba26640038636818705441928a190cc602f42dc85ed0186161a0bacb431332169c05383c0822b26645a18a1915ba0dbc3ed86630ace162c3024093965a2cbc080860f0d2a224c049886d10e1024e5968b2f0c1e04042d6817501262d0c2b58695100a169c4cc821c812702646a78cc919be2cb459787cf1b360afc7328609071e1794005828b100e187c080890f06fa16b40198ecd16623bdc75c82371d7205d404c8d4f1992337c5968b2f0f9e366c15f8e650c120e3c2f2800b0516201c30f860f0202243c1be85ad00663b345988ef70b4e376c46b84d91ed21d5c43183510df218ac447828103b236bc0498115165a0e343078b2f0d2a0404449845505ee05d419282ff0ece082c04c8d4f1992243c6cd8b3119be16b40198eb90c120e3c2f287cf0516201c2d38ddb11ae1364732800b0c3e1d5c1a881d91b5e024c766837d0c56218c37c8e6f1ed22ce477b817b04c224844778f4b0c01045626088ef1d8207d413085f3022908de02286230e3a1e4c1a884b91e7218ac03784b70df2223c0fa88ef00b61e642d38dda843b0c14053858e82f72cbc34a889308aa0c9417f876702f5082e59785dd0f820fdc380867683b339944318b2f11263da434a8455064a0bfc3b38f4b165e1a541c68ef7006a05ac4cc859c82eb02646a78cc919be2cb459787cf1b360afc7328609071e1794005828b100e187c1be80331d9a2cc477b8b331ac6069c4cb8e6f041620b43ab839d0c5608740198ecd06fa332430480991a9e0e3c2f28cdf165a2cbc3e7828b100e366c15f8b31132e082c0d38e651cde20b4005861f0eae0e743158b3903b22ccc38e8d630b5a040477b85a70286376c6d785e9114a248437c888f050207d438484d71e9605d210ec05b069e223c14085a70e3a2cb459787cf19be3bdc2d68cc91bb6098c24681f482eb00cc77b85ad16862cb459c860f02022cbc4498695071a08d42c1832702ea3ce47b4821c846b2b6454a82d682f73d2c766837d0c561be47b485a71bb60e345988ef70f2605ec79c88ef11e6118420285dd043b26642cb41d980663b3477b8b2d165e1f3c04c8cdf1992069c0ec805b11de3ae4760837d1cca18246a7838f0bca366c19c82bf1662265c1058e6f0822002c30f875706a218ac6b185ad1ed2031e7a5837d1d9a1be430680c71bb507660198ecd1cca332404c8d4f19be2cb459787cf16623ae40d38e6f1dee2ccc38e8d631672169c6ed8263124223bc04c8b310066050c6d7860f0b4e376c1be8ecd1cca33243048d4f071e17946cd833919be2cb459787cf057e265c10581a71cde104437c800b0c3e1d5c1a8862b1dee223c1408b330e3a358c1c681010b5a3d2c4cf817b09ae190c32a81d883eb3da43c98f39133206d20bdcef7111e0a047a58b2f11261a545988b430b063da43c986011e7205d458281b482eb2cbc7ac8f5b0e3e08045458a3d0ec105ae2ee87c101420fdc45d8468820300cc307810100822cb44368b2f0d2a2ccc44b88708203399466486090132353c1c785e5001607d430f8d9b1b4622dc3ab8db11b722cd41e1803316623bdc2d68b39165a2cbc66f87cf0bce1d14737882d073a09b44cc85a71bb61184490834f111e0a0410e816b08aa399459a83c31b62332404c8d4f071e366c6d18db919be2cb459787cf0bce1d1473780330c1207d445b882d1672169c6ed846112420d3c2f2800b0c3e1d5c1ce826d1dee223c14088a5175e183c4cc8ecd0b5a14c417b817b1ac2040473e803f02e63b0c3848ed502ea2ebc2988455165a16b430780990066399459a83c31b6233246a7838f1b36368c6dc8cdf165e1f3c2f387451cde18240fa88b7105a1794005861f0eae0e742d38ddb08c2229459c89211dee0d3c447826d050205ac0bd8d6105fe2cc40aa889713321a540d641759d6e190c0ba421d808a1cfc3848f69036a1e4c79c41b59e7e10a425783951e961352080cb2d0b5a183c04c80331cca2cd41e18db11992353c1c78d9b1b4636e466f8b2f0f9e179c3a28e6f0c1207d445b882d0bca002c30f8757073a169c6ed8461114a2ce44908ef7069e223c136828102d605ec6b08455175e0bfc2988b3102aa225c4cc86951d9a2d0c0cd8f69035a2cf475b8a1915ba234476080591daa198c7a5803506de3ce440682e5036a1e743ed86bd0e3e0f340688100835b3da417b8b350b12115477b83c31b6233241c78d9b1b4636e466f8b2d165e1f3c2f387451cde18240fa88b7105a0d3c44785e50016187c3ab839d1d9a0df435c83e50b96029405183570aba0c8476186ff1e723b542ee829482f70bdc2988b350b1211542cd859f175e04bc14d817b165e225c2cd859f13323b345988ef716862ce40cd8f690f263ce40d682f7071a114c23c41ad967a3adc50c8add11a23b0402c8ed50cc60dbc406879d0fb63d2c1e680d10f8206d20bdc177007e0d7c0d5825282d7399459a83c31b62332404c8d4f071e366c6d18db919be2cb459787cf0bce1d1473780330c1207d445b882d1672169c6ed846112420d3c2f2800b0c3e1d5c1ce8ef7111e26647668b310b5a268c7618ed5166a) (ReplayFast.packedGroup 6 0x1e2c3f78915080a149a002c005168100ce447860105020bf401940959d721562019cf3903690016596860f00661a842d68b43161202ac04a87fb000a169c47c40ab965a16b40198b430c1e2cbc00281d90b5a2d0c019800516722cb43078b2f0f8602ac06b8b09100a066459e86a1112e118c19281cb039e198c22a838d0726283429882f705fe00fc1af8767042602b44818987118a28dc36f8599021e044c0e34213965a183c2d6803301562d0c5848b2f000a2ce43e181cf0b4e11120ecc1cb1675071e0e3826a839f11541928b43165e201444b86a108f60bfc3c486c11111072e59c85a7016906665a189730b9e0fe207bc5890a620bdc01f896081572cb43078033000a2cbc44b86a1015621b443840e996762cbc2c4853105fe1e5401f80a509a6073c2ae40ab80662cbc2d68b430396261c3078b0901562ce459680ad146e28d4002807114a2126407c8a0d01d22cd45968b390b5a183c019800501ae03e40e5800116862cbc056807102aa02cc6b0849905f2261c58480ab146e0af42188b3b0a6200fc01a8f3905fe16247328cc90c12366c24d81611b620f0c36d861f043222dc3ab84a51a9e36e41268e7d1216097c7378ecd112e1f3c66f86a106fa1e542e583e709a602942c9810f04fe15744528921066a376c37f8ec308023da40d740e9967a147c56e80e906a6066407b849d05d5072e5968b390b5a183c0198005165e1f0c5a18b0903b22cb459c85ad0c1e00cc00280d7166a03e45978b4316121a8444b87c305ca118c2188a0d0a6e072a0ecc5a70889072e59d84550152162429882f70c0a00fc59e844d0be103e659787c316862c244bf8a310eca240c17280f916862cbc51888970d420f74338830b111103e62d3844481af2cb459c85ad1686183c00280331662129420c8b2e8177169c6ed40059666183c00280410b5a00cc5968b431672206c59d87fb0a66148c1928b2f16860104584828309ea169404d80ad122e084c0ed8b3e800b02ec06b8033000a39ec7328cc90c122ccc6b1813f0bca002c6cd83390c3e2ce459d84fd0c4e1c7418a860f0b5a1edc7668da31e962cb43508b43161228345978cdf05e208dc3e7872b01f212e44c38b3d1d7201bc7b487930a360df41a884f30df23ce40d385d881873b3459e837d0df218ac44782811e96165c0da8f591eb61c7c2d888ee8177183c0028b2f1126035c2d68b43100a0c54599803316722cb406183150c1e16b401980050f6e11541928b43165a1a8458480d7165e224c3e78cdf05ee2ccc2998f4b1cca33241c680bb062a183c2d687b706fa399466486091666358c09f85e50016366c19c861f1b461c7417884b90eae2cb459787cf19be3b343508b4316122ce4506872b0a6e08dc07c89870c9e3ae46a781a706a239bc13688630df23da40728793039502ee1aa80550ece082c05d8b090b4a1f7a05dcd4f034e1e4c79c8ecd06fa33243048b331ac604fc2f2800b1b360ce430f8da30e3a0bc425c87571cfa242c12f862b1cde3a145968b2f0f9e337c0a18daf09a23d2c7b485a71bb602ec26b821a81872cf436985cf0185072e4908f390a0103965968b2f0f9e337c6b18cc904c621f46ed40d7800a183c2d68033165a2cc45a18b09165e16943ef4005966614cc596860f00661a842d68b4316122ce45068b35000a054406b8b35000a05545968b390066283430785ad16862cbc0d98b2d166a001459984070c1e00cc2d68b431672206c1928589166a04bc29982f708aa05bc2de835e81af2cec17a8b2f01f21cac29b8b3d130e10c42cf859b01ca3ce423780d70e6a176c0ed822711c9039659685ad1686183c59c8b3b10363b3458486a116662cbc07c8b3d06fa2cd41e18cc90c12358c09f8d9b1b4636c46dc87cf05e2337c26887451cca179419c88b71d72218c37c84fd0016187c3ab8e7b12162254136805b1d82168c1408ed5141a1cac09785890536110c7b481b508f21284227864301ca1cfc24f8951051906ce59982f5022e228405941af878a18ac37c8ed504462754080c4a10369001618a8b2d0c1e00cc3508b39141a16b45a18b3110e62a64080860f00660c541668b3d165a2cc459c84a5166a16b45a18b2f000a01ca080cb3b11fa0c243b8877310562cba039c38d022d00165988a99165a21cc5998b35025e14cc3508b09141a25fc5188765120a0b943e988430b120c0c4338247008e014c039800500fe0c6c46588a6806700cc04a81010c1e2cb44368b2f0d2a224c438417b90da2cbc34a889310e104060808b2d165e00cc04a860f10da225c34a887082032cb45978033012a183c2d68b3f13322cd45a187fb10da1a54599868d07262ccc59a85330bb50266298874e81271a544368b430ff6224c4444039966604bc2378539064a115435c83fb00a20ea401c81b3035e05c40e54033965a16b4307810101262cf45a18add167228644688059014e16b430780990202024c59e8b43167200cc0ec817b1d6e2ce459d84fd1cca33243048d4f071e17940058d9b0672187c73d862706a2368c598860f008a1c746b18509097201bc5968a191dee16b45978cdf0f9e069c02d8ec11ed21e4c79c82371e96117211bcb2d165e1a542c1849510ee1f042ca89f5145a28f433f41d9967a2b745968a1911a20164020865110822ccc198879682f72cb42d6860f0202))) (q (q (ReplayFast.packedGroup 6 0x1f3c17884d10fc639bc260834f1d72126c0d4875706a23b3443183e91dee3d2c4778f690c0100b65968b2f0f9e337c0568999001225bc002855b167213f466486091b36126c73280d31bb606a477b8ecd02c20c547a580c70432201c46b87571ed2030c73d804512161c743c988951e72045406380ad018601143c98f39167213f43048d9b093639940698ddb0352058410c880711ae1d5c73d890b112a1c747b48999165a00140f68b2f07261a54004896f0ab63bdc766831510e6055c1cd87df02522cf475c8d63166a0a9c2dd837d05e2227c01684350f1607e208acd4f121e1364737805b04da14341a7803311de1c2450c873f046e141a061cf69199218246cd849b1cca034c6ed81a902c2031c10c880711ae1d5c7a580ad13322cb400281ed165e0e4c3e78cdf175e00244b7855b1dee0c5459c853111d23ce40618695133221cc0ab839b0fbe04a459e85111669030e6a7890f09b239bc416839d04da12dc0618a1901d62ccc6b1871d071624841a7888f0066244c384863d072a04ac1a484c31ec208dc59a8db10229030e7328e6f1e962cbc34a8ddb16722cf475c88630186165c2678f591eb6125443b84ef0e3e2a2c28389f3147a153a08ac3c3042903ae34a89990336145c44b8114818f2cb40568b2f0d2a1f3c66f8999001225bc002855b167213f466486091b36126c73280d31bb606a477b8ecd02c20c540f68b311a9a0cac439834102ae0e6c3ef828b1ed239bc19c8b3d1d72358c59a88b7105a1044196838d0eae22541f488ef1d82045c06340db8b1208c41f140d3800a09ec056cb370b4e2d02004c009015a0c540698b350f6e16845a040d3965a02b400281e503da036c00481eb167203ac4818b4113ee109c18e8b2f168618cc58486a1112e034c33881e10d820bfc37e40eb800a0c54056800903d62cb459c8b4303da2c244bf80d70d4228344e289fc81b70cfc06d8b3b16822ccc0568009062a00143db8b350b1207a40f3812f05e605bc07d40db96822cb405680091672206c2d08b42819f0dcc59c40959b36260412884c080132d042d08b2d015a0c5406780091686071c4cc80b680132d040568009008a036c0a8871d16722cec27e8e7b199218246cd849b1cca071c6ed81a90c4e05846b1813f0672235c48588951b462d0c18a816d019e2cb400281ed165e337c17887cf0d2a224c33a8a390f3225e4737805b0c2a021c0db8b3d1d723b0404a873f0716353c2fc8a9910c21dc435d82d90fb20c1c17488cd074e1abc116804c81b702b40048b2d1686071c59d8b39019e2cc418a816d0bf22a644cc837080132d0c0678b2d015a0c540e38009133202da004ccc90c12366c24d8e65038e376c0d481611666358c09f833911ae1d5c5a180cf062a02b44cc87a712da3ae41a88b3d1ed2036c38e853d001239f46d18af51dee00140f68b2d165e337c17887cf0d2a224c33a87df0f32275c0a98d4f10c6137c1c0838b09e61e4c7608f390aaa12dc44781b5087e135c4a18daf1d2208cc1168231045e0d341a5812307dd036e06781c7015a0c5459c8b2d0c522cc2004cb2d000a0c5405681c7019e2ccc075853d16662d0c57a81ed16722cbc5a08695112619d451c832502a225e42b089fb045e249c496893901b600240a788cd0b0a1d6c54780bd0fe6061a075cb43167205b459885f9153226641b840cf81d62ce459d8b43062a05b459680ad019e2d0400281ed0cb22cba0b9cb43143225b456e88d113ca035c34d882681d7001418a81ed16722cb4075899903b103ae0e38ddb199218246cd8161109a235c5968b2f0f9e033c5a183cf1662337c6a7890f09b23994737882d167219944908087093606a43ab839d1b6202b444b86950912001459a81e703d22d041978f6907863bdc18a8f4b0a620c8479c80eb16862cbc1e78b3116822ce40e58b43070a2cba075cd6101d62cb459780cf16862ce40568b41070a0c52075ce7d02e63b0c1098eb91432144c4b68add11a203ac2da87c08427192c4cc800282673ce42e440cf800a2cb459c831503da084c7b48b3902662cec27e8b35078636c40e38ddb1b360c5466f8b2d165e1f3c7328b33199218246b1813f1b4636e447a8e6f05e213442308921053e1cfc73d8161109a235c41688a5093606a43ab839d1dee025428981571e962cc46a7871d0ca6220c06742139332076204acef71ed23d2c04a413396820014596831503da086c0998005166a07a40e38b33165a2cbc5a182131d721bec0e58b3084372ce44cc81d8842739940e38ddb166a0f0c6d88d9b166633243048d63027e368c6dc88f51cde058442688d7105a337c5968b2f0f9e0bc42688461114a2ce44908ec10aaa126c0d48757073a13cc7b481331cfa00140f48ef71e962664019843f0836072e0b786ea82672cb459c8315000a07b44cc81d9166a2ccc097800503da0c544cc8b4303963ae44b68add01ae21242c584830265072e59c8e65038e376c59a83c31b62366c5998cc90c12358c09f8da31b7223d47378cdf165a2cbc3e782f109a211844908ec11ed202b400283151682266451c8161109a235c41688a50d2a126c0d48757073a079c0f48ef71e9600d417a86b91e721d7c2db8171039507665a18b3d143225b4468839101ad072e37785dc838f001413d80ac81af2d0c1cb8578815b2cdc2d38b408157) (ReplayFast.packedGroup 6 0x140f68999047605cc59a8b3f006a2d02045c08b001202040208b33000a07b459689990daa2cba045c08104f60012040cb370b4e2d02038cecd079100e601c8b4080df22d4346406599920e3c596890f09c500e62d0803880b33b341be86f8807300e459685a716862cdc02c8b3f064a02641f98035166900e659680650b4e002459b8059167e2cf400281ed165e1a5401c40658b4e2cb40048b37166a024c5974059965a002402c8b33000a07b42d389990daa2cba02cc00500b2019413d8b2d001226642398b2e80cb169c59b405980122cd400281e5166e01045a18adf03da266442484830a7d00265a0800912dd00b604a81dc80132d040328059001200b459d8b3910662cba032c5a7166d0026004802d00b22cec0328b2d000a07b418a8b090d422ce447e8a0d165e225c3958619146601c429b891f0196261c048400980122cf41be8ecd1d722ce402c8b3b09fa39ec7328cc90c12366c24d8161008a358c09f83390c3e189c1a8862b1b4600b40328b09165a1a845068315165e337c17887cf0e5614dc4c380ad0e3a12e44d5806f0df23da4040864f1a9e069c02d8ec10b463b54140808b00122cf41be8ecd1d72016466486091b3605840228d63027e0ce46d182f1165a0c5459c802d141a2cbc59d8065161214dc056871d097201bc37c84fd1cf6399424d861f0c4e0d4431587cf19be1cac4c386a1135600147b480810c9e069c02d8ec10b460a0476a8d4f03e607d407285f68117376c1c5873f0c86128402c8045000a156c0fa408180123b3437c80450e3a2ce459d84fd1cf6399466486091b36126c0b08d63027e0ce430f862706a218ac0028b2d166a36c40f283c3144e376c47a8d4f1346016c1258ec313ba3b541408275037101965a085a7166d01665968b39005a28340048315000a019404088d1011611545978b090d4209ec0f6855b15ba25cc06b81410b160b0402c82f713a1022e5a085a7166d02065a0802d01162c245968b39165e1a5c032800503da0c54004827b0a2e150c05a8b3d01022cb4032802d01162c2400281ed165e15dc5988315001209ec59c80b50d2e1f0c28b82b5064a115459e889708c60e4c0f580d70b160e3459786971672283417b853101ee0bfc074835f0f2a044c35f88cd12be27dc13540818ab62cd41c68b091672283459786970f860ad4192845501ae073c5778a3707b20b5417b8531151e0202045c5a7166d02065978b35113a0d7c01f835500aa1d9c067810f0e960a8c1f584fb07d901965a08b2d005a2cbc59c831500ca2344599800503da020459881510ab6022c58486d3064a120c05e853f0952066459a408b8b4a2cda040cb3911a228340f68a990df6068c2ad81e5166a26640cc406596822cb44cc8b33005a00140f6814500122cf41be8ecd0c12366c0b08d63027e0ce4061827b1bb6235c7328eb91b460bc4063871d0f32218c37c8e6f0936187c3ab83510c562ce42ad8b2f0d2e107c2cf859b1ed2034c032866d011636bc6a7882912423b042d18ed5050204540048b3d06fa3b3466486091b3605845998d63027e0ce446b8e651d72368c178871d0f32218c37c849b0c3e1d5c1a8862b167239bc00280651b5e20a44908ec10b460a0476a8b2d165e1f3c66f802d141a0c5447e8081064a1154599871d167a0df475c8d6303ea128432182150182256c02883a8822b135c32184a1036a3ce408c852105ba0ac2069cb2d005a00140618009165e2ce45068b3503ce06ca063c009167a2ccc00280c304f62cb418a89990ab600b4597869703da2cc45a08873094a0f4c39987df026e14e40948989166a035c1c6859f0b16166c13c877c81872d042d38b36815b2ce459885f910e61a0c15d409599922cb45978cdf0f9e179a044cd6316662cb459787cf082d0196599853903d208cc118800f02c6019423240498f321c74195402d968202544b780ad062a00145968b2f009200b42b5855b014d00b60698049000a07b4596800912de2cbc0568ddb199218246cd8161012a00b459d86fb1662086440388d719be1f3c6a7890f09b2399473e890b1cde3a1434a831515ba2ce44688a19166a199417d81eb03d2079c45281cb1ac202245978897165a1a540bb805516760c942988315133206b2044c05913320502024c00901a6376c66486091b3605844b78095165a00b459d8b2f0df62cc410c880711ae337c3e78d4f121e1364732849b03521d5c73e890b1cde0e7413682bf015a1154298832505ee0d7c77b80051666358c4cb816f03ae1c74260834f111e0a0402480c31b5e135c38485a103e901265998455166a07a40f38589025e16bc0c0877d0456022402440c383d208c42d74095965a02b459786950f9e337c0048b3d06fa0e3475c802d16761154298832505ee00fc0bb80551cfa25bc66486091b36126c73280d31bb606a477b8ecd02c20c540028f4b01860f3c44b8b311a9e086448782bf1ed2201c0f788d71cde218c3ab890b073a3a141f486f9018e036c3b38daf0416025447785a10c01031e59e8ef7166a0bec0f586b90bf9030e59680ad165e1a540048b3d071a00b40bb8055167614c417b845512de034c18a80051666358c08b8b351b5e224c3b3820b018607dc23e857f0946132c23a40c39cca39f46ed8cc90c12366c0b08b2f083a0ce446b890b0012368c6dc8cdf165a)) (q (ReplayFast.packedGroup 6 0xef4101848108da3ce41eb828f062a146405e8d9b100a0c1428b84ed1ed20bdc44b8f4b08720e3422a859f107e0bfc3b3820b00122cc42cd8455071a0c4c2988b4313320bdc15a88590fa21dd43ca83f507e2029407087a100d6044c4e540099dee1c3c2cb872d1ce200b46d7858901b626942268025001100b66a78b31000a02540168461092e1f82048cb370b4e2d02040cdb11b722cd43d988f500e6006438c825a80e7366c5968b2f0f9e337c6648503031901262d38b408083169c5a0400793321d1c5978b3301022d0c0028b2d000e010459a879305722cc2020c69516861f1c3c98b30800f2d0466486091666358c09f85e5010201046cd83390e8e376c46b8b2d165e1f3c6d18cdf05e201240488d4f16621c741318e71105a0964310839d1e720c545a1807315ba3b340028319000e2cd46d883c305ea05540d080b30e720de41a783e904463da41ef8483015a2ccc17a858902a20c6417b8455022e24042158092815b12d44ee81b50e123bdc0b488311441024e01e888a800f2d0c56e800507be001c241863681231d1c0398b2d165e2d0c04886fb1681024666486091666358c09f85e5010201046cd83390e8e376c46b8b2d165e1f3c6d18cdf05e201245a187df166a0f0c6d8808908c239c441682590c420e7443986950a8201cc2018f39062a3b347a58005167639ec13383891dee0de41a783e91ed201c40198f591eb61c7c3e0870909e20e1c23b892480e726645968081165e1a545998b43000a01cc0488061165a2cbc5a18073012200143ef8b3516822ccc2c4846f1436136c097852d167a13b4299857305a20b2419b83b902c60fc43a8859b0d0d018659881190a3a2cf42b982d1058e0b2421c83370772052c41f867900c21a2c0c881a5166902462d38b4080e72cf41be8ecd1d7233245998b2d165e1f3c04080410c12358c09f8d9b1b46337c17880911bb601242f282590672235c31083510c563ce40398b310e3a353c1318e710e5a01641118005168214640a884970a663da421c852f107e120c3f08093000a2ccc0408041167a10e441f838d06fa3b3475c86091ac604fc2f28d9b1bb6096419c88d70c420d443158e710e5a01641118b31165a1a5418a8f4b1686201444983d70cda21e422b87b901fe12b42b2810b02122bcc59d8e7b04020e2427f4093966a36c40a184b50342190c39c8ec113ba3b540804073967a0df47668eb919922ccc5968b2f0f9e020402086091ac604fc6cd8da319be0bc40488ddb0092179412c833911ae18841a8862b1ed22d0479c8f4b16861f7c59a8db10b120f0c04484611ce21cb402c822300e62cb45a187df166a2cf41be8eb91d9a001459d8e7b07123b0476a85a3122606d431e88ef09420e5477b8643025614ec1a48e670046130c4a180151ec2239c3f740918b4e2d02042cecd069e3b0403880331daa1c7c4c54081966e169c5a0405b966a0f0c2c48db11b363b340028cc9167a3ae41be8439071a1cb4315883f00b2021411181a109ba3b0476a85a3036a11e425083f10c861df425a4039967639ec31d4037967a0e3421740098a520d82002c0050b422d02002cb2d01022664002827b001207b401b86d5165d00de5a08b3900722cec27e8e7b0102001413d8ddb1cca18245998d63027e179400581a90c4e2cb40f68093001221b44cc806f025e02445a1881b1dee00dc5d780ad05fa3da41ff8b311a9a1c840ad8509018e259c40388d71216225402d8d63015a2cb40408baf16660ffc6a68509006e2cc43908609027e001413d8ddb001205ec3d9405b9cde016c04380b116621cdc2fc865115c6065406e80df0bae04dc15640b18e2e085a056cb330a662cb401c8b3b167202440408999175e13f473d800504f6376c73286091ac604fc2f2800b0352189c0f68093001221b4037812f1686206c77b8f4b006e02c459f8f390e3e05b456f82411ed221242dd88670906294c2a8813d0a0a1fd46bb8525111214244b3880711ae242c44a80ad025e02e405882330dea20943588a8d0b6502b63d98e6f1d0a172475c884102e502a67b0864b0b56244a01bc093000a07ac0408b2d006e002400281ed04f6266436a8b2e806f2d045968091010200e459d8b391686002400281ed015a2cc413d899902b6030c06088fb019602a401b8b2e81972ce401c8b3b11f600140f6800901222cb40ad8b4301fa0a0c59740c1966602040028b2d16822ebc4cc80ad166214cc004886d03da0304386856f165d030659c8081165a02b45988009168609940608b2e818f2d0c194841311c6035c34d86450ff2162c052823e81872d0c237868f11c62cfa060cb39165a17e40488009010221b401c8b3b0a9a1a541418683052203f446f8603060102b65998b2d0122020401c8b3b16722d0c004800503da1e4c59f816d15be26644248a530fea02b447f879d11c6191406b89c90ff102b659c8b33010200145a08151165a02445a1853300121e4c59f8adf03da26644248483012621b403785bb025e070c0a38055175e117c5978091010200e459d800916722cb42a68a3903fa0aac5e580d481272cd4040899900122cb4002827b08e62cba048cb2d001202040208b33012200140f689990daa2cba048c08104f60012045c37d13bd02065a085a7166d00e601c85a1168100e601c808b167200240408841165a) (ReplayFast.packedGroup 6 0x20fc3dc4031890e00c4025403b965e000401f8315004e1edc0028319087214645a18b3302a202f457a88bf0b3e0e7c3ae87a710922b74243859b0a62004459686950c9e224c336849708b2080c397848100ca012c3af88a700d614641168225009e03bc01d82cb068e00f4453406b80a60c7a032c67511262cb434a8af5000a0ed410881c500ae040c2ae815f078e09f438082690075012e04781e9076d00fe5a085a71686266401f8027165a1fec36a8b2e807f2d0c4cc8b2d004e1fec0028b33007e2cfc5a0850f00960e4c597403f96862664596802710da1fec000800515be2d04424848314a2294c3fa831907be2cc40328b430ff62b7c4248a510ee600fc59740658b4e171a030cb43130629441a9405b83fe12d202cc2cb08150106599853d0f360ccc25f40098002144c7a58cc9165a2cbc66f80950f9e087c230865f12863b0c4988653001100fe5a187fd0506278a01ac1b508f2103c250402780822cda012cb3b06220bdc22a86b9007e19f2008c2c50645003e05484c280172cd409780d70b1201fc249400180022d02004c8830065001e09c824e80032d0c00380090b4e2cbc5968999166e1a5447b831500223da46ed8cc90c120f3c6a7838f0bca2cc4032880711ae243c0398cdf0cca39c4416800b1d6e366c12c862106a22cd42c488971e96001418c805b000a0c645a180070012169c5978b2d13322cdc34a88f7062a00447b4800b1d6e33241e78d4f121e2cc40328ddb00e60e3c30485e51b36096440388d70c420d447668cdf0cca39c439683e9105a2cd40aa83c30b1236c428c88970f9e3d2c17b8531006a115417f80271dee01240f6880d00c20a3c000853105ee16241d187db07c6040c05186bf078e17bc098812700b10006000845505ee0c645988b3502aa162428c82f508b2125c2048901050a014c1d440019ac200045a1880f1e722b740028b310a32353c75b8cc9165a040c0ae803d00c60b943318189010a232408d87390b86174c26781a101e2399c3688a1901a100060128181000211fc00781f105ca212c35f813100b101862d38b3716862cb40038009165e00141e78b310a32266434a88f7062a0c64024880d00163adc6648d4f121e01946ed8073071e18242f28d9b04b2201c46b862106a23b3466f80110cca39c439683e9166a00d479c80271dee12dc22a853105ee166c2cf8f6902aa162444b8f4b0a8a1de43bd880b0fb611fc480803d0316075437c8033111e220c4898ed50c7a3b041ca87390256133c1a48e67098628644fa80d11365016e59d8e7b008a0e241ef8793092e120c79c836f03da203c4068409055e1fbc77b807080b30f8449a87a08093225c5a18999072602f41b74027800a0c64597800708aa0bfc5968009168626642d38b370d2a23dc18a8011166a00d479c853105ee0dac7b48cc9079e353c4878b3100ca376c039800b1d6e18241c785e5100e235c66f86651ce21cb46cd82590c420d442c48add112e1f3c7668973141210b447580c90efa042405280a303f60e0c2ae81cb1cfa00fc3b187a10e0235843f28ec106ba399c0d7402585ee11544d2400b800e2d0c5968b2f00160adc2d38b370ff621b434a88971111002e5968b2f0f9e337c00480071e962d0c0028cc90c12002c6cd816100922cdc6ed83cf0d2a225c5988d4f04320e3c487880704b2136446b86211ed200945a1800700122cb41e78b37000a25cc5048b0900222cd42c48027166205542c480050632146444b8b2d0d2a13b417b853108aa0bfc1f280a101461afc0fd86c501f6110401e82850316049c21d40279676011439581fb071a125c011842706ed009677b838d0632166c0128b2d16862cdc2b580a6804b2cd433281551ce220b41ce80590b12001418c8439165a2d0c1e78b310a322cdc27682f70a62221435c88ad08aa167c480802507ea0eac1d683af007a009c1d482570d2603ac19e40599cf601141c483ff092e021c4cc8f390b2e1e2c057816a80232cdc34a8b430ad6201410e400b965e00240038b43165a012459b85490ff61ddc0ba40099332002473d8b3b165a2cbc04886950f9e337c59e837d1d72001c7668b43000a33243048059165e001c0048b3b0122225c59686950f9e337c59e8f4b168600146648609100a226c2ef8b311a9e0e3c10480650bca201c00580111b360c54022866d057e1c740a98083047a016c2d38b4080b7376c1eb85170de60c14432807316823da443c80790a3214cc24b845900960e3440585d11e721ee424184e112361a2202cc02d1bb60f3c47b8b311a9e366c02282190e3a0e3c104850302c2096440384b90a0e233c310838900b20d44760862b0b460a045a08005165a2d0c34a83cf092e2cd40978589167a10e4030883f1e7210847b481b511de3bdc51980b500461f5a016c5a7168100465968b2f0d2a20143a388f88013001c0208ddb19922cb45a18b2f079e353c1c78b3100ca337c3e78209001202040488695000a2cf44cc88f70cca39c459a8b4102aa3ae430485e5100e235c005823d0c420d4401a8f390b1214642768f6905ee11542cd86b9134a22b40ae803d0316167c0dd80111ac2016a004ceb90082376c6648609000e2cb45a18b2f079e353c1c785e51662019440388d7001608f466f87cf0412001459e8091133211cc039862106a22d0418985310d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc43c98005007e2d0c0008027062a003c00d803b092e2cb40088b35166205545978695112e169c2cd8519025e167c2988319003a009c007877700022d0c3bc82d91ed21ed40068897165a1a5479c803f0c12366c0b0801b109a2cd418a803b166202ec46b8d4f071e09641e18db11b4636e447a8621000a0c640a88519017a166c24b812f0b3e14c421c8f4b19be1224332878b1ce220b41ce805103da0b9403c8087009e3bdc2db8ec11d722b742b4858115e22bb4249829b00fd014601f800f00362cd45a18027062a00ec5988b2d112e1a5400283190a32125c231804908b2020200ec00d00a215140f6880f101a0a3c22c801d00a6016200ec0fb011e0814225801d06c60bb40be83cb02760d64159819f13f6114409080a504922d32028c8970e5d013e07c8a31090a185c05287fe801b009c0078897165a1a5479c803f0c12366c0b0801b109a2cd45a18001062a00ec59880bb11ae353c1c78259078636c46d18db911ea1884002831902a2146405e81550b36125c097859f0a6200441b584391e960a6414b819d19be12240c58665027a1e2c01e8e7108ca03ec143882d073a0104406800d001e006c59a800500222d0c000802700762cc428c8151033a062c01e8465052e2cb434a859b025e167c298831910161ed402783bb097612f42758064809f003c00d8b35000a06ac02c400d8a8a0a3c0c7845900a205445a180bd166a25fc07c861706da013c00684870b01014677b805100ee2b742b4858115e22bb403f805e80ef023c59a812f009600c41068581048a01f404f4051968625b47b482d91d72172474284cf1cfa18747334041820a21240a0803080772cbc59685a7079d00ae4558b2e803700fc18a802700022d0c59685a7016d003e2988005063210e401f802716862cb4599800f05a211bc287801b000a2ccc00785a708de14c418c803f062a009c0008b43165a20143d3875d1306076c1bd86f280372cd411c812f02222cbc00d8b33000a2cb41b48497068e20d445580288037108400d8005165e2ccc088850f08de14c418c8b2d01c620d416488ab0b89006e598814903c603fc0f681e9147601bc2e2400f9666009c5a18f39007607b4402880f101a01045988d4d01c63da40158051001e1b3c5a18027007620140028b3500822cc459980e300a20202007c03f1b362ccc3048d63027e368c0b08339116e126c11e8db11b722cd41e180890e8a188475c8351165a009c5978695062a00047a58b43000a05c414c88ab1bb61aec2308a511ce220b40c984f300f23b042aa82230106006c3f785b70c723bdc1ca835b09ea04ac03b800f0691020e0028b35010310e435c85be80f3279c2fd816d1ccd016618c86b9050a016203bce67062a366c1ab899b07aa282a028cb33000a0c641b4805100b311541d4402b9ed200fc6cd8b33199218246b1813f1b46058419c8b43004e3ce401d8805116e126c11e8db11b722cd41e1800501121d1431080411662038c75c8351165a21cc6a68b2f0f9e337c097880d101e07b4298831500023d2c1d1897f13060b6477b86bb11ca040c23885eb0056016400d8933024a1fbc25381671ce2376c416819300e20f6a02cc53116662cd4097802b002210e402c8163107e081202cc53116662cd4097802b0632290c0e681d300b21204103810680b32ccc59a812f0b3e004421c875f00f2023c102857100b100ae599836900a200ac014807680f32ccc59a812f002210e43af8287011e13e41024041965a009c0028011007e2d0c79c803b100a2cd45978695166604bc2cf81ed0a620c6421c8315000214642cd815102aa101c05e820300f225b456e85890ad20a6c5788aed00fe010203cc03f1b362ccc3048d63027e368c0b083391686009c01d8805116e36c46dc8b350786001400880890e8a0bc405d871d0a0e39c4416849b047a18841ce840702aa05442cd8cdf165e04bc2cf880d03da10e475c819300f23da4599871d007e0f0c6b18d9b004e00047a58b4312fe0b6477b80711d821ae40394079810214c4002831916660544101859b165a009c5a18805166a2cbc34a812f0b3e07b4000829700f20eec2e684eb097612f402a806480f32ccc5a18027100a2cd414b803f000a0044298831902a2080c20381550b3604bc2cf81ed08720c5403c857b0aae131425d8367090e00c417180fb01fe014c165810d061d01e65a18027100a2cd400281550a3204bc29883190872020c1b182ed059613341a3808d007a01e2041cb43100a2cd435c80fe8103048c521875f038206f4047839900b2081203fcadd165a1a54002801d06c60bb41658617099a0d0c1a3823511a2286410785e30b22047c54784e680b31a9c176805880cb0d9c03286b680f30a1c30540738fde16da038cb2d0f9e001466489e70e7217ec0d08e670d06353a020c42100be090c1dd84eb008212f41b3806594720aca02fcb3501fe0b8c00683b10ada122c07d403b80be00fc5998531000a004418c8439062a00045a1851902a202f4424848715ba00ec59a8155080e00c407d80530f360c7c215806480bf2cc459780271666038c59688730a6200140088439007e0c540008b430d2a15bc0358b35025e01bc2ba886700a611942d385410b8e1dcc16c80d70b16124c247807f0902229c2358287011e017a035cb430f4e1d744c1864e80cb) (ReplayFast.packedGroup 6 0x1184738800d008a18246b1813f1b46058419c88b71cf627640028389010e006425a8ec30aaa126c11e855f007213cc4738b3b0a6604bc7b480171cce194c4ea828110ce01a414b829d1e72166c01a400b9ed200747b48b2d004e2cbc34a8b31168615046ed803f00020c540358b35078636c44398d4d001a2cec3e78cdf008a001421c8d9b1e9633244bf816500460b6c01d80151d721554325802f00022d0c4bf8b35025e14cc01f8315004e00145968105101e025c42180d70b12002c3858493114e0b2c03d8021067500be48483b31406284401781590a6a1a0444c81d101160a0431c839502560d242618f6112260ae479c402f965a00040138b2f001a2cec5a182db12fe00fc18a8b3100d62cd44398a390d2a001448483b3140628440178b3b12122cb40008027165e2d0c16d897f007e0c540358b35008a001421c817111561aec52886610d7a065c138810f085a1b82017c04d0cf604b433180fd07a2175446f819704ba03cc1618061090e29c453680c50f5e043c22d401d9dee00747b48b2d004e2cbc34a8b430a82000401f831500d62cd4439800d167628e40228f4b000a08d40b68683001e12c417286711d7215bc42182771d8201a40268f3901ce16da00ec0151d861554019843f1d72100c3c585b705723ce200bc03f062a009c0008f4b16862cb440d816d1dee12c40198eb9087d005673d805b16750046000800d16762cbc51c8b2d004e1a543e78d6305e2337c01f8d9b008a3324304813f1b46058419c85331cf6001418c849b062a3d2c5a1859b0e3a054425c823d0abe00446a78497034e00e44ec85a71bb6098c73883891d0a021c2798017078604bc00e8db1096a3b0c2aa8015101e2614338888707ba035c75c858b005e05c4186806e805f12fc026854b005e2cec5a1881b1dee10fc7b48032805f1c1c32080bf01fd00565968b2f0f9e00fc66f8cc90022069c00680450e3a353c6b180050002009c18a85a71bb6098c73886091b36058409f83391b460bc425c8e7b13b20e240438b3b0d2a005c1e18f4b0b36125c24d823d0abe00e4742801d1b6212d4761855509e60054733802f000a00fc00680450022125c66486091b3605846b1813f0672368c178871d0972126c11e855f165a2cbc3e78cdf034e00e46a78001004e0c542d38ddb04c639c473d89d90712021c7a58b3b0b363a1434a8017003a0f0c6d884b51d8600540a885190a660c6421c8b4312fe008c1018483085a00c404d880d13ca2384344822909260b8c03381288063001401f800d008a14cc219842d0632054410184830002009c18a8b3b165a2cbc34a85a7002e2d0c011897f025e146451c843912120e941d98037032e0f4433081030c2a00c4597800508722cb40818615078e012c2558689014a214c1704031823a0f1c36480310b02151a01bc439067a00f402e83c6805f3bdc7b4879300663ce41be88830b6e181c3294025809a151a00ac555007e00340008027062a2cec5968b2f0d2a169c00b84f31e962d0c40d816d1dee00945968b43004e003459d800110363bdc01f8045000a0c647a58103078e1e4c7b481e91e72162400a8072804b0b944f28eb9087e3da4019401d825e054459786950a662d0c3d387b712f205fc336896d1ed23bdc02a804d00da04f43c58eb9045e0a741ba81e30265005e5978b43166a2bd440287a70eba25e444983b51306015c2744011801a00fc0228151000a2cb40138b2f0d2a14cc18c831500022d0c439806b166a04bc10184830022203c4c28671110e0d14037868910ce12fc01b4011800a00fc00680450a662cb45a18001004e0c5421c831916762cbc28c806b166a169c2cf87931e72054410184831ed2366c3048d63027e368c178871d13560f0c6d880890e8a376c2838e7102c20ce425c8e7b13b20e2404386950a82126c11e855f007204bc2cd8a391e9600440028b2d008606fc43381b1115600bc35d816d03bd00460078e67002e1a542a0897f12120e9421680230452004419e8197088e0f4200bcef7000625b456e8135080621242c083530f1607b414d8af115da16dc761894306ea1ba40bc867b00aa06c2001ce7b1d723b0432b80030156192a008c18503060882007c16d141d0036597800f165a2d0c0068b310b4e0f3a006cb2f001e006c01f8b43004e2cd444b8b2d0d2a001429883190872003400881ed101e20342d38545051e113400b803f062a009c0008b43000a2cb41e58024802f1ae41b64011801a009c0078897165a1a54397400d80022cb40138695001e225c2448cdf003600fc3048d9b02c22134006824f1b4622dc24d823d16862cd400e8d4f1b6236e41268621000a14642988319062a3d2c40580990ef21ddc3bd8f690e8e120c79c82d91bb61994738882d073a005c09e878b00220b9403c80870092003c00d8001004e2cd400287470ef6146418c85311016120c00b8b2d0d2a00440f684391462109c07c86170d72162417f804080933bdc25985b7084a3b0475c8add0ad2271417f89c905bd010635b80fe80773b047618eb904ce266a008c00f003600fc5a18001004e2cd400e8897165a1a540aa80050a32004418c8439062a118c020804901f6018c0404017801e006c01f8b430002009c59a8005063214645968531062a005c46a83850049007659685a7079d00360078b430076)) (q (ReplayFast.packedGroup 5 0x18246cd8161109a2ccc6b1813f1b4622dc6d88db9166a0f0c044874508c239c4416819302a2126c11e862106a22cb45978695025e2b7440485131e9600141578a391dee0034013803f062a00045a18b3d12da1e9c66486091b3605844268b331ac604fc6d188b71b6236e459a83c301121d142308e71105a3adc24d823d0c420d445968b2f0f9e337c097871d15ba20242898f4b000a0dac07184071a9e06842e4871f0fde0a24138400d9cf60e2476085a90e3e09c423381710049002e59d8e7d0c621d8c0718ec11a9e24c42ff864b13be11e41b2841480072d0401f8cc90c12366c0b0800b003621340028001004e0c54006804500222cc42d38ddb11ae39ec59a83c31b62353c1c78da31b7223d44ec82590abe00e40aa81510e3a166c28c8497025e2cec7a58b43165a2cbc4878695112e28e4076850709120b9c3e08e71071202943388087002a0a1c00b808f03d2108c0f182491e720064005801b166a00fc006804500222cc4002849716862cec0008027062a169c0aa8b2f165a1a5451c82e70ce214cc28c8151002a005c0f481e31e7202940978249011e0a1c2118ddb078636c46cd8cc91a9e0e3c6d18db911ea1c7448785071ce218240b0884d11ae39ec4ec8389010e225c24480ed0f82025412c855f0072166c7a5880b0ef21ddc7b483cb05b2167c2198e671dee16dc0018ec315ba250c2ab801f029a1f5a00cc4f704e620341e58e671ed2167c21983751dee124200bc319078d00565978b2d14720b9c0528b31166a04bc002803d031606742c4823e80232cb45a1800b165e00b41e7400b807e366c0068045199218246b1813f1b46058419c8e7b000a126c18a802700023d2c5a18b2d165e337c3e780111662353403582bf166a36c445b83c3011208f42af8745007227642d38ddb08c239c41c4808709e6002c01f8d9b001a011466486091ac604fc6d1816106722cb40008027062a2cbc0088b3100d622dc24d823d0abe337c3e78d4d057e2cd41e18db101121d1401c85a71bb611847388e7b13b200141c4808709e61a545a1854110e62cec00c88e7096a3b0c2aa8f69002e399c32980151d72144c13389df1dee178200acb2d165e1f3c01f8001004e0c540088b3100d62cd41e18cdf1b36358c2d38ddb001a39ec6d88cc90032353400282bf01121d142308389096a3b0c4738b3b008a182409f8da302c20ce445b849b047a157c01c8e7113b2021c2798555168604bc7b480171cce194c26489d5050200540ac802b005220bc79c81b506fa128200accdf199200fc6cd8b2d165e1f3c0088d4d057e00040138315166201ac59a83c31b6202243a285a71bb6) (ReplayFast.packedGroup 4 0x368c45b823d1b6236e434a8897166a0f0c40485131d6e3d2c3a383df1bb60f3c18b8d61008a03d447a84611a9e203c17286211ce21b2c2e0861300260d4439686ff08ce036436386c10c5a1b4437182d300e224ac0e48010801b2cc4439876b001a1fc200ac027168600fc18a8003167a2b74000896d0ad22cb459780151472272417340158002000c59e85131d6e2d0c01f831515ba009c4b688a9199218246cd8161109a337c5968b2f0f9e001c6d188b7093608f46d88db9166a0f0c00287471bb623d43108351079e353c3328e710e5a18b42b181ed0b022d0418c8f690d2a225c7a587631d8224c400a8b43167a2b744b6856911a228641c84015802201d46b040119d6e332466f8b2d165e1f3c0038da31b7223d43b18ec1000a2cec1b58e7d09122d0c59e896d15ba20242898e671336192c4ef8281077e3bdc504835b087a1b442fa8448801b2cc459e84710bd61f241498a2b0b85002e01f8cc90c12366c0b08027062a00045a18003167a25b43d3884d09362ccc6b1813f1b4622dc11e8db11b722cd4097871d07862b742898eb7000a2cb45978cdf01121f3c3a2862106a22d047b487470f260c642998ddb0b3e166c79c83df08c2120c2ab8e71109220b40c981ed101e203414d800b1d6e009c01f831500022d0c59e896d0f4e))) (q (q (ReplayFast.packedGroup 3 0x3c77b8e671cde00240b882990a6a09c46ed80690e3e0cb479c80cc8013000c59e8027000e2ccc0058b311682038c73d8b43007e0c5456e800112da22a46d88d9b0c12358c09f8da31b722cd41e180890e8a158c4068b2f1676203c0078e671cde3a1459682af1dee07b42c085131d6e058442688b7093608f43108351119e18b47b48d4d025e1634023837f04aa0e844c080090b4e376a003c001165a009c5978695112e12245a18003167a25b401f831515ba0054528800d007e0c545a1801514a62944241800516820c647b48cc90c12366c0b08003167a2b74000802712da22a4426849b19be2cb459787cf000e) (ReplayFast.packedGroup 2 0x1aec455809c8013159c346858b047e205c05287f70a560f4a002cb43007e0c540018b3d15ba0004013896d115218246cd8161109a001c5998d63027e368c45b8eb71b6236e459a83c301121d140058b311682038c4678b3b1ed2126c11e862106a22cb459787cf1a9a20242898f4b000a158c406880f055e)) (q (ReplayFast.packedGroup 1 0x2d0c01f8315167a2b74000802712da22a40038b33166a002c5988b2f165a1a54439812f168200145288009168629442418b2f16622ccc59a81ed101e) (ReplayFast.packedGroup 0 0x10b422d02000c9990006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000000000000000000000000008000080088000000020000050000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000000000000000000000000008000080088000000020000050000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000000000000000000000000008000080088000000020000050000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 30, 53, 87, 91, 103, 123, 230, 234] 0x44000000000000000000000000008000080088000000020000050000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
