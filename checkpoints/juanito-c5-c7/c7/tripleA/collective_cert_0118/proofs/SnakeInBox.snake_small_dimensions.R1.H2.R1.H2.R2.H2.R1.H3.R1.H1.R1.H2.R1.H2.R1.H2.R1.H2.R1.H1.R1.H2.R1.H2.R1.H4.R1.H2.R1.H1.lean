import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc958b240)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x139842)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf3de03be)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x14d8ea)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x12689c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13866927e)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x10960b414)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1a626c4a893) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xd55a3246)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12ce52278)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfcdf23e2)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1857032aa)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1298a2)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1468dc)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x11361f43c)) (leaf 0x1d639c71863)) (.fork (leaf 0x1762744d893) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 35 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 28 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xd0599244)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13b846)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf85e925a)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x176ee62a2)) (leaf 0x720dc14827)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xe2dbe24e)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x143856)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10de14266)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1aa2744a885) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd9dac248)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13165b4b4)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x103e00260)) (leaf 0x1be36c698cb)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x63e)) (leaf 0x1e23b4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12b826)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x157ea854e)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13783e)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ba2744681d) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(finish h)⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 47 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xccd92242)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a8c4)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf5de43c6)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14f8ee)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe05b924c)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13e6754e8)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1338b6)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x16a2644a893) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0xd7da8248)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12f65727a)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1005f925e)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x18ff182b0)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12a8a4)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x153ea053e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x10c147) (leaf 0x115623444)) (leaf 0x1de39c718c7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 5 (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xd2d9e33a)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x129e4c276)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xfadee3da)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x17e6f52a6)) (leaf 0x1021f42083d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe5dc4386)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14968b288)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x110619268)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x16e27c4b817) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xdbdb035e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x106e06262)) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a24446885) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xf15db3b4)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x10a177) (leaf 0x14b8e6)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xa21342580d) (leaf 0x1388c0)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1c22844e891) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [30, 32, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 27 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 18 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xcb58f240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12263d272)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xf4de23c2)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14e8ec)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xdf5b724c)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13ae6e280)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10a60d418)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xd65a5246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfe5f525e)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x15787e)) (leaf 0xf21d434865)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xea5cd252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14785e)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x114621440)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 19 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 10 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 28 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xd1d9c336)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xea15429845) (leaf 0x128e4a276)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xf95eb3d4)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x17aeee2a4)) (leaf 0x820f41882d)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x128820)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x146685286)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x134838)) (leaf 0x20238468861)) (.fork (leaf 0x16e2644b893) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xdadae24a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13365f4bc)) (leaf 0x1f23645c879))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x105603262)) (leaf 0x1b634c6589b)) (.fork (leaf 0x15222442809) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf05d93b0)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14a8e4)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x11ae2e26e)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 20 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [22, 24, 30, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 12 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0xced96242)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x125643274)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf75e725a)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x150870)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x12781e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xda19431825) (leaf 0x1428d4)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10ce12266)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x16a2744c895) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd8daa248)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1306594b0)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x101dfc260)) (leaf 0x1f236464859)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x2b9)) (leaf 0x1622b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xed5d3254)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x156ea6290)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11762726c)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1422744a88d) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(start h 4 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xd45a1246)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13c8c8)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xfbdf03de)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x181efc2a8)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xe75c738c)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x14c69128a)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x13583a)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x14226444819) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xdcdb2362)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13f8ce)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0x108609264)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x15a2344280d) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12c828)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14c8e8)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e635270)) (leaf 0x1e23a464869)) (.fork (leaf 0x1c62ac538a3) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 10 3 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xca58d240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12163b272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf45e13c0)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x1696cb29a)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xdedb624c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1408d0)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x109e0c416)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd5da4246)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12d653278)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12f8ae)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x188f0a2ac)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe95cb252)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x15069928c)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x113e2043e)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 28 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xd159b244)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x128649276)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf8dea25a)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x1528f4)) (leaf 0x820e418829)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xe3dc024e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x10e615266)) (leaf 0x1c2364688a1)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13e8cc)) (leaf 0x2023e45c879))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1318b2)) (leaf 0x1be36c6989b)) (.fork (leaf 0x15226444885) (leaf 0x1fe3ec5f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xefdd8256)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x15b6af55c)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x119e2c26e)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 26 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 48 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xcdd94242)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc214426811) (leaf 0x124e42274)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x12d8aa)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1706d929e)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xe0dba24c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13f6774ec)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10c611266)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x16a2744a893) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd85a9248)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12fe584ae)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1308b0)) (leaf 0x1c23644c859)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x2b5)) (leaf 0x1722d44c895)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1546a1540)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x19216428849) (leaf 0x11662526c)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d88d) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 40 7 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(start h 2 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 100] (by decide)),(inc h 29 2 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x123896)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12a64d498)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xfb5ef3dc)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x1548f8)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xe6dc6250)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14585a)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11161b268)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xdc5b1360)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x132834)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a27446885) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0xf1ddc3b6)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x1626bd296)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11de34270)) (leaf 0x1f23c474869)) (.fork (leaf 0x1c62ac528a3) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 27 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(prev h 18 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x121812)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12363f272)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xf55e33c4)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x16ced229c)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xdfdb824c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x13be70280)) (leaf 0x2023f47d87d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ae0e41a)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x124898)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13d84a)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xff5f725e)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x18c7112ae)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15369f28e)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x114e22442)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17627c4d81b) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 46 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xd259d338)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12964b276)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xfa5ed25c)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x1538f6)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe55c3250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1448d8)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0x820f41c821) (leaf 0x10f617268)) (leaf 0x20238450861)) (.fork (leaf 0x16e27c4b893) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xdb5af35c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x133e604be)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x105e04262)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1922a444809) (leaf 0x2023c4708d1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xf0dda3b2)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x15eeb6294)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11be3026e)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f89d) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 21 2 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 16] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 24 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 18 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x122814)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x126645274)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf7de825a)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x173ee02a0)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe1dbc24e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xea19431825) (leaf 0x14267d284)) (leaf 0x2023fc7d87f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x10d613266)) (leaf 0x1c237c6e861)) (.fork (leaf 0x1aa2d44c895) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xd95ab248)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x102dfe260)) (leaf 0x1f63746d8d3)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x2bd)) (leaf 0x1722dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xee5d5254)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1576a754c)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11862926c)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13a2544681d) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 14 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(start h 6 (by decide))⟩,(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 47 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xd4da2246)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12c651278)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0xfc5f13e0)) (leaf 0x3d86f0d81ae3184b056)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1558fa)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe7dc838e)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14d69328a)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x112e1e26a)) (leaf 0x1d639471863)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xdd5b3364)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13766727e)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x108e0a412)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x15a2744680d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0xf35df258)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x165ec4298)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11f637270)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 10 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 35 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(prev h 21 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 28 2 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc9d8c240)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120e3a272)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x168eca29a)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xde5b524c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x140850)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x109e0c264)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1a625449883) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd55a3344)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12ce524a2)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12f82e)) (leaf 0x1f23646b8c9)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x15687c)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe8dca252)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14fe9828c)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x113e2026a)) (leaf 0x1d638c51863)) (.fork (leaf 0x13a26c4981b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 35 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xd0d9a244)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x13b8c6)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf85e93d0)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x1776e72a2)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xe35bf24e)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1438d6)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10de14426)) (leaf 0x1c237468861)) (.fork (leaf 0x13a25442815) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd9dac356)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13e84c)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x131832)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12e23c44887) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12b8a6)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x15aeae55a)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1378be)) (leaf 0x1d239c648a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 26 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 11 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 48 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xcd593242)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xa213424811) (leaf 0x124641274)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x12d82a)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x16fed829e)) (leaf 0xc216410819)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13ee764ea)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10be10266)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a25449885) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xd7da834e)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12fe5827a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x130830)) (leaf 0x1f23846c859)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x2b3)) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xec5d1254)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x1546a128e)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x19216424845) (leaf 0x1368bc)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1422744d895) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 40 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 11 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(start h 1 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 100] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x123816)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x129e4c496)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfb5ef25c)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x154878)) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xe65c5250)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xd219424829) (leaf 0x149e8c288)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x110e1a268)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16e25c43817) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xdc5b124a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134e6227c)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x107607262)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a27446885) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf1ddc256)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x161ebc296)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x11d633270)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1c22844e821) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 27 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xcbd90240)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x122e3e272)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf55e3258)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x16c6d129c)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdf5b736c)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x13b66f280)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x10ae0e264)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1a626c49883) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xd65a5348)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x12de544a6)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfedf625e)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1578fe)) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1478de)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x114e2226a)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d81b) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xd259d244)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x128e4a492)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x12e82c)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x153876)) (leaf 0xfa1d41e835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x144858)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x1348b8)) (leaf 0x1c234450861)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xdb5af24a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x133e6027c)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x105603404)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1922a44c889) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xf0dda256)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x15e6b5294)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11b62f26e)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [26, 30, 58, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xcf597242)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x125e44274)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xf75e73cc)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x1736df2a0)) (leaf 0x820f41081d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12789e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea19431845) (leaf 0x141e7c284)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10ce12422)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x16a2644a885) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd8daa352)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x130e5a27a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1025fd260)) (leaf 0x1be3746d8d3)) (.fork (.fork (leaf 0x18a23442883) (leaf 0x2bb)) (leaf 0x1722d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xeddd4254)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1576a7290)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x117e2826c)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 26 4 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 11 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨⟨(up h 66 [65, 70, 98] (by decide)),(start h 5 (by decide))⟩,(cycle h [82, 84, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xd45a1340)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12be50278)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xfc5f125c)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x15587a)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe7dc8250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x105169) (leaf 0x14ce9228a)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x1358ba)) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22844c819) (leaf 0xbbd70238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xdd5b324a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x136e6627e)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x108e0a264)) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x12c8a8)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1656c3298)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11ee36270)) (leaf 0x1e23a454869)) (.fork (leaf 0x1c62cc558a3) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 10 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xcad8e240)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x121e3c272)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xf4de2258)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x14e86c)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdedb636a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13a66d280)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10a60d264)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a626c4b893) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd5da4346)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12d6534a4)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xfddf425e)) (leaf 0x1c23646a8c9)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x188f0a612)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe9dcc252)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x150e9a28c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11462126a)) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xd1d9c244)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xb215429815) (leaf 0x128649490)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xf8dea3d2)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x17a6ed2a4)) (leaf 0xf21a41c829)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0xe45c124e)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x145e84286)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0x10e615428)) (leaf 0x1c236468861)) (.fork (leaf 0x1aa2d44a885) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12589a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13365f27c)) (leaf 0x1f23a45c879))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x104e02262)) (leaf 0x1f636c698cb)) (.fork (leaf 0x1922a444885) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf05d9256)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14a864)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11a62d26e)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xce595242)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x124e42482)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf6de625a)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1706d95b0)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xe0dba372)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xd219431825) (leaf 0x142854)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10c611420)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x16a25449885) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd85a9350)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x13065927a)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1015fb260)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x2b7)) (leaf 0x1c23745089d)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xecdd23a2)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x148860)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x1921a42c849) (leaf 0x116e2626c)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4a88d) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 11 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(start h 3 (by decide))⟩,(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 47 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 100] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xd3da0246)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13c848)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xfbdf025c)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x1816fb2a8)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xe75c7250)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1458da)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x111e1c268)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13225444819) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xdcdb224a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x1328b4)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b446885) (leaf 0x2023fc7e8fb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf25dd3b8)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x14c868)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11de34466)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1c62cc528a3) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 10 2 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 27 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 18 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x121892)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a844)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x14f86e)) (leaf 0x720dc0c817)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xdfdb836e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13be704de)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x133836)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd75a7248)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x13d8ca)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xffdf825e)) (leaf 0x1c236464859)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x158900)) (leaf 0x16a2944a885)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x153ea028e)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x11562326a)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17626c4981b) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd2d9e244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12964b494)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xfadee25c)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x17def42a6)) (leaf 0x820fc1e83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe5dc4250)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x148e8a288)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0x10fe18268)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x16e25c49817) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xdbdb024a)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13466127c)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x106605262)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x13623c4688b) (leaf 0x1c237c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf15db256)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14b866)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x11c63126e)) (leaf 0x1d2394648a9)) (.fork (leaf 0x1c22844e899) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 27 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x122894)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x126e46274)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf7de83ce)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0xfa1ec3683d) (leaf 0x151872)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x142e7e284)) (leaf 0x2023fc5f87f))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x10d613424)) (leaf 0x1c237c688a1)) (.fork (leaf 0x16a2744a885) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xd95ab354)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13165b27a)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1035ff260)) (leaf 0x1ba36c6989b)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x2bf)) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xeedd63aa)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x157ea8290)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x118e2a26c)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 62 [61, 54, 30] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(prev h 11 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(start h 7 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 47 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xd4da2342)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x12c6514a0)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xfcdf225c)) (leaf 0x1c23646b8c9)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x184f022aa)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x129822)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14685c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11361f26a)) (leaf 0x1ca38c51863)) (.fork (leaf 0x17627c4e89b) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x12681c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x137e6827e)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x10960b264)) (leaf 0x1c23746689d)) (.fork (leaf 0x1a625c4a893) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf3de0258)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x14d86a)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11fe38270)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 35 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32666598c991049327664c8c9d105132ce40e881f196301f435f83a301061af2657c84310b2216c649883c993332645b688149933326463488049933325464c87f4992b32b464a87e2995b1f6c3ee8ca7994e0df435f4ca780ae0de435e4ca3994a328c4664ca5917e31cc4604ca39946328464e88bb115232ac652885d108a211c419882701362072652cc9b1946325464c8c69193a2db445d8cab117a2294654889110ee32943f187f5194e201440a8828995722ac4548715109932a645588a910fe1c744404ca7992a32646348b6d115622a443b887910ca219c42c8843194a1f8c3fa8805102a209440e881f01860f4c35f4ca590ce219445588a90fb61f7406283d50d7d328e64d8ca3114d326e44c8c6b1135328e6518c9d1942225444b887f1102326c413884716d621dc64fc8650e32219a5b5cb6b10b9326e440887f103a1c3440f4ca1993a32844164c9d993a2db440b4c9d993a31a44034c9d993232743fb4ca3992a328a64ccc9519321f9264acc9518ce1f4264acc9518ca32443dd87bd0f661ed43d287910f161bc43c64ca39946326464e8ca116da31a443e8b6b10ba21ec43388650fca1fdc4038817105a211c4138829103a207c40a88050fea1f8c3ed87dd018e0f5c35f4b6b994232546338c99193a31a45b68c9316d6325c41587bb108a1f4442f87e510821fdc4138807102d32866508b6d103132866508c691011328664e8ca10ff1327664c8c9d0fd1326664c8c670fa5326664a8c990f8132566328c950f4d31963cf8c650f41325e64b884c9947328c5b68c69194232746338c9910c2218c4268c93108a2dac415881910121fe43f487d30f7e325e3d986f90f692dae426881d0e16207a649c84d10661c4441a4ca3994632746508b6d18d2319c64a8849109620cc41a8c930fa61fa43fc8809103220ac416881d102e201c3fb87e50fa22dac3d387bb013a1eca5b5c79f16d61e82649cc99192a1efc3e087b50f4e2fb43d04ca399462db46348ca1193a319c64c8c95192220bc418881d103220243fc87e70fd21f6c3e987bf0f821ecc3d4801b0f161e4264ecc67193a1f52633c7c918ce1f2a651cb6d1946206a5b6c80d18e2203a651cc691946202a634c7fd18d21ffa651cca119461fea650cca1193a1fac3f687db0faa1f245b687ca9947328c65087ee9947328c64987d89947328c64b87c69947328c64d87b09947328c64f879c99472d7c5ae87889943324c64e87d69927325c64987c4992f326c64b87ae9937327c64d879a993f2d745ad8786993b324c64c87c29927325c64987ac992f326c64b879899372d6c5ac87849933324c64a87aa9927325c6498796992f2d645ab8782992b324c648879499272d5c5aa878099232d545a9877e991b32345914c8f9642323636a8b1e990332045064c8b9902282a644cc811411321e6408a06990b32045024c83940632063658a0098ff00243a3800a98fb00243a2800a98f700243a1800a98f300143a0800698ef001439f800698eb001439e800698e7002438f800a98e30014384800698df0004382800298db0004381800298d70004380800298d3000437f800298cf000437e800298cb000437a800298c71b5c36686e698c31b5436586e498bf1b3436b86e298bb1b2c36a86e098b718140054c598c06002a62bc601001531562ff800a98a7175c0054c518baa002a627c5d3001531362e8800a9897173c0054c498b9a002a623c5cb001531162e3800a988717140054c418016170c0044c3f801617040044c3d801616fc0044c3b801616f40044c39801616ec0044c378ad6001a61ac569000d30ce2b38006986315940034c2f8ac6001a616c561000d30ae2af8006985315740034c278ab6001a612c53b000d308e29c8006984314dc0034c1f8a6a001a60ec533000d306e2988006983314bc0034c178a5a001a60ac52b000d304e29380069823001c2928004981f001c2918004981b001c29080049817001c28f80049813001c28e8004980f0fec0054c0587f2002a601c3f7001530061fa800a97ff0e340034bfd8716001a5fdc389000d2fe61c3800697ef0e140034bf58706001a5f9c381000d2fc61bf800697df0dbc0014bed86c6000a5f5c2c500112fa6161800897cf0b040044be5857e00225f1c2bd00112f86153800897bf0a940044bdd854600225edc2a100112f6614e800897af0a6c0044bd5853200225e9c29700112f46004829500152f3e004829300152f36004829100152f2e1318004979309840024bc784be00125e2c25d00092f0e12d8004978309640024bbf846e00125dec23500092eee1198004977308c40024bb7845e00125dac22d00092ece11480049763089c0024baf844a00125d6c22300092eae0028221000d2ea6002821f000d2e9e002821d000d2e96002821b000d2e8e0028219000d2e860028217000d2e7e1058000973b08240004b9b840e00025ccc20500012e5e1018000972b08040004b93825a00025c8c12b00012e3e0948000971b038c0044b8b81c200225c4c0df00112e1e06e8008970b03340004b8380da00125c0c06b00092dfe034800496fb019c0024b7b80ca00125bcc06300092dde030800496eb017c0004b7380ba00025b8c04b00012dbe024800096db011c0004b6b805e00025b4c02d00012d9e015800096cb00a40004b63804e) (ReplayFast.packedGroup 6 0x1b72747c40508653a363278d569d1300dc7444e8b9c8e36e2744c1691c953a1e25586c49d0b31e462f4e8388fa05143624e8196560b7c5964e7f96962d3273ec16b05ba0c3a73dc185088e1b1a73ccb2b1a522cb273bc6d9049e05ec1854e7581e203fc6304e7391c2108c4714e718da635647334e6f849a01040554e6d8be61b02735c6c10be61b626acc5f51ab21b62734cc671959399e32286d29ccb283c2748a109cc7137c35e4e159c2a1b4a730c3a90756317a72fc6a70db5397609a86c89cb719043694e598a1e1b4272bc6a30db5395628c85ae9ca71b440fc86f303fd394613b827918b936de2068db69c9f059406c8e4d9c7a3584725ce07012202b2724c6d90aa234a43384e4781f203bc6304e4588ca118462d8d249c0f37cc05587071c0d390e16e830a9c8306843644e3f8c96318a71ec08700e202d271dc67d0d521a6271cc6c9069e06640d94e378db21abc32686749c6b00dc69180ab0d8632c424a4e338db21ad433a4e3183121b22717c6170d2138b605f8d7318b938ae2d98c150b5d38a607980f70db9389e1cb8e2589021252711c03700e202ba6f1cde30cba1b12710c6470ec218fa70fc6c5028a056270ec6d31b9a18fc32085d91c3718246314e198a2e146c70bc1f50da1385632287690c81384e12786d89c2304146304e0f87d61afa706c24918b9382e36c8091010e317416b8249061936ee6dd86c49c1301c4703c08118b9381633f83190db5380e30386989c0307dc3684dff9bc60b746fec6730db1378e69482e50db12eb65d68de29bf71b146f88483028a1b1a6fcc6d90ab2375a6fbc66b0db137d66e68dbf1a3537ce05686ed016137c60ab86c49bdf0c343a4830a9bdb17ec2f98deb86161b626f4c4050d81379e3628b7916ee055a6f2c40508c1378e36881c303e9378636882111bbf06e40fa4ddd8db6066416e8d169bb7151c29f8c5e9bb31afc1f4874d07cd375e36c85f10cd5375603d806f18b9374e0c1817f0d7e124c1cf839919621af401d80aa9ba3185c3694dcf83b21b3a6e6c6290c4a318a6e5c5af0b6215ec2c88c5e9b9305543624dc7877e0f1436f4dc58d7e360462f83c107d134c620e8d309b871ca40d94dc186f6188c2304dbf8c5a189c6314dbd834206546c18dbb88ee1b1a6dcc1170d8136de1cf84929b6b183422384629b671b6435b866a9b630e7c206849c9b5f15646d6c2550d9d36ae0a986c49acb17cc6b286c09b531af43798da7803e1af26d2c5871aa536666cc8aa49b2f365c5794da39b322a9a6d0cd991551367e6cb8af49b3b1afc2b88d9b878e0f9a6cccaa118ee2a8a6cbcaef18fa2bc26cac6c50332054a6a2c4471a89362e36281991b15364e0cc86c5033206540d086c708ee12aa6adcd5b157136466ad8aba9b1f356c55e4d8d959209fc5654d8b85ba054a6c4c6bf1b02317c1e083e49b0f0fcc1f780b49b0b31ec14f4d83899a1b1a6c0c395074a317a6bfc15b0d8935f663a82d7045535ee230846918ae35126bcc51b0a3235de0f086ce9aeb04643604d73879203043634d7182f21b226b7c1df0d9d35b6230846918ae18846314d6b83ba1b3a6b4c247047e31726b3c24d0d9d35962f985f50231358e688866b189217946314d61848a08ec62e4bb58db62ed45dc83409abf108c08086c49abb15bc2bc8c5e9ab72ad463c8ab697cf0cf45f383409ab30adc2fd86c09aaf19c436c4c558c7e18f46258c5518c535562be8d538c461a426a8c59518bd353e2ba858518bd353636080e501de33126a5c6c31a9312f424c4d478d4a1b6a6a2c44118c5350e36184770935350633787750cd534fe23b849a9a7b00ec1b486bc9a7717943694d398d820ad469bc041022934d631f86d2984330845f8cbf118bd34ce2c58c5e9a6310846314d2f8bc217b46314d2d8e5e06ca695c58b0ae216d2694c6590ca21b1417586da9a4f1b4c2fc85190c793496209840118c5348e01b807f0155348612782570b61347e20483fd18c534762a985510a9602ac02086ce9a370d0c36d4d19848608e462e4d1786821b6a68ac39b0925344e362816301f20562688c6d90ce21dc43374d0f96a22d8265accb51501343665a8a7e9a1732d453e4d09996a29ea5b5cb6b12a1341e5b5894e9a0b2dac4a64d0396d6252a680cb6b129133fe5b589469947328c46f4ca5994a232a67ecca5119133ee65288c699f332944624cf7994a230a64dcc9b114933d664d88a299e7326c4504cf19936227a677cc9b11393286650889299db32844484c9d993a21d2675cc9d10e5326664c883e99d3326441e4cb39966208a673ccb310412db65b6881299cb2db44084c6998d2200a671cc691001325664a87f2995b32b43f04ce1995a1f7a633cc670f9d337e63387cc98cb31943d24cdd98ca1e8a648cc910f25336e648879099b32d4c3be4cd78daa0bb266ac6cb0399334e2d785b118261dbc62f4cd1804a1af2667c2dd0d89333623b8483199705643624cc98d8610142494cc78d8606640ca86c50d8e11dc24c4cc5823e1b02661c1890d91330620f842718c532fe36781b90422076265ec6cf0a2e146c36881b903b132ee2c0869099731b4c28b861b0c7932de33e8694996b29dc6378a7896d7250c63689449943327443c8ca116d532be04980950d8a31741da8c7518bd327664c8c9d195d328664e8ca1108d)) (q (ReplayFast.packedGroup 6 0x213a73cc85319c7338c41b4e6999c620ea632cc651cd1343e5a78d0e99bb1de466e4ee78ef63372646cc8d1dcd323e6478e78991b32347744c8f991e3c4a77acef51de13a7674e8e989deb3bd47794e9d9d3a3a6a77acef51b3d3a7674e8d969deb2b9477a4e9d95c63a7277dcefb1ded3bf677e8ef89d433a8474f4efb9df6363a77ecefd1b213a867508d5a9df73bec5594efd9dfa2ac2750cea1155d3bee77d8da09dfb3bf46d14ea19d42366277dca951df53bf65498efc9d432a447504c8393e6320a781cf031dd93c167828efe9e0f3c1c7804f1b9e363c5a78ecf1d1d453c5678a89bd1e313c7e4c98f1e96d72dac7774d079a0e3c3a682cd051e21340e6818f229a0334047924ea79d4e24b467f4cf7915a33da677c88319dd325664a8cb299c7338c6734c95992a2db2671cce319c9325664a8c6899c7338c3f88ce10f6e337a66eccdd19b21e3a702ce051d2d3ef62a786ce9d873b0c35f4edf882e3b7a767cecf0da5382e3878e0a98ab31543694dcb9a56372a6b1cd630db13ce61b58f389db30e6476c4ec1832a3b02713ce270d8536c66d886c29a7f34fc3614cbd8a3232f27ddcd5905712f065e086be9c4338843694def9bde1b62668c1850d9136a66d48cd097cf2f9c36d4fb998f209927dbcc7f058d3ed619e86da9f6713443634fb18c8e1b4a7d7c4c90d8d3eb626586c69f5707ec3684fa983b61b3a7d3c3090db13e9635086da9f470fa435f4fa180421af27cfc11d0d813e7608d86c09f3704543604f998cda1b627cbc6750db13e5626786c69f27125c3614f9189521b127c7c4af0d893e3625686c49f17126c3614f8989321b0a7c3c3e50d7d335e6948cd69f0b31e42b64f8398e20e3a657c089195d3e0663b853c98d731ac0674f7f867e1b6a7bec3450db53dee28186ce9ef331ec2e44f7782921b0a7bac1b30d913dce21d86c09ee30c3c36c4d419a821b627b7c4350d813db621e86c09ed710cc3604f69886e1b027b3c3e70d7d3d961f186be9ec712543614f6189261b0a7afc4390d813d7606586be9eb707e43684c7598ea08aa7acc1fd0da13d5e01186bc9eab007435e4f538c861b4a7a8c5010d9d3d3e27e86ce9e9b13fc3674f4b89f61b3a7a4c141090e1b127a3c50d0da13d1603f8f43807202aa7a0c5190c913cfe35b86909e7b1b4c23886b31d7a38843098dcc9e7717bc2f18c629e7334f41b38e3d0d793cde043809118b93af636986b30c7a3af43204f3598ea14a2799c19303321b1c33e86da9e631b4c28c85f70c793cbe36c834d1e5b0b747694de38d8212c4698843a9a5334a46f14f2b8d860e6425c8cc898db31b40974f298d7232ea793c4771bf5319663287b89d4f3a9c4ab4f259d4e2562791cea712b53a9675289ae9e433a944d84f1f9d4a26b278ec9d313ad3c6e4e989d89e33274c4ea4ea39d46279a78bcea313d13c5675189e49d433a8454d4e9f9d3e2b0a74ece9d15d53a6e74d8afa9d333a645814f13964a2c9a73cce79165d3a067408b3e9e233a9c4ae4f0f9d4e257a786cea513653c2e75289b49e133a944db4f0793a6276a782c9d313b93c0e4e989de9e033a8c4f54eff9d4627b277ecea115393bee7508a9e9df33a7c5624ef79d3e2b1a77ace9d15d93bce74d8afc9de33a645824eef9d4e2582776cea313dd3bae7408b40994b329446e4ee9964a2ca2773ce791661328e65188f69dcb112c2218c629dc71b0c7658493074e317a5dccbbf177202c2694c2df1a521b62770c2cf05a2318276fc4e50c26172276ec041008613ea76dcecf0da53b66658839f01563b5e01b86bc9dab103435e4c158db6305460c86a49da70c3436c4d599ab21b4a768c07701553b3e30b8eaf0c7939763698e5d026639b431e4ecd8c7a1b4a765c6c309362fdc2494ec981a6104420286bd0d8200f403b8173015536de36184bb1b6d3b1e65383731c321af2762c08518b93b0e2d983e307ce30c46c04ec18326065c36d86c50c9e1a92602cc0518c53afe1e38d8298b7316c6314ebd8bd237325fdcbf917f6360a75dc40706e6118275cc4770939386628b8e191d6f06e43684eb587820f1c62f4de1994e0dcc1bd8de10d793ace0cd84d90d893ac636c8175056a0c22757c4750da53ab62be86ad0d293aae7298ea983c607a436e4bc197822f1c0654ced862a0d02650cca700b2391266dc4950d8532460c886c899571af400e86e90041326e69386ce98cf11042334cad817a3172654c24d0155325e64b88549947328c652cca5195232646598b6d18d232546568c6718ca1ee43d98c9b116e22a4674809f106532a66548c9d193622dc65588549953326c45c8cf5116e32a44464c97992e324c6748856992f325c63287b918ce32b464a8c6916da32cc649883898cb31946488cd90ef61de466d878b0dd61e3264dcc9b194233ac433886519da21fc38c88809d4f1b4c4aa847512a53a964d48d7113553a8e75186c70d92278c0cb89e09d473a8c36d89e309ae2782751c9e31c822782750ca9718ea2a6274fce9f0da215f45604e9f9d3e1afc5608275157d3a7e5608589157d3a765738c7b15d13a6e57c86d31ab22bda74ccaff18fe2c02740cb3b167a3a0474bc6850d8d3a0659e8e05167539e65958b2d1cf2378e6f186da9cf339e474086d89d2b283c2708a109d27288451184f909da1b7a748c08b011e) (q (ReplayFast.packedGroup 6 0x1b1479b8df105d231725eecdcf17ba3182831c6170da541861338c5ca05b1b44289902ca0bf330463f8e10a0bb104435e505b98ee317a76fcc7b1dbd41662ec90578caa37f282ac0411ad202aa829c04f00a61b72828c67d0d31413e564859915952f8e5f18f58a09b329c0928460a0973ccc34c5049812a3172823c60b0c3e318a822cd451f59410e32a8f8ca083192c7cb503f8bfa1b3a759ceb30db53a161da8e8518b940be217902ea0633a5c6788cfb11b240c281ec28318d540ee52781eb149940e62738f4aa06f0e4c1d08c5ea0531b4481290290e6a3802815c6db078240ac75a503591c639d44704cdf945e290452e8eef1516337c7918adb19fe2a2478c8a5714b2293c5268a3d03d628a462e8a2303962882819c0411fc63e6a818c8eb19ee238c67784a5106a3192817c42918c540b626f8f46a05734cc3268d469c6f1b642a18e36a0531b447ad8e17036a4092813c5410a923ad2812c08f01163aa479b502399663b865888ee1161d408636d81950d8d407e2a58e54a03b02c437b80b4a037024411f80b0a0330f2c1e18c5ea02f34044b6501599663362809ca0f03762842808c9150242244a807c6c308f20ffc7c5500d9862317a70fcccd1c3e1b1a805c3990d7d36160db8d84a0131b646bd85ed1bed401e69985b4976f35bc5db8dcea00b00f465f50038db639047da4ee5922a3b944894e8b8dde03a47454b7796ee2efc62e50018f66010c3da4fff92c63a0c4b24ffd962236fc5874ffb91c603ec4704f9d9f361c847ce4fdb85b23f6a699c5911a6538466af8e109ff3028c0538df09fab119c6338fd49fef219c05d88649feb293c2838a4c9bbf377c3684ff39c8e36aa7f8c60d088e11927f7c5df0bd6318a7f6c5eb09ba3de27f5cdcd1f613fa61708dea989337dc6248d569fcf188c34d4fe58db2155c6eb4fe385660ab46304fe1962218bc5874fdf85963f760e28d849fb706f463a4fd998aa3e627ebc60d088e11927eac44718c53f4e5d88c5c9fa3293c2828a4c9f9728cc5178c691f953f3e2ec864b1bf93f362ec864b0ced3f2e5228a4114b6295c7778f1915162a2466f8cff15b63c8a7e4c6d30bb2399c6258f989f8f1b047ce872719893f1601e86bc9f870b8c7694c958b62307c6694ee984a6154c36c4ef19476295274cca3b14a13c8650a8a2499c7338c5154c83942a28aa6cccd9919053c5678a8c829b1f363c7904ef392f63c8278fc97b1e3d3a9e75389689b3f23fc48c4e9f91fe247a78bc8d511cd33de46a88ec992f325c67b4cef99de33da642cc8519c7338c78b8d999b3236466c88d8f9b1e3a7c6cf8e9b9d363bcc67cccf91d313b0e7158ec299f333e464b8ef09dbf179c76f4c97992e3ba2632cc65192933a66328ce89933319464c4e9798ca3a5a642cc651909338e6328ce29e2f319478b4d9998ca36626c8cc651b21363e6328d8e9d3f319474f4d9f98ca367a74dcc651d353bce6328ef29d33319474c4cf998ca33e2778cc651de13ba66328ee89cd331947344e7998ca39e264bcc65192d3f060d281d09f7f0a240e74c9d85de0aea64ccc9919393a5e64c886e99d333a474b4e699cd221aa73cce7910d5325664a886a9d2f32544384c97992a325a775ceeb168d33667758b44991b2c5c6464cb3962a323277acef516193c8e7918b0c9df73bec6594f119e2232ca66fcefb15a533867888ad2996b298465a4f0f94c23c3a634ca5f1e1d339651a8a489e0728d45254c819902287a784cf091e053c067848f009b47368c7804b6d92e6262a789c97313192dae4948b6a9df324a477c4ca39946244267acca3121d33ae6758cf4993b32747894e699cd2214264acc9510a139e664a8e7899cf2d245a64cdd8f1a3372773c78b1dcd3c963c68ee69d3b3a745854efd9dfa3c92659cefd15a933fe77e8ace9d433a845664f259d422b4264acc951071326664a8c989cd332547344eeb96723baa740cb371d01323658e8c8c991f2c6c6474ef595c23bd2791cadf1de93bee5478efa9e232a3477d4cb594ea32d2787ca73196934365388d0c9ddf29bc6864d0b94da342a78cca6b1a1534265348d089d47299c6844c85990a289a671cce3142d32166718a12990327fc6404c8b93fa322a644c9fb1911321e4fc8c869e2f3c5c6424c8393ea3212671cce319053c5e67189f69e0727447814f01939e3c0a782c9cd1e093bfe4e58f049e0f27247834eed938e3c1a78dc9c51e353c764e18f1a9b33366478e4f15937e3c72671cce31e29366667189c09e13269c7844da3934a3c22785c9a31e1536864d08f0a9e1b267c7864d5b933a3c32790c99b1e413a964cc8f209b2336447524f1f932a3a92671cce31e3d36464cb8ce399c625e26c7c97d19c7338c4b34e9f99c625aa5b5c93f16d53be64a08b6a9a0f24f46834ef79276341a682c9391a09365e49b8d049a0724d46814d019266340a6cfcd9f1a013a9e4978d0099c7338c7534d9f9262338e67189169d37246c671cce311f93bce4808ce399c6239274cc8e919c7338c4694cf999c6235a67ec8b519f933ee4598cfa9de33bc467c4cf7915e33e2671cce319ed3bc667188b099eb223c67a4f13911a33d2679c88b19e533c64448cf29dd33ba46784cef910a33c2671cce319dd3ba64438ce399c621a264bcce310d9326664c8c9699d333a464b4ce399c6) (ReplayFast.packedGroup 6 0x1b428a2c6c1008203e41568d74a2870c748a0ce050d3144fe35f83ef1ec93e3e7508adc97e334a47cb502d8da215f48164f4992c63d244b24bbb81562eec05a4ff39fe61b127c6cf8d17e23e3a614c69918521a4289ec6c3196201dc82e8f60a2770b7468d4f6f9ede1b02894d1290d7d44e669482f71aad3fbe36185571f163e242008d2507220e747f7910118bd44de51b90a31e41430e13d86dc97032e048615135994e016c23051338c4615cc34a513180aa44a2656c0b7195944be6a28fad1f661a042428c62a25b34347918a8922573c64685909314a544a638b8f5ca24f1a0487d4d1588223452802d0050d9d449636985191d99448e5bd8c5c984b42d476b84629f1b3e346128f8ea243160434a511f9e6e35a4056511d8b0216d26c6cc6914b63bbc5458a571e322a2477d8a531d462a1c77e8ef515b62b7456b8d8d1d4138b64338865213a38b436350c79e3a3c6c4dd8f1f2226431a6b9c8671ae6219288dcad91d3a2c4a88cc6bd19ba005479250ef9066022441a4cfb99f643ba88bc0d301b63d9a81ccf4b207244560e386bca227245422489129e472a2c77d8cff1e4544368868a22a01f35c40b88165201e1b127b4c031001a3e826f0cde10d9d3dbe7b787591ed1444636280d91c71443e30b86d2a21b13dc510510b88fe336a884c5410a92317a7d5cbe91f55441e7208f74a0271b0c208839f22061d8c7b050a1a142404c35e4f2395b63c8a882c8e3205e238276bc41508223b5c7cd4ed1806e3b42771c6c308223b8a881c6c308220e7c7b150fb8d8643ec63151018ca619da7ffc96312ca3ffc24186c6a1ff245448990fd8892048c36350fb9a4a11fc7c54e57a102316c72b50f996fe332a87bc5ef1ef143d651184f3144143ce0b38f3321e31c6c7ba4cfda1b642d25b5cd291c3d40c628c86d29f97146c36950d79a9e3d9a806cf6721524032657c0391c95351e33e8d46a1a7434c6575001a002435c7e54cdfa1ae400466f50d5a1aa434c8184efda1ae3bf2642d0d521a632126c8d0d521a6364274dd0d321aa3a6a67cd0d521a633e267accf516d53be667a8ef898cb434c6324ce9a1a633a2734d0d31cd139e68698e7899ef435467b4c97a1a6325a64ccc9919f93a5e8698e969e23435c7884ce3a1aa434c6714d8fa1aa434c6c74efba1ae3bea77ad0011de93c5e86a8f169e4740047914e9da0023a72670d0d719c133fe86b8cfe9d43435c7504d99a1a643546cc50efa1aa2362821d0d511b5329665288f4a1d71b4c0c486c303061b1c0c8818d0d6a185c34c90eb0d8211c420284bb189f3e2c2618466a1d7064430b81890d86060c36386b520a21b6c34c868101aa0c1417f8d59056a43ac36785191f623dd471c8e410d8a12d46a184771a4a313c82150ed880a1b0a5c4cb891ead43ae15a81391a4e1b3a6d8c6c3096211dc6d8500d8b5e38ac2d98549201943a636985f3197134f669e80430d8141ce369861720e5439e7578466a1cb34cc62f86891a8d438e1cc84b31f11438635f8eb51f45437e32b8d109c671b642ec86531c65437628b86d2a1b7111421f86dea1b33cdc05750398d9e0d9c81c4ceb838213843674c9f8626318274ccd3f0d893cd626d8f349a133a8c68490931d31402e0c5819120161b0a651c6830d293d260a18f490d8d33d66528cf511f623e465188e10e46238a64cd0d31932220443f8c9f19d5424e531909314c9435e55590d70d9e3ba455650d79556153c55650018da62c2430c8b06994b329486ad0d50d7a400436088d101d6233a86ac8d10832233a800c8cf08162342869c7b521a61b3c80086c106da1eca869c7b5008a1eca651c8f3194533ae74b8ceaa11f300c7d75013a026423c3674f9f9f3e1bec66250d18e723dc2864c13f2191433e50781c11421433682f8ccaa19709447d350c9810e37c26c2c2b31b09431e6cf8ea6a18b079c70050c396f637c2860c67d0d8d42fe35e90bd83723d527adce010e6a3d6a5ffc867079e21925fecbfd17fe360a85cd0b90d8d42ee36c8bb9048237aa85ccd451f293ace6fe876b1aad39067208eb2a16f315c69850b588c61d6423250b389023e22858c5110b2e16da857c373082211826c9cc1f1b25421e1589086a15b11ec7b150ab8b661d9c2da50a99eca2fcc7b350378d7e0dcc6ec8f65186240da853cf630eb63e22852c6bf06e60e7c7b24fe985523fa2830c26b20c1428e51187371441428650781c71421427e25d8f60995f3a5c4338865079632ba84ec8670792219280bcf1d123a3a9480b897ea13735647d3509995922b2c84bc287050a317284ac833012620d2657c84d19d232bc4195093949e1cec52650919a6616ca657c84d19d23a5c41a88651ae632ba816c6d106ee40b2847ca0f09ce2842846c5e709ca3de27d4cfa90e6a35aa845cd331bb616da844ca4f149a07bc0f286dca10f0aac6304e0d84823832842c04120e1420e3b18f62a103395c6258d46a0ff17742f48c62a0fb238c66088e098d731ac36e507b83321b1283cca230392288283bca29147932be1d78caea0eb1b047af875d1ed53db67b6875f1ed141ce6e68e66a0e3094405550218d0219e4810506f832a1b6a836d0630d21378e36086070c1e318c1ff8de29dab1b0469e80391daa3daa835ca4f03da2932834cf370161419e41983af1069365679b8d94a0cb)))) (q (q (ReplayFast.packedGroup 6 0x442c3614d099de23422896ca592259448630b86b9224133d66bd875108cd3ea67d486ce9df3329477c8cf522261b1a67acca51df233d4808892a994b326465288ef21421b148218ffb11f1428664c8ca511de410c7a4ce7311f53ffe7ff8f490d853a5674a86cf214239943684ef9924a3be26f0c4131ec141b67ce8d4d210d334e2c88cd29f27083c10a86dc993332647b6c8ab22b222a2867c6c3080a34fa732ce65219e1af265fc6c308ee438a838cc771d693f767ee8c609bdb182c6f64dd3983e317a6f6c6810d292dde66e80171e49469e5648d51159546b61e886c6a14728cc5228a47146e428c516511b99fe3a8456d911a98b33164631508d8836423288ac4e7222930062308c0108c936ce5428fcb15053f4e6f38fd2a353169c8d4817302ee1b046b886d91b6617cc36951a9a3521b6c2d485a31c5e185c3694e2f8d361a4433e81850d8d3cb62388460a34b0ad48d251a98da60d3c8d48f2d1c5e46b436c824f01b2146428d85170d9e1b4415a8041232a469c8028dcf0d7a06d468a8b769e5b1b4c79686c11c5e0d3c8d480d91bda1b146e986c7032a3dd26e9c6c3080a350a6f6c0d91c713cb606c834f235a1b6412785190d9e1b0471791a90d863abc79686c505ba37b476a8dd31ed641c47b04dd3880a1b0a796ceaf01b20d3c8d686d9049e1b0471791a90d863cb46f684051ba53cb675780d9235a1b6412786c11c5e46a43618f2d1ab210146e9c6c31a863dac6e986c69e5b03641a791ad0db2093c28d85170da2469c28c86cf0d8238bc8d486c30b4e16a42d585a31e5a373c65f81b50d7a2ddc206839b06ca3db41de84a71f253cb636086c300723b5435e8637081a350c3638cd10d2138be8d686d9049e0d3c8d486c30b52168c06c86d30a32146c28b86d1234e38bc79686c09c5f1b3c36c82b5008246546e782dd036a1b142598b769e5b0d3c25886c51e5a0cb47174e6d832238ba8d6d1a90d8616a406c91ad1cda199c25d84b5097a41b436086c51962421471c86cf1d5e418c8924e6d9cda1b3c28c86d29cdb46b412791a90d8603642d18e6d1bc243ac35e839b073e1d3c84280ab0d7e1b0469e86d30be63dac0c886391e7d43ae8d491ad1cda3784875824f007232f436950eb849e1b0c06c82b521d61b0435f8db707323d0c35e4de19cda46b412791a90d8616ac2d18f6122b6378420686bd007240c487586d31eca145c6538eb69cdb46b412791a90d8632c47b084051bc140c665e86d29bc31b0415a80410da632f482e51ada35a32c4836c5a90b56168c836832f06621b4c0c885190d7e37847b251ada3521b0c06c91ad097612f43608e6f20621b3a8d6d1a901b2169c2d491ad0d9e09343698df71ab239b40558cbd1a2a1af28d6c5190da546ae28986cea3531b4c2d185a90c2e062c34851a784ce09dc1474c9b9d5e0ad464d504585923182815c6c7210240ac82251a5a3421b4a6a3c6db09aa351a8d1c6c11f361b4c15a91a18a321b3a8cfc6c51e6e3fca5f1cbe31c2d46767578457089a1164612516782c2459a8cdc5f10be61b3c02086c0a33328a478c8a4314ad465e0c886be9b5b153c6d6507199620edc8384b7781562ddc05651958db2094480a51938322443c34c51918b060f847ae518f817a448a8c6d10f1975405e36389b92226405a5f5c6bf0afe2faa8a5c6d11c2e3804106914aa317120462f51898ae236028c3cca706e63f167e290be9e6b353c79a4d7f8d8a35fc3968dc89e8b09347a24fed8c423fb262bc46118ae11a275bc6bd1d6e3d52759ceb30db1415e36c85e120ad37f62f98dfc9f3f1b047238f9e9cdb1b646fb80411cd946163628f371be1460e01b8de91919345668a86c2a2d71b0401e916aa303093c7684e75806e02aa8bed17d1ce93d6e1cf80370d792fae1bd8f64a02b1b6415a8dea9fc301040574ce78db6339c7f0901497cb1b445f28beb1eb545fe35c85811ca945f663f902ea2f3329c8bc517b8562391a8bcc58901923d928bbca39214628da8bacecd22e7311c72d4bed97da1b7a8b8c56f0cf61a528b7cc6f21b542e63638c3f0d0242e28b6c6d30d72349a75fc6c70d063afa8b5c2b51f3545a627486bc97732ee41208ed2a2cf459404280731e6e35840565165815602d40438d609cc7398c76e51638d8e351475a8fb30eca3eba6d7c54b1b5e1b3c02080ac9cbb351423150dda1ba397281fc5f11d99448e05a8bbb2245323601b8039191a40fc36051618c321b4a8afce3d1ad1323601b8d3d1ed5327e7da8f7f05ce327a74ece9d19193296652890ca08732944854c999932410a8aec58f0b261b7a8adc4190d7a03b420a86c2a2b3036c36450e5a1ca1b6a879d0f30d913a2e74586c0a06740cc3604fc99f921b6289dd13b0db5451e8a386bea27b01e489e4f699ed21af2871d0e30d853b560208ed49f9b1abc7e650f7881e43da883cd71220d43c687886c89f3f3e7c360504d9d5e41327cecf9d0d813db67b686c0a2af3d4c3b98ecca2ab1aec369515388fe3d8a5efcb8717be3182654c0d9195144de51e8a3f226e28e28a8c6d902da0b747058df29e5b1b641278f2ca22335c42589110a29f30646fe4f4b9e9a305c7a5514d82ca38e289dc1a322753df67bf872d1ef9452e5b786dca2930b7470550f78c3a137487b4d518b1a35428a3c39f06ea3d9274ad0a11d2a) (q (ReplayFast.packedGroup 6 0x3bdc8db89871b423bfc64591b311f61b047fd90f9120e24846cb91b91306356c7768c89236a28cc7818b19196232446a386d91a3a15f453286d11826160c36985f10a3238847cb8d99008240748ec80ab01162e8c81d81d503a6075c7f78f231f3636e465980f301de2c3c77082d317aa414c70b4d998da6146477c8da31902329477b91b7130e368477f8c8b236623ec3608ffb21f2241c4908d972372260c6ad8eed191246d45198f030afa29945178a471e1e324484a86d107be2204609884d196228dc5208a5d1dde36646ae9115184601547a78f7b0e961af26ccd1af21f2241c4908d972372260c6ad8eed191246d45178a41072e2fd45ff8f251b3232146718e951de2342452c8d0b237a46c477e8efb15b63bd474e8cb315b22c3c75083331591445651b857d0da21b048d38d5d21ea308c5148f4f1ef628f469e874b222a44b435e8f55196635340748ee0a3c71b643608cb10d9205cc68e8df7189217948e251e1a1821b228efc6c9069a430436d51d982d2407404390549703395c7d64bb583221b228a1cd332155351e019808f01693f9e2be8fe6a38b060c0c49193224e1b1a860c1832182464a5b3c6c1006602bc5b38db8a24705ec61480370492448a627c45b2339334e66985b09d0b20cc41a906721de3a127f7d09918e2469a71dc2d70386092463a50219d4e3c7a6c6cf151e2e363478f4cf399e233cc440909d18c9398e0bd8c291cc602aa78ccf19236139866778f16a10b05ec842506982da41a2614c17b1ce93246364900b19213f8e7f18e8a99231b246488755073a0e4436986d90d6a060c0c486c70c2e30a434c8c5f0d0215147198d63187a43ea7e4d1611f923f5264dc03d197932463698c9119361b240c8872f0d8e185c73090510db539861c8839d0eaa326c3648c9103221cbc0c486d30c2e1b1c0cc86c508ee3904348856f1aba39848c990211a4a3e2a648c6b90da535f60e18d7c9937326c3698c91064a1b240c1834d0d8e1b6c30b8e3a9923326c36986b507361af464886d100aa1d541cc8cb10d92402c0c1871b03121b1c30b86990d2230a434085831fde1b042028471189d3fbe64d839b0d7a324436880550eaa0e6465881751fde313c75790f09fdf1d541cd8cb122b612347e28fef0d9d380e3408e0299371b240c886c9073a0e4464d91c5069a374436986db0d7234cc8b88c5f0cb6351c0c186c6a38b1b2438d86d3238a326c364839b0d7a324436880550eaa0e6465891430d822ed489486c70312433a5dac6170b061a428a1c6d3238a326c3649143176a32c41cc839b0d7a3244368805522521b1c3aa84770312185c35e80551a86464c87584130d023f1487d86cf0a3245ca5dac17521e1450e3698617238a160c34851c58d721b4a64dcc9b0d821014364839b0d7a32443aa839919621b4c30b84710da21ae402a86910d32160c38d8c4fa2521b1c0c4818d189d32de627869899371b241cd86bd19221b4402a83991962326c1a68dd10da61b6c35c8cb70e3644a482886c6996f160c65b81830d8d326e364871b0d921b140b390f120c61b4c35c8c9b07361af464886d100aa0e6465881830d8e414436281670db60b748e28f71175e1a448a185831bba2ed47ae8bc7978e2e0462e5137a34a44da5d7cf71175e37aa673cce70da541ae53286d117a241ac77091d8a3bb07147aa4c9199221b4a5ebcbd71ea933d66a28cf4a3b7321c8df8a2f20b540468e08d011a0624ac8088d9ea3b33c8c65951d7880a3e2a7f6c4131fd9475635e8f2519ba003c00986dca0b7320c5218e9514ba416a5bbcb770d79474e7ff8c86a0b732d48964ff790ca472c7fb905aa3a33fdc62f51cf9d4646f2899c67b2265473664491b4a397219c6568864a18709f486151c99a0247028e3c6c102d63a2a8e2c2dd02d637aa8e1cc87237d36ee79981951b752db67fb88649b1b367c7534cfb9a623e3289bcd591d99466665391989d0f1a0c2b986929cc31b14730865f1d0d405e6418a431d2a295c8958a5323623a8c67f91bd15b63a8456c8e9d96323a72648cc910c2a1ae42be86909b7b06643628c31185e36f26f2c4711bc93ffe7ff90169d2b3a5489b4f6d9eda33ea6d9cdb31b19431e7ff90c699bf36cc66f50d59eda4352642cfff1eda3a546424d919ffe3db46c84e9b9eda3a6a67ccf6d19f1325e7b68c9699df3db46774f219d2a3c82788cdb31e21338e7ff8f6d19c5320e74a8c829b1f3ffc7b68d8e99c336cc6704d999ffe3db46cc4c819d2a3202753cfff1d4d3be677c8fff16d93c4e7ff8ef91e2547067ff896ca37f3a5450c51bd9b662a1a652cca51249326664c88f0a377329449351b99ffe25ba8dbcfff12e146d674a8a1aa3673a5450e51b19b662a228d7cdb3151543e664c88ee99cf2c6467350a1948228a452e90a09fe71b1416a82d71fe6391c87c8c5ca35b03940748c60a0ef43d483b50d1a1a23b4a7fbc8671fee46b2722c34b0db5311e72d8c471d9945ce75791731d9d311e6238e449d6f16cc7158c2f18bd3ac62a685551d621b3a818cd511a2d3a3e74786c0a1231acc84850eba2b6039c7b187551f15466635e81bf01d23d52762c0731d89400620b840318c53c8e6d98a33145e291c52d8eef196a3c8c8008a8922ee4662732c2dd1995386e3098e1aa087152c7cb50a1947a44b66d9912ca217) (ReplayFast.packedGroup 6 0x3c4477a4ce199c23bd28ddd1bb1a0d32966528ef6a35f46ec77b4c999932242267bcc99120d43e687c8906992f325c67b4cef99de33da686cd0d235d341e68391b69def3bdc8db4d059a0a46e26cbcd97237133162388eaf19893f261668fc8993f327c36d506d82d641b279acc091e6936be2a88dae9d1345647444eb99d721b0a6d6c24f1b5947868f086d29bc3378436150dda2aa437285ccc3b21714286757813aa11b183c84650d1a1a21b627becf7d0db541e63678a3920f2428288dc97f1206446a851ca45214628e2681cd0323813bbe77791ae9917322c8d94d018da6146481f50578d92415c36c834d0db634040c186c6a0db35348369087238d3ae62598eb89a13308c8de50578d92415c1a686db1a02060c363512ba25634248d85057a0ae1b248d586d30aa247446248df70bca47128e8c6c920ae12f40c486c29dcb31ec7724bff90ca2ffc8e851d3a3a646fa649ce611b3d39a67348c931cf1415e364818920ad3a3625a8e8ca0af1b2482b86d9069a1b6c68081830d8d415e364818320ae46ac3648bd5213e443c34c869111f62d0c4ba8ef90d8632d40b9892b1a1e1b1c4dc911320a2442c3408ca50db639fc77b834d0e660d3c8db86d316322ccc56b898719b246346aa85791e0222043688a6519e644f403b806f00f612d435e8fef1fee27c436289910822389c6408ffb1b423d8c6cc8d5d1dfe120c2618e33191641942318c63236640ec63d85e51ef23b7c7cb835b147234a47738ce5199633c4077902299e7415c8d586c917aa427c88786c720a21b6c1a78d550da226e44ba8ef91256444c6528ef7236e261c7808b431a1e39fc1a68b3319b22b5c58c86d30e661a64340910b0d2223ec3618cb502e6034c4268d1d1ac612d44f886c51322320484a8ffb1b4233cc87c8eff1eda241c64588eb124246cc4818d971ffe46e46438983237e356c7768c89236a28cc7818d8f20d6336c8ad8411233a349435e8d59006e01547cb90bf18964784367506b9ac612d436285790902469c6ae8e3318c631ec2f2906b1f2e391c5b54d8f937225d449586c72226329477b91b7130e368477f8c8b23663be47808c8120ae46ac364910f0d22414436d834f0af235545a18d0f1cfe0d345998cd915ae2c6434c86810d8632d40b98bd51e46363c6928d591ce2378e6258f96a0af064436450938d7a01547e250418db217648204cb58d9246ac65a86d906a60d346e886db20a2060c3634cb58d821b245ea8189213f1b0c202909ea23f415402091d900de447a787cf0f196a424c52d4bf78da229945fb505597462e9403d9054a0cf419c62f8ed590660ed441a4c238da614642f38ecca23724748e451bd8da6373470a4ea399063a545218a5914a644ac75191b1a36246f488d5129994e160c1f09128a2a734948a951e18be214647104d478da614646a34d8f92ea1b0c49586c713723ffc3408eed190e32248df91b514663c0c791915b1a4a31f420886d10d821af403b803700aa36a46ba8f551716070c0e28fef20d63182791c46709863d8a639cee118e63ff2800d0011fa93d067a086cea2171b0c200910a97ab2f5464886c303121b22680c353235637448284bd597aa060c3644bf597ea0e5c792501d974240728c8cca72321477e2fe854b0ced46ae35c86d29b5b36b412891ab0b6d3c5e6778c871e2e46fc6cf9021945e40825eac6d30d721b1c5ea867d0c2e1a640c886c897ab2f548ef4cf1994a3bdc8db90f91d2e33c47b688eb121224846cb91b9131221347348cef1e2e241448e8d01238226147858eff191646cc6cf8ea713023c347768c89236a3c8c8df8c871e3a3a946c79095131d2f0e5318bc323c12f5635c86d2a3bf477c3694d998a8244246ae86830d2d42f601c90bca3bf1b6c8ef8d9917aa308c364834d0db211c476a84bb03121b0a76ac6d90be63b54362905703121b0a82bc6d90be636e482b8de29dab152c36780d31b5a32c488a8ed503121b0a88ad1150155308e36d834b0d91445638780b297ab1b6c8ef86c9069a1b642f98df70d92477c25d81890d85432686486c49b33366406986c89b731a442d08ecc9b331b6c6cc8db9069a1b226dcccb10db21b240b98d1c9b331b6c6cc834d0d91407612090689b33477c36c85f30d921b646fb84bb03121b0a8efd1df0d8606243644ff797fe3fda6c6c67d0d35472e2a68e54a2fb238c8be88e0a0370ed46ae4d478bb634d266fca651e1e3b8465986d12132337a8f1ccf11ed93d0628c8f41189a3dee7bd874b1e9d2fde81d8f2299e733a46794c6d81e631b25f9cbf317ee3eca816c6d10c4640b28f0ca4d1e454086810905a99bf41ac66f8c60a3bf1b4c35c91dea28b1b040b49144a043408478a4e85906620d404a8e84a3bf477c0c886c8a3bf477c06986c8994715bc65151df8da6185c8ef86d916662d0c68786d31922213447d86c119621a4460983df0afa22043688a6523c21b6c73f8cd923c635c424884b512ea1b244f886c513223be40c6834f0362060c84a8ffb12562b5c36389b919d243e48898da319e2241c6528c811eda248477b88eb1b2e46dc48191b9130e3ffc4c18da1190e356c77f91bf1dda322c64491b3236a28cc5178f03148e351c3678a39203647645208ba3207629747f791cb1e463bbc63291af19de363480b4d479df2368c6409113194a))) (q (ReplayFast.packedGroup 6 0x3e2c7b184bb097a32c43608e6f0d9e17c489250e78c2e1ad469285a322e5305635f9131197615bc2bc91b7201e03540c186c708ee1b1435a8c150912063486091930db61a3c26190e71c7130568db8e2f201e060c36384770d8a1ad40c68617182a12340c88cb7a09632dc75790f0982b38bc80781830d8e185c35a8de1182a43c40c88f6d0b4645ca60ad1b703061b1c23b86c50902317c6f086b51c823ccc0cc8c15220144c635f818d0afa1b4465d85830d7e46dc717900f0d6a185c898913d1d5e43c439786c701a62ed486091931c06412c36d86c51b7612d469f8f8908ae11346928c2520b20c0c5ea513d8d7e034c35a86bf236e160c65d857d0da2185c89881830d8e44f42328c0108c2111c20984111a4a1af42ec91b7201e060c36386170d6a06448c984c31db6412c36284b50caa352c33b8ee91da13b6e35a914103221764717900f21e23b6c6808e671b723f2c3678c4b1bea06e401e8f9705ea0bdc6e7513d997625d449586bf236e403c0c186c7222632944c389b90d6a160c2be86d10c2e44c4532857915ae3be44f88881227a12d425d84bd0d8a264447d884d212a3fec6d08da319d243e477f8c8123c6248464588eb1b2e240c4c18fff1ab6470c77691cd214628cc5178f03225a297477781912182464c5a186db1cfe3404367911f20aa2eac81d8ff721323fbc6328e611b3e3a9c78f8f15202e3364599908504a232c47648f22a27b1afc0c186c70d6a160c65d857d0da2185c898913d0bca17648939192a20346dc35a848118be44048939192a27b185c8db900f0d6a44f468e91290cee06443638e03196e34946258e66a2631afc8db86c10be612ec84f8de508e21014747835f0d7a034c8989197196e1b1a65dc1890d7d30661928c190d7e1ad430b8cba9c5f38bc1a58c190d7e1ad42c086170d21466e6ac919aa08717c48214e2f98321afc2c086170db61ad47174c039ec2300c7c44c19831a415a80cd1591dd20eec0554b6d96da406435f4dfd99563172871ce41032a3afa807c177201d32461cc8c909a971b0c6a590e31923324435f500f9ae205cc0b881650d821b0c362900f1bfa10147c54dfd8db21ad436085f31bee37f460c90591ace1b0c23b847b0d8e35740c286909acf181c3078c629913356c786899112fe39cc64491c8992701dc7a1511b99de446c6494fe99fd21b626fccdf91acd38ee0408e3aa01b1afc2bf900ca0bb3b4482e4f778d863ddc6a9511f82d2447a8f7c6771a82193432782fb05ae317c3628c7920d147b676c8f60a3d7063c36450378b22167c81b4dfd8db212dc6fe4e9b909a425474d501990ce40644324f778e563dda8f4c1c301023d528f3c1c323cb020463a512d948629048bb8a289df71afc2bf851306f63b0a7c1c57b1f053bf60438e229a171a246c14f838a8e39525e1c26917852fee2a38d390d9d3f0e36c82411f854116165904497fb1b1c5fe8bfb1f053bc61ca8ed9074a03648484f839d6a3e0a671c37b1e8d321636186bf08220dcc66d84690982383a745ce8b1f3941f62088cda99db09dc67651db8d721b4a6b6c69f0d3a360a78bc6bf18be15c48704e7d9cfa1b628ddc9b91d2e478c67b91bb1242365c4c488eb120624748e489851e163bfc6458f131e0232044bf8f0d1dda47345198f0321461b144c890951ffe319478b4d1f9fe2347c67accf5187a35b278dcf151e36476a86bc6bf1d6a435a81fc61b207d3b5e2028ed69b371afc2bb8d9aa20b441483e86c51ff61b026afc0f11abe1b025b5c62306f61192851ca332145399673286c4a1971b6415a90ca9e5b185c796506b82e2059486786c49ef71b3c28c8f7a9b1f46dc6588c91074e39d435e4f8389023e0a8dac5190da5308e36986131845351e36985190802104c6df8d471c36396a708ce111c3d40fe28a903e991324747308904990f34cc6ed85b0a3bb1af407491dca26301dc8984ed79dae1b027b6d0fb224e182c34c4f4384a23d0a864c6c51e6e31746fd90c91f1533ee340868319f5408e085916499e33d2c62f4c939d4a3bcc4c88ea71ce6324a721c16d1c852ffe74b8ce91daa2ffa719d0f51ab936663148d4699e7145c2d951018bb2440265ac20d1d213b767498f209bab37540554e6382f63b4435e807b1cc602ac3688edd04e6139c63a4bd5a36e32c4648874f18521af273cc6db05ba37d28dfcd591f963b327e7cfcf0db14716362816920c9416682c86d898b7329c0938460980f301c62d514186424502624c03919793dee7bd86ce9a0f05ec6834e839d061b1a8e8c4771f11343e2c1832b0d213d363559050989b31347a64ce799ce343a73fce7f1a1d44be89786c69a1f46ac68751bb924246ea8d8c8eb1931471e3418692a3671aec3694fbd9dd23ef2798c6d30c2e3cc25dccbb90db141e61bd8c429fcf1a047f35049a17a1b42877c833106a43bc8245099947228cc5228f0f145e426483c51c1a2123e5a8cdd19b1f3546e68b084609d2b02841884c8399063a52800d0251eb1310e2308465188635127a0c6cf1e823b7c8004f418d9e176c7a05079a0f233828dbc6c303121b22693d0d11ee2349c3674ef7923a3a7c87f90351cc1341e01980aa9f7b3f2c14685ae9dd33ba47de4ef5a12e31c46a84ce198ba42645fb50bda17a1af27c7ca2914ae28f478c8a5319fe473c7c78ce09e23) (q (ReplayFast.packedGroup 6 0x3b4471386bc9c6327c44dc898f12ea1b24369900f236e1b1461484b10d82063449586c722263ae442684771a6e3d8c71886b90c2e3b2436c8cb1210a1b3c28c8cc31cda304c5ff8bb51e5222048f18f491242365c4c18d5b1dda47345a18b35218239fc66c8ca320ce1b6c8838bb91a1e35548c988fb15ae44dc2308467217610fc263908d10ce0dc486a86bd1206474c6d14cc39d5e308c6614bb9a36e1b1436384770d921b4c8078c2909621b040c690b91d9234dc7b18cb11d722ee436c90850d9e146430b86b9166a2ed4736919321822d0c7948d551946160c60986db1cfe336489a847308da42342318fb317e646446ed8cad0492426c731508d93e226e44c789750d921b4c80791b70d8a30a425886c1031a24ac36391131d7221345ff888123c63d244908d971306356c77691cd20ce11dc85c8ec90db234dc7b18cb1210a1b3c47d8e3115ae110422284c710ce43544818fff2386368c35e908d1c4e318c6ed8f7a9b47299465289871b423bfc64590a3225a29747778a2f0da222047898da3190232c48428a3719ca1b3c42691b71c6a00dc02a8249016a3d747f78b7b2246338481d8a57202e3c6478a8cff1e3e2b6c7538e9d1b3e2b6467c8ea117ea473c62f907714a544d64f889b9131e25d436486d3201e46dc3628c2909621b040c6892b0d8e444c75c884d08ee34dc7b18e310d7239b46098bff0c2e2ed4794888123c63d244908d971306356c77691cd16863b2459a90c11cfe33646aa86d10db6464c65289871b423bfc6458f131b46320436c8cb1210a28dc67288fb15ae44dc2308467226a3e9c8c884c71dd209244338f4121aa1af4481803722463ffc7cd91dd1756470c0728b1919bd3dee36786c50bb63dec2778c5109d6314c27a8c5f1f220eb436f4c299a6e46dc36286c708ee3e2c0c486c899873abc8b98fd49d7334dc8db86c50d8e11dc75c4e319d921b6412786d30c2e38c436480d51d921b6469b86c519861b1a75cc4b31922127a661ceaf0d92403c8db84771986063475c8f8b1ec611842588cb10d82421461480ab0d9e1af469e8519211a0d847ea85db189a3d4a718c6c901aa1b4c8078ec90db234dc8db86c50d8e11dc7ba8e31176a390475c824f0c2e391413790891bd634a46158f8b1ec63d342588cb10db61b040588b67033e067419d9181210a363c76c828f0d7a1b3c35c820f1f264234713869120a6317c6ed859d1eba0ed47c080b909de44ba615c6c70d06360c61586b90d2942266ac8e4513e226e44c786d30d92403c718897501aa063449586c7222632944c38da11dfe322c77c8da31902185c76486d9236e1b1469b8eb9049e21345da8b431eea2cd423b8f8b1ec63d342588cb10db639fc36088fb0156341c0cf819d19b20ad48c082b11b1e3b6469e8111007e422458c86cf146e1af45ff888111c214646728397211a478c87c8c7311d6248465989031b2e3ffc4c191c31ab63bb48e690a3225a33c45328db3147a1ae45148e330d2133c63678e8719e1391636480d51d921b6436286c71a6e38c41278e4499e3137c6784e45a36e3ae436c84771f163d8c2588cb10d82421461486cf205a1af275ccc911d713b2689886d29a6f46dc2028d36a26344c436451058d163eba69bd1b70da634dc88291ab20ae116c22f86c922ea396c6928ec90c4a3912882c6d30d72441469b86d30d82456c8db86c50d8e11dc364900f2262063436c86170826104435e9125192601dc01b86cf016a463c61f91730bb63dd47e38ecd1f623904817844d18963ecc7c88e6d17f2406a8c7c6d30d9244c436c905d049246dc20886bd00ee104c30b900f0d8e11dc6a28d250d0242e47d78e41231e3dd40c88eaf1bda46446235125a36e1b143638477096632447c481890d91441606986c89abf23846af88e2988330f46209104987330e461f9104a25b28bc8964d378d92064469b86d30eda1b4c30b85830d2134de69b91250da6145c36885190d9e1db489886d9201e3f2c8db915b0802101420984110c2e326c36086bd21262ec439c823d00aa06e401e916b00ea35bc62e8fa11eb23abc098813716ca2f145e48e6720e63aa46df86db033e3dfa80ec5190d9d326e20284110d821af415a8c9a981b0e546065043a0861b626cccd990da52db66058b6c97fb1604348505d81a646dc20286c102e6417266fd0a319bd33ee67d86c49a4f3abc6934c0d981a2ff281bc59b206d410e35d904299db33b436d51e9a3d21af26ccc6b31b31390e72186d89d6315447584e8d9d1a1b62836d06d0d813cd66068f3498b7458462d4ba7974e407289ccee92271350e6a18d2296db303c5b64ec9a3561b1c89886d9069a1b6c33e86989a6f063482b4e6b9ab239ac69b51258da61da436786c5236e1b2489284b509661b641288ec8a24b1b143638cc3236e11dc36986c91cd6034c3b486cf236e449436c8f89196232443a78f430d79449689286d29cd705cc0bb8e6a9e9333dc7a491b0a24b44c43644d4b81b23b626a1c16f0d91439e35e804d1f8932ee2c08cba982b456c0a38f60a2631ad465d85811cd932ee35a86bf1cda1afc8db900f0d6a32ec89880d503061b1c60a81911c06185c82886db21ce38e436284b51a86352c86784111a4a1b0435e918120b1439e35f91b70d6a185c807913101aa060c36381911c06305465d8eaf21ce) (ReplayFast.packedGroup 6 0x3ca2857c18102fe42bc3614c9d993a2f5a62ccc5917ad47b68f68bd69f3f3e7c78d4d559f3e3552667cf9f199d328e6518bd6a2373e7c88d50378b022f5a763cec717ad31c6638903699133e7c64450e3a1c62f5a6a5cd4b17ad3a6e7cf8e9a9de33bc45eb4f839f062f5a5b5cb6b17ad30366068bd6a1af31c486b4d9b98e2366a78bcc711e2d46ee7cf91ba9df731c477d4c8598e2321277bcf9f1ded41e683c8bd69cc33e7c7304cef9f3e33ba8f1cf9f23c544868908bd6997f32fc5eb5187a30e2f5a5f5cc7117d53cd679a8bd6a31b46345eb502ba0562f5a7adcf5b17ad46268c48bd6a2f345e45eb513f98e244fa8b1d16317ad451e63891469d7f3afc5eb517fa2fe2f5a6b9cd7317ad447688e8bd6a207440c5eb5013a0262f5a716ce2d17ad36c66d88bd6a1c331c48704f6598e23d92869d0d317ad427684e8bd6a15331c485450afa15e2f5a5f9c58117ad429663890a4a04f409c5eb4d919f3e364267ccf9f19f13ca67948bd69e573cac5eb4ebb9d762f5a761cc711d8536de6db8bd69db33b645eb4eb59d6a2f5a6eccc711bb1372e6e58bd69b8b31c46e24dc79b8e2f5a6d2cda517ad37066e08bd69b3b31c46ce4d879b0e2f5a6c4cc711b1136066c08bd69f4731c47d14d4f9a9e2f5a7c3cc711f0d42361f88bd698ef0dec5eb4d2b9a562f5a718c57b17ad3f1e2b88bd69a6315fc5eb4edf8aee2f5a891c58717ad2f062c08bd6a1e70dd45eb519386e62f5a5b8c3db17ad46fe1d28bd696c70fb45eb4bb38eae2f5a5d7c3ef17ad2f1e1ec8bd6970b1d4c5eb4b9f872a2f5a7aec39f17ad41361e48bd6996f0f145eb5051877e2f5a82ec3d717ad412e1e98bd698530f1c5eb4e1587822f5a707cc711c1d3d9e6388f669c0731c47b24bfd97ae063c36986b90c2e2ff28a0d1591ee93d3683686c4a1e300dc8d291b70da5403e774854b1da546de80e8cbc99c72f5c368861b19c544c68988bd6a1832f5c30d837b08c1475e7ba80a1031637c43618e8323ad41265eb8ca706f64122681cd032226367a806cc712019415e5eb8173049e352a838cbd718e215fc28b8ec2a01b145c8064ec598e22f5c6588ec520e23e1a6fcc24f1bf146f626e86111ef144c63598dca9f3f31c443f4bd798e21afa8ccc5f10d9e17648ad84010822359470d8e472332310a5eccbd917ad2f3e01c80ae9fd31b64128816d1fd1358e25d840f1ec130ee61e8c3b1ac540ce8198bcf1f3d327628b837b188d42866588c9101613e9e8d4824f06ae31c435f8ecd1ab23e9c1968bfca1db31c435f818102fe43b46e04fbb9f76428464e813c98e331c435c86d298e331c489886d9237a415c8604c718d9231c436091310db205d48db8c91237a415c887819103061b1c80790f11d5e069c3698f4d0db60b7435c9141232a1b3a8a0c6c903061b1c0c8910f237a1b4c7a6818920ae46dc34c91411c0638547918d1b0c5a3492878cc710d821b240c1900f237a064489886d902ea415c88790f11852412c35686da98e31b248db8405097206245da51bd831a1b22633cc6723793fae7f586d298531b241a68c2921e141a65d3906918ba3ba480e824f18e234cc2db50c1a182185c36950c1a18241743648183201e1b1c0c68191031205dc06991b72262412c82886910d32450465b90f11a1e1b6c2c18ddd096241342308f2305ba0f746588d1b1eba2e9c5c88b9f170a2f1c1248baf1e5e02c40558d5917662d8c5b98ecd0dba46fc2858b711eb1430682e86c90306403c363818d032206240bb80d30d82430488791930db644c48258691228243cc16e8d0f0b06346c6ee904d232a11846338f230da61b3c1ee8cb11c2a3d745e08dbf22463b7c35e505d8d92060c807819120ba443c825505d8d9205dc8db90f10da6417430b84010826407435c91732325423e3638e5d1a8a423c6314e5f8c9a397a817d02f1a623f1a66ccd2905ba3e62859d0b30d85360e363847709aa360a667c903120a23ec7398e609e4f3c9c23b8cce982712048534d0f9d5e3dd2868c16721a1461674191849b2b36543624ca38b623e0c6a850a7a14e1b0a6a4c6c31922352278dcca51d2e478c6328cef193224846cb898919f2241448e91c9130a3c2c77f8c8b1e263c046408d9f1d4e26047868eed239a28cc78190a322363c6c6aaccf91b3e3a9c78f8d911ce626427e7c6d90d5e3f3a736cd2905ba344425e86d8a26344c43694de982c637a262cc39f0d7a32446588ed901561b042389182a2e73abc8b98c591cb52ee60c786c8a29f453c6fb51078db20b747058f26a3673abc8d990631a0140fe81f86d29d07120c7414c0588d2315c6024e119c221b125dac6c319223d828f6d1ed0d85301e2338e5b22ea301a842ccb119224212661ccb11922476269bc2cb0da14076128901c9d93326c3674eb99ad24072614c199032a403a86fd10921bd339e5998ce6984f16bc61385b0a01f1b24807818d20ad403e36480d30d92062436986c9201e46dc3628c2909621b040c686171d721ae47648b350db234dc36384771ec632c484286cf0a32330c7ba8bb5220e2ee4736919321822d0c7948d551946343c60986db1cfe06740cf8cd91c6211cc2368c77211a118c7d98bf323222fbc6ed8c5f195a02e405e83cd224609246ea86bd1a0e34f401f83610dba3d4463784f10dbd31de63b824118be))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0447c8f9f030a26e2618c18b0d8540fe35b913f1ca231e481f86c11862062c7278c2c9863394481f86c102ca30c48a08eaf21d130c663b8c0f1822353c7b386d3186233ca81fd03f03161b0a81fd03f19a21b1a81fcc7702ca303c6088d4f18f230a488b8f871a1e330c81f86ce985b06143618c3398661af2727c16501b2062c7278f750d863abc25d9182986730d43634e519ca21cc43644e51a356463289fd13f0d86364c363817f0d91364e6148d929b87370c364513f9922303c6088d4f18ee44fa81bd0a11cb305347054c35981e30446a78c2921e743cc7ae8f86a22b445461a8c0f1822353c72c86d2a22b445463b8c0f1822353c81b86c31ece1b247c38b8502ca27c44268cb122b225d456b8e511816469c5b68c790da6186c72c8517186630b4890818f0e6206146f286c70d8223ec8898f5b1ff646ec05a901902a216dc35d8e0aa06f3f440c586c89fa31b247e8817f0d8d3f4631190d49b2731dc6078c111a9e302c6c990d6a22b445436186c918ee303c6088d4f1f0e061c5318fd113e21b2436180d9206e26e44bb8ef91ca21b1c8898ca5130e3c046408b6d1d2e478c84a8c0f1822302c86b8b85109a31946778c991242365c4c18f0b1dfe322c7818c6902be469c63c8ec5191244cc7768759080e473468f86bd21462ffc7a28a5b11f21b3c51b8eef2236443478e8a2d238629047c74ec58d92036481b86c718f2302c63b8c0f1822353c762815f0d822ffc73786bd205a1b3a899ca631fa227c436486c301b240dc4dc89771df239443639113194a261c7808c8116da3a5c8f19095181e304460590d7170a21346328cef193224846cb89831e163bfc6458f0318d231e463b8d4f1d8a057c8d38c891dda47348518a5b1dde44cc81686cf23b23d1447c911b1e3a470c8968a571e3216ac67f8f1115ba3a848e78a5319063c546aa8ee706ba3d1a899ca631fa227c436491330d86036481b89b912ee39443639113194a261c5b68e9723c642544268c6519de32644908d9713063c2c77f8c8b19123bb48e690a314b63bbc77c8f0119023c0c6348c7922ce302c63b8c0f1822353c76290d702be469c35e8bff1e8a23e43678a3722363c748e1912d14ae3c642d68cff1e222b7475091cf14a6320c51e8f1514523554886911919ba33d46b080191a1e02c40a58f76a22b31dc6078c111a9e31e47b38f8722b232c46488f5d0d7a2ffc3608405230a445401c86cf146e1b244f8816522c644cc7318f0f19ee1b1a787cb7921d933de5318fd11ca22db474b91e322b231e435e8bff11f233dc8d7884d212a319467789031246365c4c4897513063c2c360911319123c14645911b1e0e47348518a5b1dde3c4c7848c811e063c3c63b8db51822302c8d389b9213a470c8968a571e3242345b18cff1e222b7475091cf14a6320c51e8f15145235545118a21221a3c9466e84ed09f233d467e846b0c423a4c1ac8c629cc7471c3644e519256471c3644e5998ee186c28b8e58a3cb0d4c36c51c7981e30446a78181031e1b1c31191c69b272e147c35133a3560d3c1aa91330db5308628c9130a0df111c72084d31f661a1c8374dbda37e36f46108d931b01426e0c286c8a0fb3d7483e50c3a21e1a4a891cc7722463d9a732c6ab2319458e0c591db2319441e36c818b231a1ad43694ff39242365a8c2cee9230a093c7f991070da536c61278ee9230a3fcc88386d2a13b427474b91e3212a21346328cef1372444c4ba8f1d223623e47fd8bff1cc21af44828db113223ffa8c5c64d2316458a5bfc61b1bc93f6636986d90d76145c7ec4ff3849e1b642fe824d0d9d43ae202847f093d440e2718f78a20f1b6435a8df6a30b12ec7094efd996232440554b799d5e34b25c1cb8316f236a2802c6cf049640125d2c167195a093c06c8df29a3346341a886c903320b746768167026e04c468c8ba51dfa32fc8c29107220643ac7f98dab16fe39927f9c2dd1bce2ea41a88ced01ee04340858e7d1b523fcc00890c317cd46168c28d489dfb093c77e4d19a31a1b241a8819905ba33b413681671a32352c84d910b23ca39447da8dbf23c1479616b81c323c9426e8c686c902ce0d440cc82dd19da34646a58eaf1bd63cbc08682d7199a39447b18d471f6945de3b0846299cb3fac36d4f039e0633948bb8a30a29b1b2406c914c9cf3349420086291cf140de0bf86c89bc71b4c2ec8de31ccd401636782b52009435e63b90d6a2d317cc3694ceb99d645a268fcc771a3d2ed636184bd1769418e19686d30d6a418c81b86909a073bb478389bb1d4a340c4bf513598ee34c47b34da3849e02c2760ce411d8240aa8e9cedf18523e1a86acedf238d419e52c8f2120cd39ce47188e11ce603f436050bb8d7a02040e18f56a0cf3434895504f95962b24142904f0db5340e74f8d0297ff05a401b8e4c993f354464f4e278d8610447ae8f609da311a42608e0e98df14643678039226e46da7a8cbbd1c11341e36781b9007208441268dcea15316848544dd58be61b4a7a3c6d118ee448c3118f46995b024479b8e09049235f61388d7c979f09445e74dc1880a37025f7d01d234a0c426c5cc7719e9452621084270d8a45246c54dc789d613d46e3513b8db60c5c89d5191a3523b328b1c64b0c9a458a685c6c71852342a841d0831ec13c6e22884c71f0d2f5e60c86d906a6) (ReplayFast.packedGroup 6 0x37a461486c917ba05948e386db0d120d5406c91852352302c6088d3321d631e46078dd51cae343c7278e8f19222f6272bcc19230a302c8e386db18221b2406c8d331bd21a240b28bdd1852064c7208d0b1f5a11fc72b8de118b21b4a875c6db1db243ac6f08c57032639045c04c579a1e38728e3c6c902ca2f746d286d118f20d2c0cc91c718ae329c8c98db50d7a00dc8eb914d1c9e3754089810f0aa247a466c8d94a3af315c6da91930d7a00dc65391c70d9206641a58c19080a05946f48c291b4a1b4463c8c0b181e30447e38ead23ae336c78b8e8322b2450471e811323d241928ebcc191bd230a47e38ead18ae36d48c986bd006e329c3648199080a05945ee8da50da231e465891d71baa02bc79b8f8b1bfe47a40848ccca3af36943688c571b6a464c6538cb1178e3f1c3648199069605948e38bdd1dd2475c08986d3217a40fc3674d2f806e059471e8eb90da5315e364819906963064202816517ba37a46148da50da231e47e38d9d1d5a339c88b8cb11eba343c6e186bd18ae11a48c184411dfa38f480c8d871a5e35a465686cf1f32402462591e097b30ee478b4db5983237a46148fc71d5a464c35e8ca7238e1b240cc840502ca2f746d286d118f236d48c18bd918f617b47c58f731bfe3a0c7088df11c3e44e41648cad1e6e023c04581031c9637dc13881c32176035c2a5914b0d9d2f6660c91930d7a36d48c18de918523f1c7568ca7238e1b240cc834b080a05945ee8da50da231e46058c0f18222f6478b849f22b245047418e3d1c9635a48328ee90d9e09c404081c3049242ec2fe8d871f9233645d68e011c3e2dd45ca8b6f171e3a425eccc1923261af46da91831bd230a47e38ead194e471c3648199080a05945ee8cb11f163a0c89c8dd523ce3dcc6ff8bd920be387a89cd1c70d9206640b28bdd1b4a1b4463c8ee9227237c48b48cad1bed36d623886d2a3af44e48eb51c7a19e37a28f3cda50da231e40578f3704e2479a5eec6bb0da532167ae8c849aef35dc7e591550b6535de6bb8be317b93ab66488baf1f4537461a98dd0986b45642a590dca1af185c355869aa2e31ad434d4de98d8e37a40c286c89bd337a48c64f719ee21adc8c64dd1a3560d346e891710db5306636186c9183205fc3634d938b0609b481f513f8a9614642db50d98aa22ebc86e4d2b8d62302c6088d331f8e30a463c8c0f1a563c5c6ec90ab1dd2154465886bd0d9e00e486c4c9f9f8e302c60890dd193e16d286ec6b11a5540fe35d8e5498331a0c36186c903163b7c8614d4fa326339a7e8c6b5231936963648da50d86062c7e84de98d721b4a6d2cda51bd231dc6078c111a9e31e46058c19207e1b6486e8623227e1b1c6c990d719ce30d48ac86bd02ca3dd475691c71c821b6c6da84631a161ac4220848b1d6544fe0c28c18a1bb40fc36c8de918ee188c86e503f9832302c6078c11207e435c0c286c6a1bb3abc86e503fa07e37a463b913f1d5e40ac86ed0dd08c140ae30d86d2a27f40fc0b38c191b4a37a489f8c0f1822353c6058ead030a450436d86c71c8234cc3588c290d1243948158f850cc2198c3108f790a1216da81fc1671832369463b8c0f1822353c63c8c0b207e44d475681850db61b1c69990d719ce45648a08dad206d44d660c8de918ee44d430d86d2a26b3abc0c78460a07f059c60c8de918ee1b4c30d86b30db63ab4757818f08c13a266568bce9d5b36946058c0f1822066484d914121ae1b1a60cd18d0d721b4a6d2d1ab1b4a0d4c36c8c190da537a66f491ab1b4a0d4c36c8e2f0da537a66f48ead1d1137a60af8de89d5b31dc6078c111a9e06640c98e410db61b1c3448d0b1852339c7d6848d08a61b0c0c58eac9d133a2481f8623181e30446a79135186e1a4a81fcbaf207d3a2663b8c0f1822353c63c8c0b0316063c0c286c30d8e100420884050826364c86b8ce70d7a1b0474491591962123c7ad8ee91a1e330c05a8fd70d9e1b4c79b8d250492176c7ec4de99bd21b0a673cc291f0d44fe89f86c919ce31dc6078c111a9e31e460586231ece474c65881850d8e30a43418d9b1b2645640b291650316063c36190f31eb61af436080391b8242d43678eaf1a1e39ec87b8e391c82396484786db0d5234cc8404e598db239646d151d39ece1b2463b91d3030a1b1a7b3c623181e30446a78f67186e1a4a7b3c623227e1b246738c77181e30446a78f671f0e2e148578f330d25339e1aa8357069e2d0c673513fa27e1b240cc86db1ca21acc3694e51a27e39440c986c89ca339443644eb39d661b3c8afc03922be32ba759c6d91d663fb471f4e518d8e44fc0cc86db0d12303c6088d4f0c461a6a89fd13f1ca2445481f50af8c4603640b28c791eea42bc35e8bff0d823c3c74386c6a15f3abc8578e870d8d40fe6078c111a9e40fc36391230d7a1b240b28623228e450475790aea28f451c0bf86c2a2471b2481f86c7181e30446a78c7902ca188c89191411d5e43b479f86c10da61b6474491210d7230bc6d651238c46303c6088d4f224630dc349503f8c463a1a88ac6c9227e445463c903f0db230c45b68ba5030a30ca5b6cb6d030a1b1a5b6cad7227e40fc61886d913e2059484a884d222a303c6088d4f1816469c5b68c79185230d435e8cad0316063c4ba892b18ee435c8898f87222e32c48508ba71b0e092462e80372232)) (q (ReplayFast.packedGroup 6 0x3f2c8878e671ce234045db904917c63822680c5d90c6e310a69ac6d31cb634d42ec8e1a9b5f0b746d786cf056a09448ca9063062136be16e86d30d8e343c20886bd0802456c28c8d471b323ed468d8e05062a0c6c1898cad1f8636bc7938d011946114c70a8fae9f870b7435e80371f8639f4704810d210e36a45c6815c9b3336643694c6f880a1b041a5819902c6100420984110d7a00dc8ac8d0f0da631bc5d78e3d1c9a2ecc6a38f5905ba392c70683151a3636666cc8e1b1a11383670691509c970b741a5816303321b4c28c80371c7a478462b913f1bea3ed418a90970492392a7acc6d30a321b642f8854b1eb1393620886bd0da6343c20984011c9a0c5413b85191a8e0d1c7be82dd1c3a1b62637cbaf069645648a484050d8206640b18bb90d8e104c2008f75026e04c420886bd1df6443c63750258da240948148e53009a32d27b4c6d31dd2094436c85d91eb331547cb4c6fa2b21b3c20886bd22be0c5436886c11766456c8a286d31a1e00dc209840118de2f8c72d8ecd1b7e37346fa8d591efa0b746838d75050a1b640a78daf0b6d2f8e65386d104d22e8c35e81b91f963b1c5f18f59059631840f48bcb03c62f148128f6918d531be36984110d7a104c623846518de16946a28de30db13bee360834b0332058c5dc8c771df645648a48d0f0d8e3fc43698c630c36145c8ba4efb8d82058c63b80371df61b3c369907101b2093477e8bea9df70d2c0cc816317723bec06c8d0f0da6186c64e4dfd862637d28bcc26922f237f2736cd491cda33326f3cde7170636a45be8df0a01f14fc6ed900f1b021cac8594c2f8db2152c7cb4de98d921b4c6f48c2f22b230646058c0f18223f1c6488f169f8f37a47e3868322413f1e61780d91f8e302c6089159181e37a460c8f17196206b461a86d91a9e1af46e88da505ba31e47058bcf0d9e066435c8fc7181630448ac8519212242ac72a8d51201e0c6c68b4da5986a1b646f48c2f035a456460c8da50da231e46058c0f18221b6c34486d317fe03647e38f170d6644846a78cb122861af474486ce97ff37a461791591832302c6078c1119223c5a8a1cc0b18223f1c8a14c35985e03646178c3517fe1b3c2a58bdd22b2309c28c86d2986b2f748c68355069630d436d4bff985e06bc5ff51879816303c6088f171b3a32c48c34bff98322f748c68de9185e06b48ac8c291b4a1b446058c0f18222ffc0c58df31f8e3c5c6ce8ead1a9e32c465386bd209200e48e380d701a206e47ab86c11a9a03a47f182c91f7a3f848f3808f06522f94700914b17d231b27ded18d1b4a1b441648fc71dd23ef47d58c9e9fc73f8c3604df381b230ba5ffcbdd231a30bc0cc86db01b230d661a8c2e9dbf3b7c341910f0d35471e60c84bb238d30be6f48c29183231e47e38ead1a9e1af4617915f0d9e37a45ff868322421b4a617c1650d912ffe8d58c191bd230a47e38ead17fe30bc36c816d1a9e1af463c8da50da232b46f982410492317479c8e09016a00dc3648353229236c47748c0b181e3044834846f1a1e066472086db1a16439434490072162360c23f8e831a523eb45b18dc9088e113c86d8f3b19ce10942458f6ea0d330645ff8de918521b248a4840520d217bc2f1818f1faa1a0c2f785e31a8a3ebc23f9046a2930614364506998322ffc6f48c291f8e3ab461786d902da353c35e8c791b4a1b446568df30482092462e8f391c1202d401b86c9080a41d47af818520d21b641a98c191bd230a47e3816d1a9e1af463c8da50da232b436d819905ba36548a48f27184633046a29104a0d330646f48c291f8e3ab461786d902da353c35e8c791b4a1b446568df3048209247048c0b20d21b4a617cbff18321b2425d818b238d2ffe60c8de91f8e353c35e8c291d5a31e4360816917fe00dc7258e3d1dd230bc6588bbb18ba092436c86c921aa2f7487586db069606646878dc31a5e16bc3698c2323c22f1c2f88f9718aa312c2008d7aa1ab443c86a4c2f9f8e37a46178683218530be6078de9181630646088f1718f230a47e38ead0d8205a46a786bd006e392c6d286d1185e1b6465682411c12361a617cde91816306460886c91f8e339c63c8c291d5a1b040b48d4f0d7a00dc7258ee917fe2f7487586db069606646688d0f1a5e062c2db910b0da6340461191e1185e35442f8845518aa36fc7d68f9705ba400a875cbdd0d9231e460c8de918523f1c75686c102d2353c35e80371c963ba45ff8c0b182234cc69785b69a9f3d746a751c78d92471c36d90eb186a1cc486c4c35981630446998fc70d9205945ee8de9185236943688c0f22b2445c61a8f171bb216d46958ca70d9e32c435e8ee904e2070c7ed8039217e2e246bb50d9981630448e386db21d634cc6f486891f8e436460c86c902ca2f7463c8e571dd216dc86e8de119ce3b048c98d0f0d7a460c71e8eb90da543766058c110db634cc5ee8fc71dd216dc86e90d90d92059460c8da50da231e46588f5d0d7a428471e8d871ad232b436785fd1bed428601c91b50d9d395e8e386db21d64364364816517ba30646d286d118f2302c6088e5719623d7477e90a10d7a00e479b8dd50d9e09c40e1854b23de31d272bcc0b18221b6c6998fc71bd21a243648165183231e46f08ce71d82464c68786bd2306392a875cde9183243ac35e8f5d23263f1c67350eb9832) (q (ReplayFast.packedGroup 6 0x32543628bb31bd216dc60f8d809c3b387465d86c303161b2262ccde90d89433636282f5055e433265dc6c901b23874364916319761b4c30b86b502ee0d441278c591ec2378484f8c0322b61b045f98f751dae466c66391a519c92fce30b86c917e645c435a91a922e532ee3698e1d0d9205dc1a884b50cce1b1465d80d90c2e1ad48b88f331a1e46427e6c665231938767e886d29c0b381468d4e37849e38da7eec4130802351c63b86d11a4a31fc20886bd22b63f7469bc401082634946a38c7f18ee34dc6305157830a1b2271bce370db21b4c8ab86c91c3a1b041a48ee90e260934122823b02e61b3c8208fcd0be21b146f481991c721ad48f58f971a5233b47e990231b2938de0c586c8a2af45243634e1da30a1b0c0c586c8a0831b0c25e905917693f363619185096a3b3682c8d3e9a773abc69d86131d9947ae7578fd123d61b0c3578fcd2082352c8d4910b1c3a34ec3099156a0831abc361824f049a410436785f11c6e36048858cdb1c361204633910318bd3f363578eaf0802104c8d48e1ca27f3f440c58e270d7a1b0c0d3913f0db61abc7e68d411d1a375c61d90fb1ab21b143678c7f007a3a2a89fc18b0332416474c50578d762e7c8df9057210a34cc89f86cea3a3474436150598d921b0c82c86c523b636ba82cc6c90d8205cc1a586c308ee3e248aa90591a9637e436950598d8611dc7c48cbf20b21b3c369854b0d8611dc7c48b9f0d921b040b98413080217c428c8677192a315432a915920963abc87d906f1ee941665cf8cb10d921b040b984110d7a104c200915b20921b4c82c8eaf22d639ac6fb914f204e34748c49116a0b31b4c5dc86c902e6351c2ec90590caa32e47a186770da245648c391089a8f351470d84649df72f048878d8c9773455463786c8a01b31dc8064e5f8db6317c6998e5e98df063c8c64daf9b5e036463784050d820d2c0cc81631772100420984110d7a3bec3688de90da6351c6fe8faf1f0617c47ac854b0a3230bc2d88c1f1b0235ac62f4faf8696066420286c102c62ee48ad84010826104435e8efb0da231bc6d780d91a8e37f43698de90d9e3ebc7b48eaf08ae18ec8198c7f18c642a47cb86531b0235ac7018e3118bd3da67d784050d820d2c0cc81631772104435e915b0802104c77d86d10d9e06e46378daf01b2351c6fe86d301a2035c01b8de91ed2359485e8d791b7e399c22e8eb5215342a48844eb59f2e061432986c71b02380c7078e311d69399e1a586d11b7e399c6258dc51f2d36fe36986bd1c36399c6df8dcd1bea32847da83151ea23f1285ec6bd0da206e43698ee9048e0284052823f1f2e42f46f38e1b1942399a6f3cfcb0da61b4435e80371bd2312c32a86531cce379c6d58d8122c23ae407b80f322f23aaa6b2cfcb0d820d2c0cc81631772104435e86cf0372034406b803722b6356473585d91aca32f46b781311a4a03dc0528c7f21ce466436e86c717362e7418b83469ed33ebc8ad84050d9e0d2c0cc86c102c62ee4200841308221af477d86d118de36bc06c8d471bfa1b4c6f48d291b8a3e5c0d78e6a9b8b15042a485a11b8a06143634faf8d9e0d2c0cc84050d82058c5dc915b0802104c20886bd1df61b446378daf01b2351c6fe86d301a2035c01b8c4f1f5e34a47b485d91aca349463f8e470596418c6c24f699bd23e5c2a091091b0235ac8878ecc9ad7115c0c28e0f1c2a1b1a627c4011a6a38846ac8c4e9f5f1b3c36984110d7a104c20086c122b636fc6e68df51f6a381418a8317062640cc7578faf1ad602947b490bd1c3632827d7ceaf0d8e104c2008d59021a3b3462a8ccd08a63e5c8138fae9ad71af436781b90d8200dc6ba8d6b177a2e6c70490e71c5137f636984110d7a1b0401b84130802456c16e8d930d9e451415a8251233a35d48db831101de34d416a8dfd18c1364e3698f830a96478428c8d930b6236fc6e68fb51c763bd26a3c6d3080a1b041a5819902c6104435e80370826456c36c82dd232a1b3c28c8d471f3a41b46ac8c7f062639e47104d478da636bc06c834b080a1b040b186d905ba4654367851918de3e0c8ad81990802104c20886bd1df61b446f48eaf1a8e36647da913b1a361b1c7028315062632b47e182d705aa467c77a85b1201e376c29f84a3181936be20286c1069606640b184010826104435e8efb0da23dd48a48d0f03161b1c3698daf1a0e1b648028d991a31341e1a584050d8206640b184110d7a10042098efb0da23dd46d78d0723664012683c34b080a1b040cc816308221af420084131df61b443698daf1a0e45243638d0f18de00dc8d48c5521c1341e6ac8d070be21b6416e8e769b5f1014360834b02c606647ba86d322921b1c09b81311772343c637915b0802104c20886bd1df61b4401b8daf0db23d643679145037239b47388d2905d243842ec8d651c36349462180ef01ee053c63f8ca7209231848f48fa11962382416591791c02452c5e5903ca1c31b647cb8ee90a8215248138efd21c2383c2d0845d1d9939b620286c1069606640b184010826343c7ba915b08221af477d86d118de45246d78f590d9e1b6436986c703160c5418d8313063e457c6c28eb11c8e39b2738c4050d820d2c0cc81631772104435e915b0802104c77d86d11a1e3dd463791491b5e3d6436781b9228a1b6436986c7026e04c401b8df51a6a) (ReplayFast.packedGroup 6 0x3ca43694d438d92443c36086d91c3631bc127835701b205cc36980371a8639d43618cb11f4e3abc5bc846d08e6343c3638e4108ee3afc85c8f6322b6104c76b8d25089a34e48178d591f663e543679051196e38546e38fb10d7246327d8c6c90d9e1b6412783570d8205cc8d486d3065a1a347698fb11bb634a43158f4f17da3e427d3cfa70d721b4a7d3c6c90d821b640b9910f1f4d2f5e361847908023d8a70dcc6f0d89454e361860922a6386a73ec2d51cf931be369910f18de455c7944c6f8d921b0488781730d8e31bc36480d90da62f5c36c8bc10d721a6c7d38f331a1d31be36486c10db21b4c8878bd702e62f0435c8f291df61a6c36d8f3305ba46543678c6f1caa45041968d2698df1b24774832d1e5d455636486d922aa31ba808c91d2021434636486d9069a0b748684dd38d6e46328d3d1bf173e469a810cd9f21464082808c8fb0d82356c786898f12fe3fec73090109f0705cc71b8d4aa0871b6435d9109208614647c18dd30b61462e36186c70c9e19343628de92316317c6c084131c493eee5e090c29843376c6104b91976616da77dc6ad1df52f6e5ed8b911f753b2e3698ecb22b238748068beb0da23f348ab86c70d92062c8858db70d860d4c0d681af03522ee417a8ec90db63a6483e8cdb0d7a456c20284131a72364c3674e999d921b6c5dc82f5201a36dc7e686c903161b0c1a991570d8e3b2c0d681a922b2387423b84811c3e1b146f48daf22123a646ee91e11ac61b0415a91a519461b3a8f0c2f51ab23f348ab86c70d92062c806910b1b6e1b0c1a98ecb035237d48f08e210d9e469415786c120be12ec2388f729d333f348ab86c71d321b240c586c308ee1b1476581ad03522ee417a8dfb1c3e3b2436d9159201a2fac3688313062a45ec65686c10d7a11c46424ec9977240347e686c903161b0c8ab86c71d92336c23b8c591b953b265dc83031ab23f348ab86c70d92062c806910b1b6e1b0c2098ec89b970c0c6ac900d1b6e3f34364818b0d86455c3638ecb035a06a48ac8e1d1d0611dc24091091b9630848d286cf0d82326c25d84711ac643347b94bb9a01a36dc7e68e990d92062c361835322ae1b1c76581ad177206bc8ac8e1d1dae336c23b84810d8a37a48848e950db6372c80e8f5d06221af469490a5190a31c471886351f493a567e691570d8e1b240c586c3201a3b2c0d681af1dae336c23b86c506a62ee40d482dd1d2a3c9a7aed01d189140368068f5d1b3a1b6a624cc49234145de8bb84689ebb3f34364818b0d86455c3638f5d1bd230a43448d830d893d7680682f705ea3f34364818b0d863d7435e8b9f1b6e3b2c8ac8e1d2212372c8da86cf18921b4a6cecfcd0d92062c36191570d8e0b7476686c4a01b3f34364818b0d863d7435e8b9f1b6e0d4c76581af0352455c36391591c3a1b4c80686d11b3a460c80f85190be2308465191890b62325436d8be7183a38447a78d3d0cee3b3425d8f4ca3071b3c708cfcd0d92062c3618bb922ae1b1c76581ad06a6402c1288311056a1b0425d84051ab21b4c2388f73055e3d7435e8cb1179e38746db9159201a1b4406b81a9219e3e2c3628e1f1c2232b408182c9174609a48124d9d9f9a1b240c586c31eba1af45cf8cb122ae1b1c76591590cd2152c88486cf1bd236740dc86c5230634fa6dbc6bb0da52ee676586c903523f348ab86c722b23874395832305e60c6c3618bb90d8212ec867909f0d8a2e7c8df8de9221236dc81886bb0da536de7e68bb90d823b2c39586c322ae1b1c25d90cf05fa1b240d482f3080a3e2c6fd809f1b6e1af417c91b70da53a667e6818f0d912ee67e6872b0d86455c3638ecb22b22ee474c86bd232641f47ae8411190a383c26084630ec21b4a74ccecb1c3a3f348ab86c70d9206bc0d4872b0d860c6c17982fd06460be48ac80371d32427c7cd915b182a336c7aa8669090243c46e585af0b62345c7188d509d333b2c70e8fcd22ae1b1c36481af03521cac361831b05e60bf419182f922b22e7c8df8ed721e23d5481886691d3244227aac6bb0da540c666990310b613b266e68ec89d9b12d48678ecc9d3337a474c5183994e1af48ad845723063d527e6c6b723193b2e3698ecb0d92062c7e84ecb8d923b2c3328fcd030a1b1c7138efb0db5389e7658fcd1ae21b0c3648e27096a1b1425d86c10cce199416e81991eea1b4c767832d17dd3b2e35b86c91c4e3b2c36391572319389e8d5835323193b2e76586c90d861adc8c681771c4e378488586d31cbe42cc6048c0b1dc63d8435e915b20b21b6c6e691e10d9e326c8b58eaf1a6942ce72f8e270da61b0c8858de10d921adc8c68f6123a242cc7c490590d8a1b6c6f481851a6637348c58fa49d931b4c71091e11d91397e7138cc89f4b3e9425f8e5e9c4f1b2436186b702ee3b2c5cf91bf1eba3b6477e86bd0d8200e43678e27219e477c36d86c50c9a37a462f4e278d86389c35e8ed91dfa1b048c190cf20f6343a765cecb0da5422e5d9908a9d973b2c2f882510d9d3b2e80e8ecb0d760c1c17d830105ee0c0c7b88ee90cee2eec7b08de12216416436d8dcd1c412eee3608e1d0d761b0c18382fb06020bdc1818f711dd21b246588c91173e46fc7ad8c9517762ecc5e382490b6e415c60f86db1b1241646de8c791a7e4322765ce1d0d763ba43618405203a3d8433b90cf1d96)))) (q (q (ReplayFast.packedGroup 6 0x260c827910f1cfe1b4c47d8ddd1872398474f91c912fe3c3478391cd2146357c63b85171de63c748e1912d145e29746988a631dde46b435c8c46a35b1b244f886d30d8205cc36c8bfd069a3ca463b8ef315ae24ac59a8b1911f63abc2368473235a426c83886c716c6450488981991cba367c4c78cb31d4e3c7c7758f151d02320c1968c8f14b2432c75186cf146e3fd476e912a9a631b244f886c102e61b645fe8e650db60d346a18f291f4e1b0c8878ef3209e31e44ba8e7f15ae386c4958b35163223ec81d8a571a1a34c463f8bcd17a243fc7708d9f19663a9c7758e8118de323c4c78f1f1e2a320c1968f209a631b244f886d30d8205cc36c8bfd0db60d3479486c318ee3bcc8278c7920261af401b89751cfe2b5c4958b35163223ec69891131b3e3a9c80b8eaf235a41b4838898f22823c7c78a8c831cba32cc7758e811fce0cb46478f21a1961b3c51b912b1e42443487a8d252261397636486c10db22ff463b834d02e61b4c5888b0f0c4e18cc31683371a4a465472e91bd0d9d46b635c86d2a02f1b24369851717fa31dc35c8c469abf3ca43688a652076296c7778d5f22ae1b1a698c6c722ae3ca26afc9f10db239947948fa712ea386c80986db062a35cc4268c6521a6478c6778ccf1dca357c4dc8f1d23861b244f886d9166a350c73286c117fa3ca47d38e1b2026443c36d8315209e25d46b9884d18ca434c8f18cef199e3b94730892b1e92248c6cb898311f63a7c8e4897f1e1a3c1c8e6903b1a623ff48418d5f137232c48898d9f1d4e1af401b8e7f15ae05cc58c86d3145e405c7758e8118de1ae4647898f1e3e3c547518b11161e0b448d68da91fbe3b845c58d75198a44da7efc2d505623f7a80bc6c913e21b0436c8bfd125623ec6b98c651cc2367c753904f069a2c64659901716222c3c78a82d11e3e36444c78b77210e39f46304d5f99a23ca2620c6b90d353ff64f886c917fa24ac47d91131b3e3a9c6a18f291f4e1b0c4ba8e651cfe2b5c59a8b190da6104c2008ffd19663bac7408c6f191e263c8638f1f238628bc7518ef31e2934c64f886c917fa350c7948fa712ea399473f86db15ae24ac59a8b1911f62f345e890ff1dc2367c6598ea71dd63a046378c8f131e431c78f91c3145e3a8c78a9157137130e636086c320261af479488e311c230e42168d310da231043638d5f18fe349463c86c320261af48418d81178240626afc8e311c203fc6af9035210e46b416a8fdea0331b2465886c1006e2ff40b986d321e21ae47158bc716c6423480c917721b6163c2db4c4199a23ca2698cf2918f234c48ab86c69a631b2436985171a621b045fe8c7711c2238c215842d1872310436190130d7a00dc0b98d4708e64674841917719623604222915d0d7216cc80c85b69bbb1b244f886d91cca1b045fe8d431e523e9c4ba8e1b0d86404c36d83151ae6213463290d323c633bc6678ee512563d244918d971306413c88786bd15ae1b4c6ee8e6119f2310461c8ffb1e4a33744c780131ab63c1c8e68e73032a1b1c7ff91c317ee31dc5e18d47233a420c72e90850d9e179c8de519d8d922ff40b98413233a0ac48be4d4798ee351c6c54bc383521b22739c9f10d921b047fd898f0db60d345fe892b1ce6470c6688ffe9ce71b2436088e311c203d47398c3918821b6c18a904f15ae05cc3698bc317ee31dc6988cd10d8e445c68784611a8f104c6a351178d921b6c06880d7222e1b7482682811efe2e647dc4ddd8d9227c436c8e6517fa350c7948fa712ea386c80986db062a35cc4268c6521a6478c6778ccf1dca24ac7a489231b2e260c47d8e9f239225fc7868f07239a416c637898ea0b727c4851904f15ae24ac47d90c7238628bc82d8ef31e2a3c7c7538d9f222633443634ef399a226e2772c6c91ae61b0435e80370db60d345fe892b11f63b947308e9f239225fc7528ef3131e3a9c0cc82dd1bba367c74d8d1b05060a0448990ff172641b409b91d49dcb23ec3608c391ff6263c752897f239224747728ef6a26336048414f298da6443c7944fa783161b22732c6c90da639940c586c91f4e03448ac86d90da639941a98d430d66386c3608bfd02e61b0c80986bd006e44c48d28dcd21161b3c80a82b5210632c45cf8ef116e23f846698d31231245dc5df81510da2306c60b8fa903722f845b48dcf172e33547e08fbf01320bc404b8cd716fa0ce419a8da91eae46b40f981f121fa3eda841d0830d85422e36186b32286308484590aca34b1b4c36091a5189137363648bfd08021b4c2098dcd0d663fac8878e5aa2631b245fe86c30da61acc774901d04a244c4367847b173e2f5c7b18c871b313e9e36486d90da639941a98d430d66386c3608bfd02e63e9c3618d3316f2343c3638e4108ee342c71a901d04a21b3c8458f63190f104c7f5508ba37e2e7c8458c869fd71b2436987610d8205cc2008feb233938d636486c10db22ff43698d330ec23abc70d8fa720261af401b86c30d6605cc76c8e3517ae456c209919d23463fae6ac8fea9a671b0470d8d430db23e9c80986bd006e1b0c36986b31a661b3c12882b5210a46dc5eb8e35082637348878e5a9c6b1b24361817323da1d8c71a4d338d921b0c36986b30d8205cc28c8d9917ae46fc5cf8ed91a663ba45c88d209f4f1b24369818b1cc9350e3648d430d7a386c809818b221e) (q (ReplayFast.packedGroup 6 0x312462751af8d921b4c8d78ecb1fa23bec65486c322ae1b1c76686c51bd241643678cdb090238bc8ac80d9208538be36490590d9e3bec8d78ca90d861b4c7e8834b22ae1b1c76686c5033238bc8858ecb0d8205cc68786bb18463d6266dc6c9235e32a43618efb0da63f448ab86c71d9a1b147178cdb0d7636ba82cc6c9235e32a43618efb0da63f448ab86c71d9a1b14717905919b61aec6d750598d923bec8d78ca90d861b4c7e8834b031e455c3638ecd0d8a066471786c102e6416486086d122ee329c8c99144a2ef1b4c8bb84c11c1e2ecc7c350598da646bc7e891570d8e32a43618efb09124162860cc77218245dc68784c122b2383a8a2c6bd0da646bc7e891570d8e38bc8a28d3b22b2443c5e08c41098a3e8a69dc6c922b606e465486c31d063bec8d786d31fa20d2c0c791570d8e3b3436281990d8205cc8af8d0f1eea2e8c13490c1026e04c40838d3b1afe3f2c80051458d921af40dc8ca90d863a0c36080411df646bc3698fd10696063c8ab86c71d9a1b140cc8173228a32ac8f490bf238a09a48cd8d0f1eea04dc09886bb1b5e34ec8608be32372386269dc6c91df61b4c8d78fd119521b0c0c791570d8e3b3436286bb1b5e37a4717910b1a76301c69a86311c41466e36486d3235e3f448ab86c719521b0c2408e831df63b3436281991bd23b2c3608173035e026c8cd8df10d7644245f84e21a2c21b4c8d786bb19521b0c7e88e2f1d96455c70c86c71c42454c2408c4b238132a636486d3235e062c7e84f839bd24422883c18b0d913bee36991af1fa2455c77d4e2f8d9246bc3698fd11eb6062c3614f5b8d9232c436991af1fa23b2c3608173237e3d6c71791071a963e0c6548ee90db61b3c35785f11f2e06148c54e2f9c5e46bc3698fd122ae3bee36d8efb0d8d38be88786c9235e1b4c7178ecb22aa1aec3608b9f237e3f440b990df0d8a37a40cc8daf1b02442476f8eb7183e17942ec863b1faa33443634c1f9f2e307c88e4edfa2b22f1c6878460a1bf46bc36990df0da646bc35d8fd11dbe334436350df896a2e7c76590df1b0146be8d78c6f131d46be36489f1235e368464586c10db22ff44958e1b21a6478c7a48d431e523e9c4ba90111cca1b6c73f86c320261af48878e23174243bc8d282411c5a213462e9119192e3194667892311f633e474f8d05130647244bf8f0d04a228dc36786d3203a469c5cf91bf006e2b5c59a817316323a9468190c7239a470c851912d14ba3c4c5e38b63211a2ea46688ef322b603a407286c708c245dc770911308da11146598d9f1d263bac7538a291d023c7c51e8c8f1e2a419a789ceb70da546be4f886c91b42322c36086d917fa24ac70d90d323c63d248d78d431e523e9c4ba89871e26404436190130d7a443c7118ba121de46941208e2d109a317488c8c9718ca333c49188fb19f23a7c68289831e163c246408f03239225fc78686d3203a469c5cf91bf196200dc56b81731e6e361c75b4f3793e23cdc4c78cd11a061b1c4dc8fff239a444c8e19020a34b1b2470d8d430d821b647948fa70d86404c35e910f1c462e7c8df8cb102e61b4c8d28e7522b23ade35c8bc11d6e31025d0c6c919621b0401b86d902e61b4c5d082491c0e45646be86d118ee1ae48384e238d9240443608e1b0db23ca47d390130d7a00dc0b98e23174209240408e0722b22fac6be86d09c471b2436086d91c36350c7948fa70da61b0c841915b2022443c80986bd006e399436d834d02e6388c5d48c5d04820b6c1968ed297532ecc8ac86bd175201c47038d87203a2df46d48da70da233ac6714e238db2456c35e8beb0da2388c36486c10db21b6c1a6817318ba090416d91a51bd6465436786d30d722f048b684571d85388e36486c10d7a00dc0b986d300e236a45be8e23179e3ba48bf86ce9b431b245fe892b1c36434c8f18f491e523e9c4ba8da118de263a6d0d1af130e368477f8f051376356c8898ff31305404636489f11c362ff47948fa71256434c8f18f49235e25d44c39011212a263c6d08ddd1dfe322c7948cd10d92386c36086d91a863ca47d386c3202635cc8278e6916ee404473286db221e31e44198ba31d0a3b546c0908322b62f5c36984131c6220d41d983b1011a0c545d586bd02e61b1c23b91d1094234e436882691fbe1ae462090b91e3634947d98c7d209a31840f390f11f7245cc84b8bfb0b6d34e636486c117fa31dc5f5908d1a723abc09b813108ca45bc8ea4d398d921b040b98d3917f63cd4367504f8d9227c436c8bfd1256386c86991e31e9246bc6a18f291f4e25d44c38f13202242544c78da11e1232047818e650db61b0c809910f18f22e8c7428ed51b02420c6ee86d31c6220d418a904f1cfe23ec6778ccf12463b946cb89831ab63c1c8e690a31e3a470c8968a2f14ba3344363911323a212944718e6120b6367c7538f1f1e2a31046418f1b14b2343481d8d3116d6298c8d6503b9c363ca47d386c318f2404476a8d812106413c3688a6520763ff26eecef31e51404636489f11ae62ff44958e1b21a6478c7a491af1e523e9c4ba89871e2621346328cef199e248c6cb89831e163c24640901119163c0c6ee50119dfe3c144dd89b9222640426eec6c913e21b647328bfd1a863ca47d389751c361b0c80986db062a35cc4268c6521a6478c6778ccf1dca24ac7a489231b2e) (ReplayFast.packedGroup 5 0x36066c0900aa35311dc8054ed388fe402a797c40f20153e2e6fd8f8aa37f46fc8054b9f973e402a648cc912015455e202900aa35f12ec80551e58916402a664ccc923ca46bc8ab90491e621b3a8abcdfb2016455c8f286c71a7e1b148d78cc91d063cbc7698bdf0db646a476c90a708fe450c367832d219546a68d486db23ca46bc36991570d8e304c6648e831e5e456461086cf065a432a769ccc91d063cbc1968ed2a35333247418f2f1c2646a41968ed2a35337ec80591e51992384c8d491570d8e46bc7418d4b214e11fc202910b23da10c469f86c517be3cf436d4cc9a3ca3cbc8ab86c71fca1b4a609d00b1bf62e7c6094fe59bf6402c7f286bb235e34fc66485f30d8a2e7c7c18ecaa0ff46ac83f918c9a7f402c6fd8477235e34fc853500b9bf61b0a86bc6db0da62f0486b4f29a31a1ddc8614dfb9bf63ca28f2d1e522ae1b1a8f2d1e51bf63cbc80586c3097a33246ab4ebb88e23aea8f2d041178247946c686daa3cb0cb48f28e370d8a458c65f4d8d8da6443c3558d8ca3cb47943608dfb1e5547968058bc1065a47947588baf1eca1b4c8ed8baf065e472c2d786cf06623b1a666cd4917be333275ec6d308e23af289fd0412216384c0554d2d9a5a1b228d4d1a90d91458e8b186c89f9f063c36450e3a1c61b226a5cd4b0d9141ae83586c89d633ac43644d41a3521b22888d1110d91402e80586c89c8339043644d118e4a1b22741c1730d91442e06c86c8976b05943644d4983321b226fbc34b0d9141fe1aa86c89e5f1cc43644e378d9238dc7974ebd9e7a3af4304907ea19f1b240c590ce9d973b2c6fb50418d9205dc36c4bdf85ba1b628f2d1e50d91412612886d89a7f34fc3615193a32641225e9cbd317bd3d6e6488f5a96ff1ae48c64dfb83161b22841d0a7210637ea63bcc7716fd450e36985f70a323cf2610cc210d66450a724ccb1192202ba798c6d308e21ae47984d3f9fa232448d784b11a7d3f466488405235d3f9625d8d578d921b040b986c91aae3f943698fd1031e3b2c8d786c11c921b1c0c5900b0d86410465f8d49176a442c25e86db0d8a3a0c20884131a2235047e7913f0d5e1af46a28d291ab217c48a98c571c3e344c68784650d9e41e47e580ef194e34dc7ee83291bbd392636991571fa1355e2a891ae9fcb1b243698fd11fca062c3614fe58d921b4c8d785510d763b2c36084bd1fca37dc6ab8e490d9e35640208c3b0db6193c36291071a922ed4741915b1f3a06ac7fc51078da6441c7e84c3b8d921b4c7e8818b0d921b4c35d91af0aa23b2c25e8df71ab2392461d8c911fa21b048208d15176a331c60186c70d7a0c5c6fa81730152))) (q (ReplayFast.packedGroup 4 0x41148624f758da22ed47ba8b8f064e409402882131bbd41fe80586bd20fe3d6c648910b1a8245346b886cf214e3b4c8d486c51a922ed48af909f17be1b4c75e8ced16fd35c67988c90a29b3cac648c6c119922dfc3694f5b9eb6324483f910b229a35c47ba8d2d2222390436291a9237e3e2c8678f2f1782438c67d8f8d0d2642dc7ca4d718d8a35c48208e831ba6433c3604c91992235c4688906b0d8132467578c91221632c480586bd1c263d6c8c291af01563f446464e13992232c480586bd1c2644fc6a580390d821b3c69e85f70da534f683f8c91221635047098d4b20161af4658913f1a7a00e43678fd11d5e1b0401a80b1173e41d47b58f5f0d8a47946f48d4917be390c04380911b02376c6e18def1e963d3c5ed8c1d09de347c368903920c23f5461e8c4508c23bf48a8914319d93f56885907f0d8a35246e18d1f1a823f5482f8c051a8a45846658ca7178e41745b8817d1c2e16e47d9828b1ada400a77ecefd00722dcc5ed8b711e523814861500b8da62dfc80586c11f9e185c75d500b99922dfc3694ccd999a402a7e8cfd1201531de63b900a9eb73d6c8054dfb9bf6420c8054e499c92402a77ecefd201546168c2900aa14f37ec8534d4b9a96402a84fcdfb213d3c8e6fd8f22997f37ec65f5111a222402a795cdfb1e55) (q (ReplayFast.packedGroup 3 0x37ee6fd8f2b1fca1b4a6fdcdfb1bd2429c6c08cb117be3cac8ab8bb51a9241fc80586bd1826412401c8fe91c9202ac369915916fe31dc70586d1062a09a40dc8c5b1a2e1acc7968b711d8e38aa796d1571e59345e63b91571a2e2f147008ca71e59316e35e81b918b641145c490be982737a48538c1320fe1b3c6ed86d322ae45fc5e38f2c9bf711c436950a797be455c5da8d49214e37ec5d18e0b1f76443c5e084c51d5e45047d14ba397463cc4367510f9f76443c7914ba397462ed48538ccd1a922f7c8ab8dfb20161af48248fe921a2390c3698b7f218211c436881b904d23dd48ac809b1da2329c8c98b8717a6) (ReplayFast.packedGroup 1 0xda62dfc8a486c723561b6c33e90d7235746ac3608cc916fe1b4a8d5d1ab1bf61b1465f8d3ea35746ac6fb918c9bf737ec3698fcf16fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2010000200000001100020000000000000010000000000002000000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2010000200000001100020000000000000010000000000002000000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2010000200000001100020000000000000010000000000002000000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 61, 112, 173, 188, 192, 225, 244, 253] 0x2010000200000001100020000000000000010000000000002000000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
