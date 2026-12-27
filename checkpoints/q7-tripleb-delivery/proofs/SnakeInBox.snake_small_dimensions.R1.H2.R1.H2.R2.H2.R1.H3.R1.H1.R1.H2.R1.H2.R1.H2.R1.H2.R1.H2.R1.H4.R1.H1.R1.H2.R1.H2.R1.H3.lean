import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125e44486))) (.fork (.fork (leaf 0x10213d) (leaf 0x11d88a)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2102202402803004)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x106a0b) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ce12422)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcdd94242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1422741081d)) (.fork (leaf 0x1762744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x101dfc260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac678cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762744c)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc658523e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfbdf03de)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043f841) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe0dba372)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3ac568ab)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x111e1c268)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd55a3246)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4781f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10760740c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb5d64234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11ee36270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1da1b43284d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x14620c11803)) (.fork (leaf 0x1a228448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf8dea25a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdedb624c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba3544e895)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1348b8)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd1d9c244)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x103e003fe)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x13a2444688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe95cb252)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb1d5c2b6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11ae2e26e)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23a473869)) (.fork (leaf 0x10a16f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc9d8c240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722844c889) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba354668c5)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x114e2226a)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x141852))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd8daa248)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c4e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x13e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf0dda256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb9d6c236)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x122e3e272)) (leaf 0x10f1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 6 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12d8aa)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3345688d)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x122814)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7e0dc17827)) (.fork (leaf 0x11719b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x102dfe3fa)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc8250)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x118e2a26c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 15 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc7d8830e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12f82e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x20220430841) (leaf 0x144858))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe2dbe37a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x113e2026a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc39857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124818)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba16c2684b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10960b264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x4e01c)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeedd63aa)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb7d68236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1398c2)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15222414809)) (.fork (leaf 0x16a2744a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfadee25c)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394568a5)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110e1a268)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x105147) (leaf 0x123816)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x105e04406)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xeb5cf252)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11a804)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x138840)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239464869)) (.fork (leaf 0x1021c434851) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf83ee)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1288a0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c678c7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13683c)) (leaf 0x1141dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12589a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12c828)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbcd722e2)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x124e42274)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da39462865)) (.fork (leaf 0xda1ac3282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbfd782ee)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0x12223c46889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf5de4258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e434859) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x17a2b44e88d)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10d613424)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xced96242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xda19416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c7250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728e3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2844e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe25bd24e)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac578ab)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13583a)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4346)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c27847)) (.fork (leaf 0x1be2844f81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1328b4)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7)) (.fork (leaf 0x19a2744680d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6d66234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11fe38270)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12222408809)) (.fork (leaf 0x16626c49883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12e82c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021f43a85d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x14227c4e89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x110619268)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x105603262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15a2744688b) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xea5cd252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11be3026e)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c64869)) (.fork (leaf 0x1021c437869) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcad8e240)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe45c1380)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3946a8c5)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11562326a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33857) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b5))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e264)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6604c)) (.fork (leaf 0x19e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xbbd702de)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13a844)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1b43282d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e80c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x11620c05803)) (.fork (leaf 0x16224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf7de825a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12681c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de33c5788f)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10e615428)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744d81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1035ff3fc)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x19626c45883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x129822)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1378be)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120810)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13a2540e815)) (.fork (leaf 0x1422644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17e2ec5b8b3)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11462126a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd7da8248)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x5702e)) (.fork (leaf 0x11218d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x121e3c272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11f80e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e638c59873)) (.fork (leaf 0x1021fc3783f) (leaf 0x145683286))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe05b9370)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11161b268)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd45a1246)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba15426845)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x106e06262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2744888d) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a8a4)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11de34270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63b4758cb)) (.fork (leaf 0xf61dc3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x121892)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130830)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe65c5250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c668cb)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x116e2626c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10c611266)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x73066)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf3de0258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbdd742e6)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x125643484)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da394628a5)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf55e3258)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43a869) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023fc4087f)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613266)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac718ab)) (.fork (leaf 0xf61dc39863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xce595242)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1025fd260)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x117e2826c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc6d8623e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043e841) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12789e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c436)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4246)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x132834)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x85)) (.fork (leaf 0x15a2744680d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb6565234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x18620c21803)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf95eb25a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63d479873)) (.fork (leaf 0x102a03) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3545a895)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10fe18268)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd1d9c336)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x131832)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0x19a2444688b) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe9dcc252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b62f26e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1021c43786d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca13424845) (leaf 0xca58d240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3545a875)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668c5)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x114e22442)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x15e2444788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf15db256)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12363f272)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc157b2f4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf75e725a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be33c4f88f)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10e615266)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x122894)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde19c17827)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10215d) (leaf 0x1035ff260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15623c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc838e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f63cc758e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13783e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc8589310)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x420740c815)) (.fork (leaf 0x16e2644b893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe35bf24e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17a2ec5a8b3)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x113e2043e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124898)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10960b414)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x10f18d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12b826)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12163b272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19222424809)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfb5ef25c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1021fc3b86f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x109147) (leaf 0x123896)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x20230440841)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x106605262)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12a824)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4561234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1388c0)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239454869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x121812)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1005f93f0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1368bc)) (leaf 0x1181dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdb5af24a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1338b6)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12c8a8)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x125643274)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc05792f0)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x14224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12d82a)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x114a27)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3344e88d)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15a29416825)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x153876))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c738c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728e3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11862926c)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc758730c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2744a815) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf23e2)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x20220438841) (leaf 0x146685508))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe2dbe24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x102175) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd65a5348)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee19c2b847)) (.fork (leaf 0x13e26c4781f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x108e0a264)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x87)) (.fork (leaf 0x19a2b44680d) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xee5d53a8)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11b806)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x139842)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1322240c809)) (.fork (leaf 0x1a626c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12e8ac)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110619430)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d439865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x101147) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x105e04262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f4768dd)) (.fork (leaf 0x19a2744688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeadce252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11c63126e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x1021c437851) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcb58f240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xffdf825e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x128820)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c678c7)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x115623444)) (leaf 0x3b83f0700dd1b43304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee1cc33837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e821) (leaf 0x2b7))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6a054)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf25dd256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13a8c4)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xda1942682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11e88c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12620c09803)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf85e925a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61cc3585b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12689c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17a2d44e895)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x134838)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd159b244)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x154878))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x103e00260)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1298a2)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11a62d26e)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c72869)) (.fork (leaf 0x10616f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120890)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe3dc024e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc5d8b3)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x114621440)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1dc39867) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e899) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x5a034)) (.fork (leaf 0x11518d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf05d9256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb956b236)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12263d272)) (leaf 0x3c43c8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 5 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f88e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2744c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e634c59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b434)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1cc32855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd4da2246)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xda19426845)) (.fork (leaf 0x17e2844f88f) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x107607262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb5563234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11e635270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac658ab)) (.fork (leaf 0xf61d439833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcd593242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x112a23)) (.fork (leaf 0x19226444809) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5388)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac668cb)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11762726c)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ce12266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x79072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf45e1258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x125e44274)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b945694f3f9dca2b4279ecf0715913cee7788a729e733bc45384f379de229ba79acef114d93cce77e8a509def3bdc5204f319dee28fa77ccef914653bb677c8a309e03288c7808eed14293cbe7808a109e5b238c3644f2b91ce16aa794c8e309d13c9e47282549e4b23940254f23867623e2790c23b0d8e23ea78fc08b06be03c278ec59d0c2d3c6e30e85910bf53c6635e882b0de93c5e60386e518113c565f38ecd17d13c4e56d859915b93c460ce88ec9b3f03c46cf80f69e1f01bc0344f0d8fd21fac7604da991ea0a3c6d482969e1723ac2fd89850bf13ba65248a4b1dc7149c4774ee5959a3b2c5674ef395d62bb4777ceef0b4a169c478814d11f93bbe4768149029623c42d488fc9dd72b6c4a38adc9dcf2be47698afa9deb15044794f0595722adc5468941151d3c260708aa29e0f3c1c5598aa31df63c1c77f8ef115663c245318a73150a3c1c7788efd15663c2455a8a9b153a2a345478a8114e23c145304efb94ee24fc53c4f09954629644998a5a9e0f3c1c7848ef114ea3bfc5338efb14ae3bdc5238ef51dce3bac7778ef31dca3b8c6bf8d7d13ad3b8e77189e49dcb3b944f94ef39de627f2777ceef14153bae7758a1a9dcf3b9c5154ef59dea28e2784cef11dfe3bf477b8ef915122a2c53b8a7914e6298c5328a5914a629045198f091dda3ba45098a15141e280c7258a009e13288c0728a1c9e0f3bc477f8efd153e2a845468a8f1e062a145398a651e0b2944524892d14953c0e5478a8d14ee24ec53c4f019e0227fc7638a009e033ba45014ef194d23b445354eff9dfa3bec52a4efd9dfa3bfc7788eed1dd228945138a1f142628545078a031c92280277fcef914693bf677b8a429df73bec77c8ef5146d3bee77b8a449df328b47678a2e9def28ec7648a3c9deb3b9c7788a289dcf3bac7738a189dd73bbc7758a089ddf3bcc77789fa9de73bcc77a8d7d1af6275277acee313c53bce77289f09de33b9c7768a169dcf3bac7738a069dd73bbc77589f89ddf3bbc7788d7b1af2274a778cee313c13bbe77289ee9ddb3b9c7748a049dcf3bac77389f69dd73bac7768d791aee2742776cee313bd3bae77289ec9dd33b9c4fa8ee91dd635d46b989cc9dd73b8c4ed4ee99dca27a2773cee71dd235dc6ba89ce9dd33b8c4ee4ee793d63b9647289e69dc723844ec4ee18012260c0054edf801226040054edd801225fc0054edb801225f40054ed9801225cc0054ed78012256c0054ed5800a246c0034ed3800a24640034ed1800a245c0034ecf800a24540034ecd8002244c0014ecb800224440014ec98002243c0014ec7800224340014ec591ce238c4834ec391ca23844824ec191c6239c4814ebf91c223944804ebd91ba002a75dc8db00153ae646b800a9d6f23540054eb59186002a759c8c100153ac6448800a9d5f223c0054ead911a002a755c88b00153aa6444800a9d4f1f440054ea58f9e002a751c7cd00153a8637980069d3f1bc40034e9d8dde001a74dc6ed000d3a6637580069d2f1ba40034e958dce001a749c6af00053a4635680029d1f1aac0014e8d8d52000a745c6a700053a26352800a9d0f1a8c0054e858b7e001a741c5bd000d3a062dd80069cff16e40034e7d8b6e001a73dc5b5000d39e62d980069cef16c40034e758b16000a739c589000539c629a80069cdf14cc0034e6d8a62001a735c52f000d39a629680069ccf145c0014e658a2a000a731c513000d398628880069cbf143c0034e5d8a1a001a72dc50b000d396628480069caf141c0034e558a0a001a729c4cd0005394626580029c9f13240014e4d898e000a725c4c50005392626180029c8f001c26080049c8b001c25f80049c87001c25e80049c83001c25d80049c7f001c25c80049c7b001c25b80049c77000c25a80009c73000c25980009c6f000c25880009c6b000c25780009c67000c25680009c63000c25580009c5f0024254800a9c5b0024253800a9c570024252800a9c530024251800a9c4f0024250800a9c4b12740044e2389360022710c4990011387e24a80089c3b121c0044e1b890a002270cc4830011385e21c80089c2b10dc0044e13886a0022708c4330011383e1b880089c1b0dbc0044e0b86da0022704c36b0011381e1b480089c0b0d9c0044e0384da0012700c26b000937fe13480049bfb099c0024dfb84ca00126fcc263000937de13080049beb097c0024df384ba00126f8c223000137be11080009bdb087c0004deb843a00026f4c21b0001379e10c80089bcb085c0044de3842a00226f0c2130011377e0ad80049bbb05640024ddb82ae00126ecc1550009375e0a980049bab05440024dd3829e00126e8c12b0001373e09480009b9b049c0004dcb824a00026e4c1230001371e09080009b8b02840024dc3813e00126e0c09d000936fe04d80049b7b02640024dbb812e00126dcc095000936de04980049b6b02440024db3811e00126d8c067000136be03280009b5b01840024dab80be00126d4c05d0009369e02d80049b4b01640024da380ae00126d0c0550009367e02980049b3b01440024d9b804a00026ccc0230001365e0028021000d3656002801f000d364e002801d000d3646002801b000d363e0028019000d36360028017000d362e00080150005362600080130005361e000801100053616000800f0005360e000800d0005) (ReplayFast.packedGroup 6 0x1cd2779cdd11be23afa773c0f5126203ea775c2f705e6242285fd0bf1dd63b9c7798f4515d23b9479d8f391e0e3bf477f8ef115922adc5658a771e063c2453c8a7715722adc5248a4b016e152c4744f0994a229947848a77156e037452c4f0994e629845388a8715363c245574f399e722a0479e8f05152d3cee79e8f051e762a6c5588f0715953bae8578b12a17f2c9c59290bf162a3bac58b50bf9e8a2b947a68f551df342bc5884f459e8a3be477b8ab1217e3cec54e4ef9958e3bdc5558aa3158a2ae44a18ab69def42fc54c8a971e06430679b8a7ca17f3cdc79c8a829e6f3cdc85f90c11dee3be485e8f00a1833ba452750bfa156297a85eca1d20a2287a85dcbd91dae2f6a85ccc151daa305a85bcc23216e308c612827b11f142de47a86fd184942ce66a836119a542d685a90b311f6348c4368d20a16b23d485a90b311f634844378d22a16b23ac69084131a4542ce69090331a453f3e7e78d4120ba34fa7e7c8fb1f9e35048368d3e9f9f3f3c47f4f339ac23b7c6b150b19ad23b846b54f3b9e722a1c79d90ab1dfe298a79ccf3921623ba479950b1a1562982774ca4911de292c7748f9b11d142be58388f30bca2c2278bcc091e2e23f41298c06a15b076447850ab94b2023452d50a9956e2ae42c1857d1d89429e62a8c6918d6316c62e8c4f12de311a852c4d50aa5428e76290a19da23b0a84fc4db0bf942762ce8614a1373b3413a822d0449426642889c11095405e474833b0662405c7c250979a1a0f8c687509590c2213a738c8f711de148c840889f1ce21dc2849c53909aa133a848c6f9211f217c427508d859a1d4447a508b9a1a0f54687508991da184c73c8e631d89421e47d880f136a2042842d07d0cc63eea841c76d11ed420632a88eea0ff07144844e7991da40c473c8612a0fb199c3358f88a0f70b3c1638ec2a0f323d42098da8a0ef020c7615075971e2e4433788eea0e732a465590050f4a23da795c8ed2062184c7778e791e5541c60f188f0a0df212c4d28852a0db118482e88faa0d7113c47f506985ce37dc175506784a20ee2832c7dd0fbe3b02831c5f711d5418637c88f9067223d282fc5cf11e5417645888eea0b715c4762505991ea0a5c6d488fb07460e6c7008dd91d85415e6fa8ec2a0ab156447450538e061c1476050518a060124476504f87960f34761504d87120e1c75f504b91ee1dcc4da8774a0931dbc47b504788be0de422a5045901623ea821c57f0b02242a820c82d1052209c4158ec50af215ec485503f9a1a20bc687503d8f421e9c762503b9d9e070470a8062a0731e843cf87a71d8a40de314890aa06b217c37f884aa067104443488f4a063183c476502f91f60f34099839ea05b23ec1e68133074140ae47a88f71d321dbc7908f2ca05323f412483cb204f0f0c4a583bca04b2e3c0f98b90a047146c2a950218c6a18cc485501f9a8e11fc6a44fcf9a7e35047e788a711ed40763cd87991d89406e4a481a2a0331f943f18ec0a02f148447b501596862d5a809c77711ed404637188831f5d403e1b98fe6a01b0fa4484500b91da3efc4a58f8ea01320744dc8820a00f34c476d8d32a00b32a417d8caaa00734346878835106e3b12800c20901f53ffe76286bb0eed3ff649780f49ff70c7447c4ff98b8a213a7fbcc7d19253f4e2e288810df23f4a76cccdd1db2337a7fac88110a93fae6a58fea9fe70c7447c4ff186fe11227f7c37908953fb647e86dd1d1a3f927e5cfcb1aa93fae7e58d529fb33f6447b4fe99052209c4854fe788be114a7f2c81f11f93f8647586891fc13f8e11e8fe29fc317347f04fe38d8a23ea7f0c8eb0bee39f42fa4fdf88be11327eec5931d893f6e18f88f89fb30b7c4b082e09faf22044264fd591da10747c74fd3909e272c4264fd19a1a0f3c6874fcf9a7e118c6a04fcd8e8a26343a14fcb9a9e3b746a84fc990ce1be42e6884c9f8f26bc33e4fc58b8a23cc34486990a76234433e4fc38b9a2142733ce671d813f06248884d0b9a23ca7dfc1a711d93ef618e88f89f771d2c3a6890a9f731b9447e4fb7864223e27dac39f12c20e827d9c8f90f6a0c7a750ce6f1d423b127d8cb8f03d22e427d7c73d137a1cea7becf7d11ed3eb61df896707813eae43385c51f5322047d3c6f910993e9676e84889f3f23ac34485cd1f3d3e8e22688fe9f431ad43964f9f91d6138443385f49f3b09cc1378ebe9f3701cc29488f69f3323ec1cd83a31bb20f2c7614f97828e0ee27cac8f10276078a7c9c8ed0b42183a7c8c2f905ea3b0a7c7c1a111d93e363308f889f171cfc4dc87429f131d3c3a48ec49f0f1c1c43d873a9f0b155c4744f8386fe3e0623b84489ef71e447bd4f7f91f20ce418f4f7d9d321dcc7bdc7951d893de62ad88e89eef23c423b8f75810a07627b9c8ed0c3226743094f7186fe23f41bc838b11f622bc7b34f6f81fe04047614f6d91e211e404481d89ed722cc45284509ed311e42244f678d7e20ac4064f658eba1d847604f63867223a274cc8f70ede3a643b94f61857a0b047614f5f9ae2360278acf1517e53d7678a8bf09eb73c545f74f599e2a2fb27abcf1517d53b9e7738b049eab3b9c5814f539dce2c027a8cee715fd3d3e7738afc9de73bcc57b4f4d9de62bd27a5cef315e53d267798af09e8f3bcc5774ee59dca2b627a2cee515ad3d0e7728ad49e83)) (q (ReplayFast.packedGroup 6 0x2f1c7ae4f5b978a3d6a87bcbc31eb542ee5df8f589eaf48247ab90bb177a43dc5e750bba1762f72904cba7240f2e4c902cb7d24072d9c85ecb551e5f2d0479fcb2d1e8f42bc58c4f4f957a42aa857d0b5215e3d3c7a38adf15763cfa857d0af161542d65528f3394f62a4279aca0f1e6942c65068f349ebf3d7c8588f331acd42c68588d6e9ebf3d7c85a8f331ac942d68588d6ca00f401c69790b51a4d401e8038d369ddb3bb469690b51a493bb68038d349e633cc48598cda9e633b646724ee99dd242cc66c4ee99db2338a7a0cf411dd23c5c6094ee9a17230827a0d0b7185d3d267a48f411e2e30427a0d0b9183d3d2685b8c2c9e973d2c7a48f17181d3d2685c8c1c9e9742dc6154f539ea63d2c78b8c0c9e9742e460d4f53a16e30a278acf151ea643dc5eb4f53a1762f927aecf5d1ea643dc5ea4f53a1762f8a7adcf5b1ea643dc5e94f53a1762f827accf591ea643dc5e84f53a1762f7a7a8cf511ea63d0c5718f4a9ea342bc58750aba1563d447a48f4115c142ae8578b0c9e6b3cd48558ee91e623bb479790bca403166c47751ff89c6446447451fd99963c8c66450579d9a23d414b8da920ae08928fdc8f511d200cc06a80d3051a24ac83d51f99b4a23d40808dab022223a41488f230aad40de3c9878f206e3dea81cc7a5207147de47f8475089147d67658169028204b2878cca9195641cc8785109866a442284ec8ed0c3a42728f9c8f906620c8a8f8c8671f4d43a647e847521d147be7658377026204b284fc8eb0c3e427a8f6cec9014a02140344fdf9fbe23fa849cec721254106764808900d1410e4138829208641028f5cec900de01a28f4c8f90f8a02a4192502391d214f48114fc1891e3f0278dcf1b11d53c6676a8f189f073e0c47f51e785d6259c17651e585de24c417451e391d215544c88f78a3c33b4c1e6813d035604cc0ae51df8a463b4433587a30a6d477622688fe9ffb3ff407c4fb59f6a23ea7e3cfc711e5476e76880a2a3b3184c47651d7889223fa8eac45311fd474e1dc88fca3a3185447651cf8c2e23b28e6c5fd11d5472e16e88f6a3933b3435851c7901a23ea8e2c81b11f9470e41188fca383207447e51bf9dba23128deced50de946ee40c88fca373208447e4edf9dbe125a8dbc0d711d146d619388f8a3670c9447c51b1864623e28d7c55311d146b62a888e8a357155447451a99da214da8d3c77511ed46963b888f6a3473bbc47385aca3433b34112519f8ee623da8cec73511e9466e39988f4a3330e6c47d51979d9604b28cac2df11ed464e17188f6a3230b8447b518f9d9201a28c6c0db11d1462e06988e8a3130354474518781b223a28c2c28f11e9460e7638026a303068c476517f851a23d28bec3a311f545ee1cc88faa2f30e7c47d5177873a23ea8bac3a111f545ce1dd88fca2e30f0c47e516f878223f28b6c3bf11f93b6e76d843aa2d7067c476516982fa23aa8b3c17711d545967678062a2c705cc475516182f223aa8afc17b11d545760ee88f0a2b7077c478515983b623c28abc1e111e1455614b88f4a2a70a5447a5151852223d28a7c80f11f5453640888faa29717e447551498be623aa8a3c5fb11d545162fa88eaa287204c47d51418e5a23d289fcedf11b144f639888f49dc33b8446f513b901223ea89cc44b11fd44d633e88f2a26f3b8424f50c187a20f5c4844efb91f621ac82e9044a23300dc01a88f509ce23aa7a1cf4322322b0455c8ab71df644645608f05156e2ae4561857715462a9c54990c114ee3bd453c4efb820e23a277bc0b111f1446688c8ef715463bec89b9119226a430454a8a7b1e6a42ac7748f311dda42f47978a0d1242283a89bd11911d22a3c549913521813bee5468a931df6430289aca77015629e280ecca9203a32aa899c17511d544c647e847b11fa051c783512f816a02cc75f512d91d21a0c2928f84a25723b40b481411e2144a6476813b03563efa893c209008203c2892cb3d0c422cfa891cec70df613fc267512191da187478e511f90fa447642889bf109142f685e8a209def3bdc5554fcf9f9e351288dcfcf1a85446677b8aac9dd33ba452650aba156297288bc27704f62204424511591e2022c10490aca22723dc36087af0edd4446424884d20321c6c267510f8c2223b2886c72f11e9442e20f84151211442647b8339067e23d43608776a20f34a443f8d2aa20b316c1618c5ca2073b4429187a70a6d44065c7865f172143fe6548797195543f66cf8ec2a1f718bc0e18ec521f33b5476150f7979a3cf45e550f5973a2e7c5c78b91170625645bd50f398b61d4462e50f18f3e242a877c43d05cd43b647c831d12720c9a875c29311e943a612883c2a1cf051c1e050e591ea0a5c48f8292a1c723c40f090ad078236dc82750e190c2426286fc8f706620b8a86ec1a511d9436e0a2814311e21a5447650d9864625a418e50d7910243568298848a1a71e4c3c7890aa1a31d7c7c0cf8111fd433e47d823307960e7a866c8e901b6247c06b50cb91f608dc22f839aa19323c4045847b2159431e47c832b069e0c9a862c41d02c61002861c70109b21cb2780c5c90ba23b0279ec8f304221a744764f0991da168c8184f0391ea396c730872a9de30c343cb88f69dff17842f18ec09dfb0ef447e4f078846419a79ccec7099d3cee2ee85d51d813b9647a86f910be) (ReplayFast.packedGroup 6 0x1d0299cc4f70e7d3f4e4338fd2a66f2cf43138b3ea66b00ec8b5533391fa34047e892411a0a3444981533197ea3f8c5fb532f999249bc665532d97ea3c845fb530187924c02995cb8f0cd22e42987d2391eb648ec660923d1dd24c3a813d02711f93b9647a86c11dc94ca628e8ec0a3173e6c292918aa64f3dbc07e5027849e409a992d06521214c8e6508cb2a64301ac8c7531f97ea4b445fb531d9d923afa98dc04525214c667098908a62f0cd47ed4e5da28a39748a3531590b621944855313932e418a988c87d1e114c3e9208ced26064c3667b930b9a0a3442984c35921d94c1e371887b0e893bc67788ec2a60b34a42128d2aa60742cc7768fcb22363d547f58f42a6030f1c48452f3a5e623f297fc8f9236225ac7ed52fd96da2e0a97cd2f9136e4bee27c88810e814be627c88810e7d4bde2809010a5eb1b5476252f3878e105c8b752f1a08a39fc8a152ef89a63ce2976cf8111f94bae47a885f25d31b04973d1411cbe46727ffc8f71efa3dec2918ffea5cb13742b89054a02f23ec42f87d3202d4b8e47b86c1115e4122970c8f509c221ac8a052df91d21eb427088e90a4a1a2c8d74efb91f61b042cb8efaa5bb23dc7628f7b0a46469a96dd11525b23bbc8dd52d991e211ec0a39114a0bb22cc82e88f6a5af23a42b7851f1f09405e47d929b2545444e47b88af22253d8e7b183390ade405a96ad1d708f223c2969c0ad015e3afa968cf21047223da967cdc11b7a461a966c8f5080e00cc8c252cba2ba25248ad52c9815a02bc93f52c79d824aec79c52c58392071c9364ead8b2a20ec89d4ea99d523ab442652c390ee4b0642c88529d673acc485516991d6459c4a29168a57f23dc11a82f523254af626b8f38a577175c2e98ec0a1130d5c0548328a013402447e4e958e761cfc74a9088a573172c2e38ec0a56f179c2f49044a56b136479c52b38fda23fc958c3850fce23f2957c5d911022122956d15112be454a955c08322b949e68979278a55323ec45786c1238d4a9e47485210ade3e12952cec51f121b5c3a252a391f6450c8a686bd254316547624e9ba29a3a6c822529f8fae1f64760529d836a06e47c8529b905620b47624ee39dc623a2838c8f122ae24d4838501b91da406c7c752998b9a218442a52978406082c484529591ee4a1493d80711fb1496692c8872a52708ac8d05291805202bc0b09182a51f093c8d0500fa01e23fa6e3c13322bd37266e48dc723ad4a3647f847923ae4a2e0e481c71d7d4a2647a802b24ed4a1e11791a0a50b06ac0d78f90a50708b475f813106fa071c940c141232d49fe1c183811d7d49f68b1894f226549ee0d581af1d8549e61ab8328a4ef23d411b840f230949d62e688672131409e81388fca0bb417423188faa4e723c409d81ed22b949c64758031035e4582870c5cd21c149be1a387af11ed49b614182851d7d42ee36d91c89e433c8436188f49eb732cc65a9005193a32046455221a17a48845cd92631e2a2eb47ad9265244e2e1c85d8c3d217248b45ce8f4b18ce499c7fb8bb118f232347ae8f49187e314c6348c7b191e48d4651923b196648f466092411dd242cc6768fcb19ee3d346828f5f1a223fac776911aa41f483c64f526b990e327a934cc871931499e6308c74a16f42dc62550b9986e312a7a5cc3718a142ee85d8f4a9eb33d6485c5265a17642e2931cb95175149865ca8baea4bf3cbc5bf50bd96d22dfa904cb6917093cfe79f8b56a15f42bc59a4f5796362cd27a9d0af165d484658d8b2ea427483c9098c9aa41f483c9088c88a41f48349078c76a41b482c9068c62a41742dc9058c4ca16f42dc7ac8f531eae2ff285bd0b718713d669038f5924122f02903d205240e2eaa902d203240a2e5a901cf2f24062e02797cf2f217a2daa797cf3f1e5e2d6279fcf471e7e2d127a3d0af1e8e2cc2787cec91e1d42be7a790af1639428e16787570eb60b1c85150fb8c4e06f487d525d8d42152292dc7cb09dd49663e586d0a4af221c3675255917e1b32929c8d30b5d49464698586a49f0d9412d524d86ca013a925c48104b1492624984669f9f124c1a54f338926080285ac49303ed3cde24980769e8b3d1479b50ab9e8a2a9c85590b5157d3d3e7a28f4f1e662aa2803d0071f9d42ce8598fcea48f342c68b52459a12345a921cd0b1a2949066848d14a47f33bc67e523d99de33ea91dccc51e6148e66538cb8a46f329465c5235994e32da919cca5196d48c663e8c94a45f31fc649522d98ae31b2915cc5918d948a662c8c6ea44f3d046214f15976a3c52912cbb71e29488e5c68ba0a4432e2c5d0521f971a2e8a90ecb5f16e9486e5b08b76a17f42fc5a85219a17e2d3a79bcaa71e9d3d167a28f3714fd3d1653d8a949ebf35647af4f439aae3d7a7a6cd591ab93d566ab8d5ca42f485c59c4ef9a42e2cda85fd217217e2cea7a8cf51163d485e90b8ef91eaa3d347a18f4515cd485e7a88b22a42b3d445904f5f9ab63d7a7e5cd4d1f953f3e69e8fcea23734ec88d50079a3e401a859cd1d200d3bb668d8eec9e6333447984ee9999e3ba276ccccd1db242cc66b4ed99db23382909cc85242331cc907cc5f241b3124905d0b718693d066028f409e93300c7a44f4b98023d2a78bcbff1e9542e65fd8f52a16f3d5c85b90b917f23c5c60550b9a172306285bd0b7184d3c565e48f149ebb))) (q (q (ReplayFast.packedGroup 6 0x1484762545591fa106c8b7545387ba20bc47e545181e224dc079520191f6480489d51e59f724792790c2eb12c60ba2968d2d11e4223d2a21d44311f5513e7dc8251289b23f48e1899d2381512e04582eaa89300f47fe4ee38d0614948d74f9b9f363b8aa23d3a9288b3b3c7615443a38e26648a154418f4e4a6ca1fcecf060a3b0aa1ec14323a550ee01d8ec2a8733b3c76254378dbe4722a1ac8ed0076081c7df542f8dbe50baa19c8f122ae24bc8ae543191da460449290dca85f1b848e9542d90ce2152a15cf3d0d2a23c404590aca8530824788542791d650748b054258d021a1c8b35423811603caa10c133079a0e92a0fc0f51b6a03c2a0ec135240223ea733d4191b3e41a47614e539ca63a44733541b988e319463390f3186642e2973d19d25ce3a74762541981fe020407b5417a70a46d2a0acb3d167e06f40e18ec2a8270d7c9bec08b05cd416e2b7905a9baf44cc6eb91669e6b040c08289089e7f380c7614f5391d6165c4309144a3d702248f54fef91fe117c7f75367a7423d3a95ac5450b9613f495a53719da63b12883c8f7272a4692981d303220e4dc2981c8fb220e341c92393cf26054c169828b2911d24d9c5478f5311da40549d68f3ea3fb441c8fe8f3518d631ec632937c9ea34c1459588ed11d62c5c9ae8f5116662d1a987d10723fa3cd49875333a20e4cca902d107260548ee8fe923a9db347f476c5215a60a4852932d32d24c93c5e9968f16a63f4c1498f9205175d3d269968f48a44f4cb49134ef9a60a3be2a08d3051ea142be98f9305215d485e9829216a4174c14996931f24153d6698f932d260a3d6285bd31f260a4cb485b525fa60a4c7c92f5203a60a4c7c9015213a63e4cb49829212a41b4c7c982932d241a31d2a07d31f260a3d4a903d305263e481aa06d31f260a48145d4540ba60a4c7c79f4f47a60a4c7c7a34f4fa60a4c7c7a74f45a60a4c7c7a252219e6a4cb488391fd24413cbe982931f1e5e2e1290ed2192439486e90c921aa41f4c14996931f241d42ce88390b2a00f441c8034eeda20e3bb291fcf35247d48f679a923c9dd347f47744f31a3fa331c79854099e6a33aaa03cf3519d93f8e29e853f1d813c867908fe311ed50160a29196a8073afc12782e6a80323dc11b833123954ffe0a39156a7fb1ad482453fba1ea2d8c5b653e590ae2174485509f91d6427c26d861f27c94fe633686691d894fde12882e6a7eb18e447753f391fa3b1494d86d71fc93ee61298fb8a7e3461c48e91b6a7df1b749a053eda34a26c48cf53eb8ec61d9476053e9815203da9f3cdfb1d85473647591cd27cb266483153e3a2d625447df4fd991ee3e447ec53e198b6428c62e53df8a02220c39d53dd85fe0c1c4844f9b9f3623ba9edc27504f23afa9ecc8f9066a0c8a9ebc8cf255d4f5647b83351fb1436686c88f8a7a72ae42bb8ab69e0b23dc64190051e094f46478847b028e45629e7cd111a2640fc6808d02a79b23ac26a93cb8d1645129e4cd0d2752343a9e3d31f260a3d1c80a8f3f224a2caa9e2d105189e30c461d53c391f20cd4192536fa20e341c9b79247200e3bb49e0cfcb22363fac9d853bf91fa21ec8dd86dd277b4ee49ddceff10914ee637b86fb1d814ede24888ff119e23ca9dac6f9109d4cbe41783df11f94cc647c827706720c7a85fc85f10a54ebe35c9044a1630d847fd5219a60a48648588b291e264ebc85f50b19df242fa789d35d16293cd667392b319d14c1656d930515b62b7479a8f1311dd3cd609a88eaa60b23ec9008adca20f441c47e8d2b260a4e4298fd31f1e6a47fc858531f91d64c7c79a936711d21394858531f91ea42c401c8f34a65b4cb447b931f266223d28fecccb19924ecc8fe932f11e94ece9c288e8a763357c7af53af9ea2485a9d6d125162d3c1e78388fca75723fc23a900ea75320ec41c8ec4a74f109420d884c9b8f06ac6e3535fa6be4afc76153a58e8239e47c44ead9d5a23ea9d1c4250836214a9d0cab9020e2ada9cfc8fb0b2a1adc822539d84a20d4c1775311a62223b274fc02923054c5e98b88f8a54723ec47a8ec525461af474f919ca737263c8d553998ae615d448552e5a5ca23a29cbc8f71e42149482453959322404a9c9ce9d1d2e46929c8c88111d94e3e3718824a71b21b49c5d03311f54e2644085010e754e1e12691a0a70b4e143da834511e94e163d988f6a70700ac8c1532180fa4c829c0c8f904fe4dfe1a990eca6fb31e4987cc9119424c3a9bdc8f51f123b1435e919ca6f311dc22a537791d618742c88f1b131247329bac07b26414dce30e8ec4a6e3341c923930326df34446898fd119fe340a9b6c6b323914dae167917ea6d32cf40dd8b3e9f5b23f409e83cd1f5942ae8928b2b24213c166458c9d195d3d167a28f0521554d9e85891191e694d9661d8c4ea6c72cf43188b3ea6c3343441d8d0ea6bf23dc03882f91fb14d7659e81b3167d4d6e654830919554d664758ec324f600b48b453578e9e4be29aac47b04a20b9c4b882f0a6a723f477e896522dd4d4667a8d02a297022c0785313a626452a9a7cf551e854d3659e862f167d4d2e5b28b6ca6930d5c07c90691edd4d1e3f49340a07b32a481e8caaa68b1c448244edb88123b6a735d0131cd641229a1c24f23a54d0635a91c8a67f1094476533d850209f475f51db80fe476a99dc73f136e) (ReplayFast.packedGroup 6 0x472c6df9192aaaf05148f750f7a42e43da932d21724c93d7690b8f5ca44b485c9124f15a42e3c52905d217241542de90b90b6a41b485c9065221a42e4882aaac8fb08be0dcc8be55218b2a416a9b8d3711d854e369c6952111e941c62ec869923b1554eaa993f90cb641c2aa9cec527f21974838555184824682aa7c7e110f6214aaa6c2eb05d20d847dc8744aa9733fc47e932d1a0a4c0c9238cf5240a33cc81f8d10aa9302d40209182aa8f116422e94fcaa8b051c1e255439ba63b0aaa0c2ef1b720b9a917cc3b18aa429c9148c7b245e323c9198ca1295632cc92094bf261a48129d8cc8b194648e4a55924121663f2c9d88feb22363bb46888d0528b652fc6598f5b2a7f43fc64b534b973a43d4880934aaa7b1f7c870553ba90e233c8ea5539a8a64cbc7615537a7f223ba8e7c8ed0b3a188c8e75535967a18dc59f553391da140434c8e78aa63316c3ad8c5caa5f2e6c5b190bca93333c467a5447a65e511a72ece5d2932451aa96c8fd237627148e2552b99fe0eac68054399a1a343c41b9438a83b5074477552989f2187c8ec5457a8ae23daa23d453288d37666ec917ca8af515c7be54df91ee1e44a6f5527a67e21ec7cb54a180fe5282a91d52311f9549699f83ef10a1548e2118f96aa4340cc20988fb10c223aaa8fc08b06ae0b9a90bcbbb29a62ee291fd23f242e54745995217a42e2d2aa8ecb3d167e2cac4aa8b28a8733434a1c8d0ea67f4cfca8dc87b11f9546629f92bcaa2f19044775515891e4c5aa89c8fb0b2e1b04a88d13b138a4112a87c82d11ee4a6c2908f7caa1b1f6c47d550b8db613f47604df39be637dc8c84dfd9c0637f48c8550984864682a83c6390c82190c47888ff08ee123c7f8550591d61a047a94f9791fa11dc7cb550391f6471c4d9914caa03190c47754ff8a86151476054fd836206b448454fb9b0e360c47e927f08ee051477e54f990a6268442454f786ae367a783c8fd1e0e108c128897522e553d647a8331046e36a2a79ccb3297e516aa78c8f906a6536aa77cb171eae23ac5a38b4926ba2ca490854eda33e4fb4a75cf2311e9536e47c827129b553a64768f3b2061539ea4e94e5995e32c487f8c9724d1473647584db2399538e475861d0b26451aa70c8fd0b4621f48dd4f419e724af47a054df8d7e441a8e6ce592399424e71a9092a8d3414ca3454dd866e2422a6dc33123694fae9f59490a1273c0484954d998ca4414a0d4f41807223d2958c8fd08ea4ac4783521f915246fa911d223243e2e3c5c88b8716f625645bc4eb391f6228c8224e69a35639a48d74ebb9d763aca7e3cfc7226a3c5ea4388fea80f092c1a982e69e1b150c2a28f0ca1fb0d5c83490fca1c7438c47e523ba476501a798cf31280d48f6798923ca1ef43dc78b4ef99df22d2a91fd2171699501ea03923ea65b501c67c4ed99db232b465f4f499e924cb47a08c44a9af3d2462054099e9230fa76cced928113ba66618ee8a9ab401447b903d0c5a18a4878533f910a4cfaa69d4d311de1a3c0fe88e8a9a723ac34688eea96f38fca5b53879b124e1aa48ce392921476e6ca91daa9871eb4a6154b39c7252ca6e3cdc711d54fbe37b93eea9a323e41a9827123654d1e37f9346a99f100c207903311d6173484c52d58c8223fc321863925a93f9e3f088ff0fa61f9c7f388faa187430c47a50e791fa11dc8734f679ece23ea9cad05d08c93a7e0208e9ea8cb1d5c83d875b26e1422e6868d0f21165192a1cc3ed28714fb69f688f6a7c74f8c4764e9d9d2e23dc74e9395272553361ba824f21354ab695688f4a0db521c836889320d5532e7cd88e100e93cb69688f2c9eaf48547ab54c980fe03daa63ce15121153168d08ebea987149436088af0ef1530636088f4a97f330477454bd8a0240c2a5dc8ed10fa39e2a5bd4b711f54e1e93f9386a9734a1c75f54b7a53616548e354b591d613547a954b39c6a1d7436f9490a963010c07c513f915a44faa57c37b06fa3afaa3cd47911dd51eea3d88fa9deb134479c4ef79dee3bd447452e18d824b82a56c0f7124a03e2a55d23b247952a66198c3a9d3f029c0b08e9ea94f40fc47e54a5a91e524c48454a39e8e502c80a935d1651528607b892701f5527e657949da81232f476c52cba59623c29b9c61f26e5526e32486471d8152667418ec4a92f2ae40858ab6a79f23ec6788cf51a0e491c8598fcb27623fac88d93cf1dd9525615a8c46a927316c8468c5ca923419435c91c8a91f317462d82cb291b43cc47a548b98b625bc62e548991e644d479e89ad22b5521e24888f8a90b17843f28848a9071be49c68852a9031b8c7c3547f820e15f4474505da0ba23baa3ec8fd079a04fc9a953f1a7e223a2a3dc59710c24112a3cc9a9210151de13d86fd11e951d69808119023a413aa39cdff1d8551c65c18b98a79723ac27093caa6cf23a45479366a8df330488d8ee928db3bb4986d40726193ec6a0f927aa04b40947d88908a3b73dbc8ed546ba3a637e48b7510f91da1674441910f13464742860c103020a43047b750f5973e43d45bc8b82a08f11e4823546989fe170ca33c4d51e7151961ed8908a01b343468790972019518e5c793f91721518647a90eb12ba4542a0ed41d0b3223aaa2fc087231d50e61e783eb11fa3b0c41a9438a8bb32cc6888cc11a0a3ba4a2dd40719ed51660458f20a8af)) (q (ReplayFast.packedGroup 6 0xfd41fb8f6911e15976840866f2cb719944855659a7a623cab2bd05b23c559563609082aca722d44855651aca223ba94cc7d325315946457859728f1593e475861f09b6418a704c8f500723822b1dcb292c7623b2b26ce5b1f09592e0ca80f0a70739dc02088f510be1be49c15649a3523b12a70c6e329c142ee82990baac77503cb1d56479ef61484825564589fe3ce285dc6b90fba42ea8c1c6b921754b8e29292e2a7074e0c8c188f509ca1eb43609140ac8752ac9205641a3363b0ab1fcca9060a32aab1ec85f0df22152b1dd015275a528ab1cc7c71dc150fe6548cab26b650fc81e56378d824122adec8fb0d7e56f2b1ac6b90dba4722b19d1b92c63537ca2b562f8d72412277ac4f31de939ce313862f1d89588eb1195d911e93a5647685d90a021a643e190311d2a39cc8294e61a0a6398472b8ef50dba1d02b16c4f51deb3bfc77a8ec0ac572e3c5cc56298b3e4022b13c357229558967688ec4ac47478c8ff95f9abb257e47c25609ac123b129a3c75f0dbe4d1ab10d0b724cd587e65483011955587641888331215586e26b91aeac331d044c58744a57b13f495e56178eae3b12a4cd00519014bee73092faa66713fc7a054c7a2363faa704d18521d63824a63522f88ae116c4845367a0ba22bc8cc4e199c3223e2ad9d0511e495736ae695b2ab3f567c9b3501f98e2407c91753b1a03e4ec2aa5d01f2a954c0e80f932d26064ccca4c54a3ab9a567ca5153cfa03e4f3a909d01f26054dbe80f936ea3fb31c480f91fca60b567cae69304a78f5734acf93c6a61f407c9875205a03e4812933cc7124cd4c7eacf95cd263d48c663892309fef31c47fb50afab3e42ba7acd5cd2b3e3d6285bd59f2b9a42da92fd59f2b9a497a901d59f2b9a480a90bcc712b9a567c90b9212a41b567c63895cd2419503eacf940ea40f567cae69206a81b567cae6940ca817567cae6940a9e8f567c7a34f45ab3e3d12910d01f18e2488280ad5cd20293cbeae6959f1e5d4876ae6921ca433573490c8b5f16ed483e63895cd2b3e485c9074fcba03e3f2a7f5d01f1fd558566388c78ac2757345ae5611ab9a2d6ab07cc7118f556d68288ffc9feb176442f88cf0fb61be47fa560dac1a23d4ada9154ac1b1eb427291aea5c71eb497156098dae5824952560b8a4a1a0cafd8e5b235d58264c58740abf723d4341912d2bf6478ab03c7c309fa1cea7c6c6e3238542168428f8d1f75475647f91d512ae44e2b02c53b20b61572928c3591f793b5e3c78ed724a1580e476869909f653a2b00cfdb127a46d2adad3852b69494608986cb24a216128dcc8fd0b3a20b48dc55ff80fe03caafec5250d0623d429d905b1ef244b4afdd1ff2bf34e148c254e19176538273bc02b2a9139ee47e8e7b210239fc73b91b8abef081408494c8abeb1f0c9c455f391f2564c1ab81c72be344bc7de520185461d6c97d4e1986ae3fca73dce7b1d0a3f9298cd1792632466470c9178a59b23d419c92cca4175734638959f2416499caed920ca783407c80393c0a75354e476893a8a1b7436ca1551c7a83a471c4e39200abdf23b4280888123b14bbe27892eea4c3498487b55ed8c8223faaf5c13d078957a642f87db1095579e70195e59bbe3b0aaf1cdc31b5651caaf0c35d226d577e26f8ec4a32f04e40979196abbb23d4207917eabb7522c623501fa03e576c47e8d47117a352280fd01f11e1576e6a3847d1a91486eae68b5d243543d65c490f4abb33e144c38f78a337197c0f888f09e0723d47818e61137e466aaebc8f928ee3bdc1ab8fbcabab177c0b288ecaba7135c7268e4911ea3d0420790eaaba304c494055cf91ee1aecaca55cdaa022d4a9fdc8f116f62e1c9fd55cb91fe117c89c559391fe11e4abf4fef91fe123c7f75591ab22564c47a55c99c6613fcad1559191ee43b48da88e91e465642abfc8ff2afe475aae3c11101e549be93788f4aac732bcab155c591f20ce4ad44d99846e52bc6cc9184a8db32cca3655c3a8b63412ae0c8ff08f23f7aadfc5d9223d56f647d882b228556ee85c95b9a4c64992adbc8fb046e56da8ffd1ff007223aaadbc45f22f956d601c91aea55711e495555b3ab3e44944759415292e528aad8cb8f03da2e42ad7c1f116c62e445b69470ab5b23e48d9896d236156aea0e91c6ab5323e41ac95a7815246caad2d59f15464e847a355a3a0a64ceaad0c47922293d3eacf8f4f26cd567e53b8ef714f156765b78b832a5d5406a8088f2ab3714043e18746ab3311e42275597a812314aacac8f70f5a5642ac9c8f7236a43b43d788e92b231494841558f88be0de47f7895723a951be659946ea8db52fca36558d91f20cd4ac5c0a92361562624788f8ab0f1bfc3808ec0ab0b3afcac1c08905cd560647d885f228555fe4bb906aa7a718f431f8ec09e9f3d3c7a293d3154555f643e87d3109d50f647e927f04a250f2abdc51f210155e6384870b235d46e67f289bb237155de6d28dab21d555d66d18d9d21d5537619694dca6e30c143d09370a6fb11ec9be557384a211eca0955718c8223caab7cc5b20f63172ab6cc69214e316c62e953118761d5ca31956ba1ee2e645d6556998b6559ea328c5c9bb7376c76155659b9a42b2ab1d49d19e947ee47488eb11ea0d0c01982371bae47eaab0c2ad054643aaaafcf4b29b1557682882a50e75556e0989198aab3) (q (ReplayFast.packedGroup 6 0x38043d896d511ea25a467988eb08f223a4ba38c47189e32ec67f88fd2dc233cc6238c4f11d623d420788e90a4a11e467f88fd1c2a0a2c9878d0d1a1e20d4418883707da21c482d90a310e63de4b0c925b1f723ca476783572d615b8662d95dd18ca47fcb0a96e123c55b561ab808b04120bac83496d704ae492c799842f2ea23884245831b085a52b4a7b8e2d1b8607fcb6a4e0199e623ac23c88ef11d2149447a840f2e8e311c6278cff11fa3e148d780391cb657747948e1524b64c3c4398d0d1a1e400c70088311da239b4438927b1d6e509c840560b99e630cc61d88eb11e211e447486830a4a23d42079747188e313c62a9229214e583c9188cbb11da33fc47e96232c163c8cb5090791c2a4c3c6868d0f1c0220d441b83ed2bfa3b0c8518083021655341ab820901e63714ba7560b91d21494341962319e623c447a88eb235e582c01c8f2921d6461427584ed24b60cb419b833124a649544398c81203e390c7228e6f234653b48d388ad1e5a21c47558fecaea323fcac9928d03923bcaba7c19522b14c3e65d88f5261e5abc710848b2c2a3194a6c948f2e9b49948129262a03f38546198c3b189e315491490a72c1e48c447a8cff11fa400c80f96af1c42585481295b929b15d2e477863f20a55d2647788fd0fa618fcb3357478566547aba2c8ef11fa23cc47d87d30c7e599a8fec08b041251429f9ce471c8239149f956b78b2a421a987c8f5192e32ec98796152abe49949318b8f17224cac0f693e12d6e47f46408c4f29e2311ab92cb7b173254bcb929462ae870fac8be5741a4ca498cb9fcb8f1722518c0f881ed21f15aae682936f248e33d4679903f2d555cf65c78b9103e207b47b0573ba97e516c9b7558b86ae562ab7cc8512df25c12b47c1ad2d1d5ce69968d04ae6f343468788331d56242ab9ac8ef0c7223cab99cef706ae4362b98c1311d7d558e8299704a87f4ec46458f5b1a1a343c64e94bf07da20dca2d943f2ac64dbab97d4d328f15736b5c9202a2f745e44bb917aae072a3458b9703202a3b54ae6572da95e426ab95d33727c15ca658b88eb2abe5ca49328e431c8a498c85494a321795ca647a8b1711d6557c632926518b631749319465217a525ca51572798b63174a989616ae4b4d3480a555f9866557c47a564dac9a46bab91cfb905cd5c860999318a8372c5c47588ed16564d74b79548bac2a522ca0d571f989e5bf2b8ed27b22d15c6e82e91dcae334194b7356e986ae5ba2a79d43f29e55c5e595819916515c5608d9474ae273b4c761571191f244bc70c570f97623d72b86cd0d2a72343ab85c8f5006659bab84c357236536b6aa08dad28e55c1e5a39610adf75bec8c25705909a271c424550da71a103ca868850a51f4f6c9475703951a23a458b88eb202a528c99b90a8ae0350fca4f56ffa1f62cfab7bd4772ded5bf663296149e3f082478f56fb853645fab7cd477271a5bdeb3788f8adeb0a8c15690e4ade7484480a56f1a8ee4dfab77d29111f15bb60569320a6ff4dfc47c5477a8ee23e2b75cc8b19395ba604382e6adcf213c4d38852adcb217c3e990bf134e213ab4dc6f92d355b8e0a09114adc315bc2b890032d5d5b7eb4e8d0eadbb0d5c89790d8aa9752fc657954aa8bf44bca2f556791d6316c9f08289051606ac8b0501f98a648a47fb8c3311ea325c61d901f189e4d6cab391fcad6f325c9f0943f18d248ccb0794ab191e490465096b6adb740545b756d985ce37bcb6bd06905ce3c9e7dc8f26accf1784b338efeadab371c761554ba93a552ab69d33f0116547c05980b520d23ee41598def1d7e3c9c6e6924b215a5b462178e2508515b3e34c94bcad9b405485e56cb9f2241dab64cdd522b95b1e6579371995232ac9ad9370ab7756ec93356c5a17255a493356c3987a313a9b8c7a726e15b066329615191558de4509636ad7f1b04ac056bda5363f92b5dc13b2b415ae659e8b3f282a3b4473956b7a8ba4812b56d45b1a725ab2b57cc9719225aba83bc2ef05d6091483b56b5975a43dab59d01516de2e0ab58c2ef2a823cfab57cca124723d6ca5594bf2482516cb56cd052d573444b54ceed27815a9e0459126ad435a8447a56a584964682b51c4691c360bba85fc7d3217d454e01882c122a55a868aa892322a5481e9039264a6174904a2d930b24095a7e1be94af27b639dab4ec3eb07da3b0a886c4dd22195a6e3e9969b10f6269c85f569b90f64242b4cd2b32d2f424447d5695863e23e29d4cd0d2752343ab49c8f901524cc2a94d52911d952666468c9d29ca5264657569191d6115c91794fd2d1f07e48b3568d810252b2b45d4ff1d8213f479c542d8fc2233ca1656898fc64fbaa16c5cd28595a1eb4388faa10b071cae8507da0fa4212b43c8af202d5a0e7fe968328a15a160459450ad07389479a5681a0ba44e2b3fc8ad1156242ab3ed4ff2cf159ee31f8ec0acf31a644d59134acef1b0442f88af208942de85b920b24ce44146185675a172499ab39c6b5286d59c63ab9618acdf23d419c9184acdb190447f566b9ede3ff2b34d0532c0d563eac788fea3372e3c8cd8b90accf414cb1a5665822646b2b2fd65f11de190447950c987524322b31c4db0ae2478a9b6c6d326d9422619c9088a85b1be4a16566191d6171443094e2acbf5404b2f54699c6251a2b2fd65f11e618e4477565f91fe) (ReplayFast.packedGroup 6 0x33cc7e896aeae8f5d1c47d572fa2ce509cb975747a2fa25148bb524f81165a14828924eada35b44ba3973511e6574c99f86f911fa233cb7288fb2a02564aae9d33f11fa5cd4479974711de1be4ae992b325a9574ea4296890c7e4ef2b9bc5230f4e4fb2ba5d41b2179488682e845f2091384699e937ea49f0b9c7338fb91da63e243a04edf881a116c19e81fb1dbd578e1be94af267a4a42b68c8f111de18e447956038fc623b42d1863f2c064062ba3c8f32e8e23e4b9a88fd11de23ac71096d125661f843e987e30fca23fc47d848b2bc611e49278e1111d65b4495988fd0fc223fc3e988fb2bc623bcb9a88f92e8e23cc3f187e5249e373423c8b17282248fc90d961316c62dc45d28cf31a724edc67f933f1a321be4a7f90f31976488447988ef11fa5b443f1863f1dfd4886b3e884d1ea2218c42c961116da48841a98929055a0accba596ef2b094886623863916f62e0ca80863f13564f4cae08fa32d163f1c95e8c8120ba1c9426987290e361c8434f86932b3e30c4b0c8e6b21e2506c36b900328c64882708c3570152022c10494ad05d641a47338103020a5c840998e10aba3057cae855438066103c19c93db0531493e23c848b276e388499f88ed0bb259f4a2c83570152022ca8f842905d641a47dc86f908622134927938d2dae37b4b908ffd01ee414479e8741274a1c4438a85230f4e4f0c8d3572191f6040c08297211edd51661a9847911f602a4045951f28b241a41588ffd020604147b78133263238467088f35245e386c8bb55e391e623bc31c88f0ada323e49db88f32e6a23f4477933f223a178c9f793d2a10b02bc842524b8202575e0d791649d331c4438a8e6aae8f5cd447e88ef11d21eb429288f30d065d1c3f187e51fc646bc26b93d2ae8f23cc47488f92e6a23bcb3697470a7614f474c83571dee23f499f84790116547c7dc9341223a233c9db95d71c325b946f682a711f65d44b6b91271b36492cb6880f09d3318e4478574791de23f4b9a88e911e61eb43418525235e135c9f793d29d6b43cc63253418bc23bfcac393409d13406488e4ea79d82393ca7456d3a2022dea850cd0d1a1e400c1f683eb21415d2e15696a4accf217cabe573591de23cc3209734a10b4b4ca579084adf3082447656718dae59c2b20cb8f172207b4b2054f3971e2e449958d1103da53cc682574591fa20ac36b91c2ae6b5cd447888f511d64cfc47f847911f25d1401983392df2103caee970b2df6385413c82752ea2388418a842d0862493c04596d6adf323d447c9745067223fcb7c94872b155be647e88fb0fa623d447c974511d600cc47988ff2e6a23c499f96f90bb2599c4768ec92e964f6c0e381412b4137360af90849de71f4cb3396f8a5434a84843574b91ea0ce4ad3c3572b4d4c3e61990bd2a5e2eb4987574591fe5cd44789745290e5d2ca809592ae9723d447c88ff2e8a521cb9a88f12e9609e413a928d04ea09e4478847906ae4364059912f1de63734ad096d2ae9723f447a88f311f223fcba294872e662334475933f2e963c8cb00574b91de23ec45788e90a4a1a0c47a8f85235e00e4ba5938d230a0cc4a7690491d4e200c8408e891d6a4f92ba5c8ef11f61f4cb7387050e064f4aba2c8ef11d223cc47e933f2e8a5d2c29e853f2032212438193d2ae9730cc58b9411247e486cb098b6316e2488cb9a8a8d1e9e53bcb0893fb244a489c47888ff08f223e499f88fd11ea23ccba28b7b16da2e0cba588fb174a2ec47ae940911de23a43419747188e314c914956d2c1e48c465d8cf31a723464a8091352afe18fc31e8f3d1c42122c8298849109a4acc3f190192b823e8cb16905d08ae3a644b483150636578c3d487b12a862e94a77961116da2e0c61988f519fe23f447596790d261a7cb45941b2e6e00e485e952f2bba2eb470a930eaa87022ca4490ad05d641a4a7b8dc52a85578e47f88f92e6a23c423c933f11fa23d4479974511d62d8cba588fb11de23a434195012afe346469c8cf30a4a32ec710848b0c7e18f482988490fc6406495995c12c5a3e8c82e84571d320c544b482752e8e46bc01c95dd1c2a10b4218924f01165b5a987d0f71876313c9874e9991d21a0c89a8f3d0c7a18fc478950118662c5ca08923f2c262dc45468f4f29de58449fd8ba517623d74a0488eb08f2149447a840f2e8e311c90d9223244a489c5bd96231d323c8c2a791852d425a2c79c933320a223b41ab808b01e64b2cad082eb1ba6578a74cc8e90a4a23ac47a840f0d06588c6198ba5151a3d3ca77961116da2e0c629956d2c1e32046479229246233fc47e91af233e3a64ae98e091cde518c717900317324ec45d6961521ee30ec80f8c4f217a5ca4a0d967915455d2e47797050e0a1c0c9e95749841203c2ba2d73511d223fc47c88f311e211e447a88eb0bb223b4ba2840f2e925d2c77b853b2e6638842458357011608241759069295a03c4a7b8dc31c1a065476190ad22b204cc0f2844526315d2e47988ef11fa178cba587e327a55d2e99f973511e623e447588f118662c5ca08923f2436584c5b18b7124462a347a794ef2c224fec912922716f61764a0d90bd16da2e0ca978bb31eba5024ba288f5081e5d2447f847911de23a43419747174a2eb487b8c3b18aa48a4853960f246223b42f185e12baa34e468c974b2dce582c13c827512d2))))) (q (q (q (ReplayFast.packedGroup 6 0x53bcb088b6d16522c5c90888ed170648245bd97032c062a8ab19c8af2c65471ea7888f4a63f4c7c87b4ee39dc623a2bafc8f311e218e447754d991f6217c3609044acd31b8cb345729951a23a447a97292b625362a01c8f5267e2124a9294772309596e7a794ef2c222c5c475959d1732528c8128ab9022a2adaa86c8f5222e5434b855075971e2e4483a965aa37f22ac8df530b99fe23f447d8cf1207e4c2aaa9d5872ce63b02b57d4af23a9530e7bd94c29cdf23fc22f91d4a02b405490453a5a17a5ae480a4e99ad7251665b1940ca6f3414c9bc5525a71a103ca928fed8fa623ea8dec6d90d7e46f29bcc6e32be95b4647996d12cda23bab68c8f32da223bc23a95010c724de44a59114aebb5c64b825379ada211d447c88f326f25d747f688ef0c8254048ee905d25aa122ca438e210c7a18fcac3863911e223ac99f88ed0bb25c1442688fb271a3f7c8179459267e18f431f958711da1764b82884d0c82540447d8fdf223a477482e863911e259f434c8e8f2ae63a62a2cd45901520d5ca8f808b1f720ec412491e728563dbc7fe973720a24e929a2c7152689457e8af891d22c14a067a89610aa9b0d4c9aa56e9a9de5842b05cc672c293896a4e8ee9247a586e67a932d26dd5c6642f85e10bc6561cb8c4feda67e4acc1b988fb10be1be4b73575d91e623bcb3688ef2da223cc9bc975d11f63fb447487ad0d06149423a95010c8218f47ef91dd20ba412435a93d31fc6586abaec8e90f5a23bc3418525267e217c37c96e70fbe1f747f191af09ae4f4a9bcc8ef11f223cc9bc93b725aa23e44799379119e23fc9db88f52da20e041c196dca6f323cc477966d11ea23e447996d111de23ac99f847526f223ec7f6840f205e5d7419c80332e1645fca3b8e151c4a23ac47a937911f6103c47c975d067200cc8bf8e152df65c2ca3b96d111de23cc7f6902f299a11d499f85d92baa23b44a5960b2dd2373496993db01120724990907b2c3255347dc8e0b0c724a02b74c8f311de18e44784e25909218e44788e2511de18e447888f511d623ec207970b04f251dc19c803322fe5bec81794cd08ea4cfca80863d25aa0c6c18a96e91b9a4f6cac293211f725d4a712c08b01520d5ca8f8e6723ce0e9c71282051c1639baba9d07b2c315ba647695330a0259f48518e8f0e81582e475803311f6103c05483572c1606048b0813127b65ba40438249261d582e1ab80a911d623ec2078e672832021c9ed813124e2582a987cf6f29595d769bc88fb11de5b444798fed11f211d46198b17282248fc90d961316c62dc49118d19151a3d3ca77961116da43d491292272eba4c3cba98b7b1706540432092d523ba3f7c69c8e210916115c6408ba5197655cc5d88c471eba502462992292ada3fdcb0792d9174a2dec5468f4f29de58444748b1711da2ca490897551546022ca8f970307620eccace90ad1a022eb410296af21ee529475b530f91de23cc31c88f0aeab14ecb3c575d98662c5ca08923f2436584c5b18b7124462a347a794ef2c222db487a9225244e23bc47988e90d06149447588f526f223ec20796d11fda3f4467988f908ea4cfc68c85d90bc2178c476941b082e108c4a584212412311cbae8dcd2ea62decbad959d17663d74a048c5324525d5469c8ba52ada583c918930f1a0254ac1d9974722f2417422d84572a0218fc9e992d5283a414c80c86dd26da4204b0c9553062a560c9ed555391d214ec47a95fb0ae2554c101929729ba0b2cb50575d91e623bc31c88f0aeab190447757538c7223ba9bcc8f311de4cfc9bc97532eaa23bcb6888f311f25d7447a88eb006611d499f85d92baa178c476841712961084a01975f238e09e46d6834d062a4e0c77f90652922214c7dc938d250249fc96a4dad91ea09d413c85d911da178c47595d500660ce423a90d9091636b43ee94912c6a214c7dc938d05de5504ac294fb22fe37fc70d927b1c1642148b34dad8bc64f4a8e3c8eb2da223cc47c975d2eaa500cbaf88f506720d5c8d95379ae0a1c1438193d2a50323ac04481c905d23db48ae81811c3a459c0fd9296a10b07e4484575f8bb223b44a585e32baa23bc47a8033067222bc23a933f259202bc056975f04ea4f6c18d9085038e4a048cb928d26f250743ed8853271a45fc9c18ef31dfe1ae4a4891c71f723bf418b88ef115e0bbcaa08dad05ae511ca128e70aebf23bcb85938d2dce1f749e953838c7e23baa01c8f311de178c38193d2aea75d4c479575591de23c431c88f2aea718e4477575d91de23cc99f975d2da223cc47c88f511d25d4c23a975511d61764aea88ed1296022c1ab951f2b42093c0e381c9225e500c9ed9382aebb5d64b82575b88ea547c1278357011656840e381c9225e449ca0157598e0a1c0c9e957578f5244b2baac63911dd5d4e477863911e1536663294d927c2499499592629fdb0dccb364eab96c623bc933920b18b63174a98875728c54956082974f91f60dcc9178f989d6f30ecb8f56b1ada62e6292dc33905315b864768b2b26ba482a6d6cdad05dd5b5647c8e01866246ca981d4bf293a3cc4981560ba19e3b0a74cc8ed0a02586474c93a4a03f0ce401987230e4e462c8244e2f9c2a45fa737d22f2e8d56be80a8ed52b5e5052704cab902222adaae9ccb5297d5cd6906926715722adca4b8c5b18ba15f4a3256af91f6) (ReplayFast.packedGroup 6 0x23bc341852516c62a3447e86e3186623d46458c8d19025cd43b48aa31cf657f2abacca3270632cc24594bf28b6341492390b31f964d3c7f5911b1dda34446868d0f2142400c1f48da92aea55dc164856f252e0c4418980f4a5f72124a439592a9c311e4abf54b391e61c1438193d311dd58ce4779631188e30cc58b9411247e486cb0991bd1ea258445b99223151a3d3ca0d8b6f21ea489491388f32da223a465d88fd0dc62cac475974526ba43fc99f8d190c82149434188af0c7223c45bd959d17062ecc7ae940918a648a4b1994b316c639ec85e95010c7e18f49e994e12cd258b4a438ba515462eb4ab690f72c1e30ec9188c4f2e52585464892352706323490693f31dde5682906d0a928c648329c1cd39270558ce47987050e064f4a792c16102be3afab5bd40d24c9543e478847922b558c647996d111fa23ac47788f511d223e415682a32d420cc47918ee30a4a1a0c8968e5f1cb64e3420788fb115e58c4a8796b6ab8b09c4ae254e1909252cc77f4e7782c239dab06d60d11d15b7eb6f8d0cabff042caff51bd91d623f447a91bd006623cc2ec88f90672500ca4388f511f20ce4926506191ea00cc99f9561055a0a8c9c696a120c25b9a8dec8ef2da246f4479933f29c223a447986830a4a5b4447e91bd11d65d1447c933f0bb2213c42488cd290e3c943718189032623d48dc94b30c7a3f8cb1992fb1cda1ea4b0b933327a5538647d94e111e217644249487119e540497c5617915e4e34a13917f2102585c331866b27c93c969c688f504e2558415191ff2d423c8c4778ee304e23bdc92851bd8e061c1447993d311dd4d3e9a78d5f276e3d7aa86d0ad1b6e455aa92cf23064958ce79183312c655d1647988fd11d64cfc47685d92e8a549447f88cf0fc2543447c552591ea5d14a9288f90672521c9265617ac2e46f2926d58b11f15386a7088fcaa4b23d44759745006623cc47685d9165230cc67f88fd2da22c5ca08923f2c26486c99f8d192a4a493479292b30fa61f843f287e311f633cc69c8fe329fe23bc5b188f919762a3cacf8aa316e20ce4b3794ef2742488cb7d917f28ee58449828c47174a2dbc90486e31e2a43d4900922717623d74a048c53245255b4b0792310c7218fc9e9867316f65724753959d059e1d5c163859d175a4284a3196b9214643dc7ac81331876557c8659615190232449d84f2591d623f447685d911ea00cca01833911f1493647588fd11e623b42ec88f52a4a5d1401996d1267e493447588fd11e623b42ec88f52a4a5d1401996fb067223e2926c6e311f25bdcafa80a9067259bc9579705109a45fc13c92b30fc623ec70a88ef085610c4926863911e218fc9e989ab2b9213fc89a8ea9059e0b1c3ac873b1e4a3cf434d869106c23ff4a0f9451020e3dbca32808d02661e5429191df21964d9c8cf8eb912155d164799745162e504491f9613151a3d3ca77961116e623b461988f511e623f4b68933f2ebe2e946d687d30fc21f943f188fb19e634e44778b6316da580c87a8bb11eba50249bc88eb11ea23f46d688f311de23a43f287e31fc61f4c47c827111d21a0c29288f511f6103c72f5379988e4de447c8c532ada583c77a94871ee609e413a97509ee723b43f288e90fc63f8c47588f511de211ca4388cd119214943e988fb081e1f8495985d92a0218fc33a93d32b96572427f93332d023dcc73c918529da3ac481b4ef598662c5ca08923f2436584c5468f4f29de58445b99223174a3c549138b6d21ea2ec47ae9409188e314c914923111da2ca49088aa32e0623a465d88fd267e3f8c34188eb11ea103c2ec8cff21fe346489a93d3135a18fc3828b7b2b923bd4999959d217a2eb487b8c3b189e5ca4b0a8c91246a52ac79c896922fe0b3c3ab82c721425ae4a31924124c642cc9328fcb21723d34b9a946e9e7323d467f88fd1a3246148758331059e320485093b0ae8b23fc32088eeac1b5834875546f9ebe32347f58ca328dd397e47482a32c1a55826d6c8f31b5a19ec47688e911e636b429e85d921ae18f44774e019c0223e26d6d75f11da23cc99f8dad11de397ca4388ef0c825d1272fc5d92eb22122ba2c8fb2a02564ab58d6b12b39471eaba95771ff94be623c957e9b5b23e447a88e911da23cc47e96d111d64cfc6d686e325f22324466948711de1a0c73691c72dce4bec47e94b30f5223d479188ef115e149447691b91ef65d1297cc8f3267e23b42ec88490e061c149e988eea5f74bec97c8e5f23c55d1642b938d11de1a0c47e86e311da46e4ba286e311da176445a890b0d2218fc9e995c909fe4ccc39d8f391ee645fc3c4854f1d0e1d5cb245745ae8a470c7628fe90ff6198c8404e6d91de22bc47486830a4a46e4771912d2c66396c1988f7b2c021de4a3b86bf2dce3b144018e6d210153ee4028801220d4e0e6519382a38f1c0c38293d29b5b4cfcb6888f311f236b4a4388eb238e23ba9c1ccb3297e3cc4ac9930aa38f471c47a827111da58cc79196a1054246d2b19c8e91dc644b472d96329b5b23d447c827111fa23cc47685d92da223ac99f9525109242646d686df1d1623bc42b885d11d2176447e85250d0657ec45791350d361a4482190d323861de445a93829b5b4cfc4798dad11dd4e0e3d493e49b5b23b42ec88490e0a4f4a8decf7b253646f476253798c7e4de2b01ca8d1e9e)) (q (ReplayFast.packedGroup 6 0x59f4b428f3d13563f1ab94c0bd23d937d637c94852d1218fc9de565b91e618e44784e6f9dfe561c42655fb9e6a4fa28dececf2dbd51260809448a39f23b434891ceae634c648f69730ac671eb4b1991bcae430d6405481c9038e4cf475f91a1056208fcb908ffc9cbf163ca6c534791fe233c9a38e5ea37b135ca8c855d20a2041c7fe56338a4a23ba8bcc27d2ea13e5619a92fe9fd717842f19552adeb5d1447988fd2da24cfc47496f50a7a14fc80c95530bc219ec88e56f591e65d1447e96892cde23bab0ed61d1a1d59be47487ad1dc6135c9e94e5f8c9a3bfc88e4f51847e4682ba2d6d111e65d147a88e5f11f223d447588fd0fa623ec20780332cde09d419c95dd2dee5bd43f088ff11de1f94959933f1fd6373488d93db25a63b2480c9669041247b4042806b0c72500c83d81331f2a377c8bc4feb8c7223c2a01d33b260e41441b080f09cbf3d4447e87e111fe1f4c47d88f31cbe521ca0188f12a02564a72fc8eb11ea23f47a887d311f6103c3f088ff11de23cc47486830fc61f947f185251cbe4cfcb68974511f24acc7f588f11b9a540431f93d32cd258cc13a912f237958ce99f96d111fa3d443f288eb11ea1f4c47d840f0fc223fc47788f311d21a0c3f18fe30a4a397c31f93d32cd25d1495996331fd623c447c962d1dfe54043718b631a7233ccafd960d1c2a39bc47588e90a4a23d4207960d1c2a2a8c5468f4f29de58445b68b7b170623c472f8c4718662c5ca08923f2436584c5b8922321ea48949138cff267e38842458fc7174a596c5d88f5d2812314c9148df506c20c6439d860b283642f4b944df591e223ac6e688f5081e37d4189964a9beb23c410491851b5246cc7a0912f20a24684aff8df52d763b0a737ce6f2c025a04abf91d51e460cb4a76902b1c4648bc3ca8ed6a80718e44774e5f855a397a7f5c63911dd58ce47e87e311de1c149e94f519ea223ccb3688ee9ea323d47a89633290e3fac47c563391d623cc7a888f5006658cc47e88f9067219e4a014f5191e658cc33d88f311d258cc29d853d11f23bdcba2933f1ea24184479963311d223bc29f870327a541864248eff1d9a418273bc2791ced41864788357011646f4893928aae53314c478820916f62a8c65d8c3311ea3464710848b174a2eb4ab690f72c1e30ec9188c4f2e52585464884792e120d5c04594f72daa0cb40788c81032a4ec48ac96df03ce40327a8c63911dd46f61ab964aac6723d4b1988f9067246f4a43924ca37b30cc58b9411247e486cb0991bd1ea258445b9922316c62db487a9225244e5d1447596332da223cc47c88ef0c7223c45d28bb11eba50248308c4718a648a45bd8b832ada583c91888f500660ce499f863f0c7a414cb73938d22fe59bca8088fd0c8234e4595935d19fe43fc68c88491de63bfc47d8cf326da459c475933f109257546198b17282248fc90d96131ea258445b9922316c62db487a9225244e23e45d28bb11eba50246238c53245223bc5c1956d2c1e48c4b73938d11fa1b8cb0c875b28c62e645d690f718765d2c47a82cb11d609e470a827511de190401997511c42122c18d969111d600cc23c91dd295e4c84820907b01a2375aba5d59f2e9659c28b3caa327423d14a0d959d175a43dc61d9167151e5034932955f217258547558c91191a48d46518cb3247a4d3c65d9382a2cf0824475933f10925754b73938d11de19048b392f8a237071c0e493da9fd70ce4926534f841202a468c8315197652fca2d8d05248e42cc7e5934f1fd6446ca0c96851dda00ecb6f8d10ace323ac42495d511f223d413a82792dce4e3447e88ef0c8234e462386e3186643fcb0c863f2ce21d6c1678eff28c64284a1b926324ca557c85c9615192248d4ba888fd0dc623d467f90ff1a320c6c65d94ab248242cc7e5934f1fd6446c7768d111a0a516ca5f8cb31946322c6468c8124ce1dac3b491fb2ace534c73d516791d623d4019831501165a149f48185018e459aab3c8eb27c204ccab3563391e658cc47d950111de190431c88f11cc2521ca704e619cc230cc58b9411247e486cb0991bd1ea258445b99223151a3d3ca0d8b6f21ea489491388f311de18e44788b7b2b3a2ecc7ae94092c62311c629922916c642f4b6888fd0c8234e4904863f2a0252ccb198cf311f632ec47c86e3165623acba2935d19fe43fc99f8d1910923bfc5d2936d286e2eb4ab690f72c1e30ec9188c4f25f623d44b4840f19761b8c87f8d190f865864a4084f728c6498c932955f2c2a324491a94ab26d6322c64087670ac244b29b5cca3196652fca2d8d05248e42cc7e5934f1fd6446c7768d1126d6428297dcaa32e525854648923525f623a447786830a4a2d8c5468c8b191a32043b387691dc644b473d8e5b24194bee9c1831b062a592e47882090116592cad0536b80624daa730cc33162e504491f921b2c2646f47a8961116e6488c5468f4f28362dbc87a9225244e23cc477863911e22decace8bb31eba5024b188c4718a648a45b190bd241218f431f88e90d061494b6888fd0c82540499f94b311d623d4b1988fb081e33cc595974526ba57ecb068e611c2a4bec62988ef0c722dec47888fd0c8234e431f950111d232ec47c8c3311ea33fc87f8d191dfe2e949b69437175a55b4a3190f72c1e498c61d923124ca557c85c9615192248d4a55957511d2) (q (ReplayFast.packedGroup 6 0x311c62783572a4a412474696651e1f3854b06863d1fc5599682e88fb06e623c423b8e21290e409491795b92172582cb548d012a560ed48bd9433283a55860f49080a68b5c2c24588f5268a0ae4ab0910b2a4a3ff48ff9664a787521cb8287050e064f4a702c8f5065a46cc70296a09beb390c71e9456aa9723cc31c88eea68b23d413882a106225a82a77c8f511f6103caee8e152e9d5bfeb7f8b3cac872ae455b9497022a044cba756a991f63f44679959f2d5248d4b2154479a1a511c6874e73967a39cc59f56a99fa234e48598fcb1ebe531c7768d111a0a516ca5f8cb31946322c23a8fdf1901491e99693cf1a0a3f4468892472d5148c647c83531fe53d261ac90d8a3533b147bd91a8ac5b14fc718962caa4b549447c543d9b0e360ca1e53eb9c6a38ec9f552bd8df614e495e5225a44a3d2278acf151e91489e91292269e9b3c549134fcb9f963d327aacfcb1ea9583eb079230ab3f583c6485613ac1e323a77ccef92c2548fe91f96129ebb2ecc7ae561196925842932c47d11fa22f423f88f09b33366447a5623ac4623a290dd6dd11f15d6ebad88f09c9f18e4479567dacfa23ca708ce1111f1494677b92509f2b3e5447c5709ae1223e2732c63911e55d56baa88f2ae6f5cdc47b558bab1623e2b1bd63711ed5bde37c96f6ae4318e44795663acc623a2b3cd67911e550b643d942cac6b1f5cb1a51838eba460aa34ce3328d15686ad088f0a5574aac47855c99c625722accd59911fd5456a8a88f8a0e341c447650939c62424aa5bce43296d4d1e17c847b06a6020c12882f0a92338d4a4853879b0a4e1a8edcd9323b5596e95987eeae8b534c0ff55c5ab8a23e2781c63911e537361be8dcc9dbf122c76f52e3a5c623dab00d60111f15766aec88e89cb7396c78152b58df64ad2a4cd4991e09579e6e295e6adeb23bcb7a933f2da223f447997452cb64d1cb908e651c9e1b8c7d783610a8a486c380933b21e6311c9328b170a7e567ca77961111d62a3cb728cf311f6178c71a8e311c663bdc87f8641268a19dc5d2954aa68b19041b0958d1cde447438a871125664d143be90f6ac2b00b408081af0076459287bc9932025486eb689721267e596c7328e4f2e8a23f43718faf0f820d84380933b0e921d3c8798c4724ca2c5ca08923f2436584c479853f2b3e53bcb088b732446151455188eb151e5bd49d094a316de43d491296e519e623ec2f18e351c6238cc65d88f91dee4d1c67f8d191c424edc2458ba51cde44745d8871d25661f847ae8c311a723d24a0488ef16c648b46299463241231a45cc960f175a48c487b8c3b189e3194b0a8c911bea08246e696850076066c8508b2b01164f0c9d881c91e1e32026fac7490e9e38d47188e33276e39bc38096e50bc6447447794630fc234e4388871510c61d3487990ff11da2ca46fa8b7b24c62cf459f93371ce618ac81b85232ddd5c86477965b11e639942a288eb2dea4cfcb6888fd2e8a4d1c93287012dca23ec2f18ec71c6a38c4719864122f223e41ac933f2dca23ec77b8e21276e122c737911d271a4accb9082ad05660ae48d091b31ffa0cbc08180bd2e61499647988ef0c7223c2931d25f19e623ec68c93b7174a39bc931871d24ca30c461e8f4b21723ad45b192672c2a32346488ca3241e48d46598caf1c493996479965b0cf63992b41d69d22f55166a2c9264aa97504491f921b2c262dcc9118f1515464e84a518b6f21ea2ec47ae8f49245a23e4ac68c811fee3b7c69c8cbb19fe23f468c808b21b230c45b194092412314cb588c69175a583c87b8c8f187648d462794ab18ca5854aa58c8b24ce328c85c8cb324ca52fca2d8d05248e48146888d0d1a1e425c1f583e907da20d4b418f6f20a252b498888ed16522dec74c4e65ae8a23ccb2d933f2da223f47328feaa68b23e4ac591d520ba4d14a76877d260d4f0e959820926ba311c9d08aa319e623ec37c90f3197623e499f8d1908f2022ca0c94f7224e52b4a018b632dbe3afc081874f0e92480ca31926324ca30f46278c652c2a32449d88c8108be4f0cba38ded1c263bac178517991f24dfc1409178a63323ec1ac933f28ee0aac99e884d1ffa04c49c68103020a4c62889c33522253fae80c8feb2239554e80c9552acb7596c4774df591da13fc34a9310aa97322c6518cb324d6552a9a3c8ff0fc24d1ab2dc8f906ae5b4447e88f32e8a5bd4b2d8df52d12443c47c93b7267e23244669607134e448c054969b11f608248d8808b2d0a52b40c2818f25b9443e31c88f0a5bb03040629168a24738c437186f911da4d5cae484ff22461d243a68faf0e2e1c4c1b0958d25ba473c8878fbb21a63a0474188b5237d5a2647e88f32e8a5a249e9517ba2f623eab03d6890dc61be4b0393d29beb596cb6888f311fa5d14b4486e30df223e4b7a933f290a37d4b2596bb04125a047188ec70bc65ca482883572d095a0647e968927a55aee37c88ed0bb25aec7188ec709fe5ca2b5dd68927a55bbeb778fbaae53444499d56ef91561de2b25d6072cf537d6479863911e1596e47c96f5055a596c9db937eacb7596c15c82b705660ab4b6888f311fa5d14b7a933f26fe1be46fa92b3290a190447f969b11f65a2437188f911d64684b2596ef0c7e373475f8eff203239bc96981c923665ca43e1968b09fa1c6c3a35729ae523ff2b25c8ed0bb2) (ReplayFast.packedGroup 6 0x23cc31c88ee9c1f2cf40df8b3eac673d2c87996fcaa2f521c21188ed0bb223ec1b987ad0d061494baa863911e20d6423b86410df24624a8b853f015258caa8bc5250f5a462471a853f2cdd3a56aa588f3267e3a542f197191c724f4c4774e95a90e4cfc37c9704a03f552c47996f511d623e480f96d111e6552c99f948711de3a5442f86f91099407e80f85e30bb223b4a8b863911dd545e47d88f11b9a252c47790791d9a4f4a80fc8f9267e521c80f88fb06e623bc99f94870f5a545c29286f9109a1c8c70788f108ee4884a8091dca03f1be4426901f0c7223ba80fc8f10916388447480a908ee1c8c393833911de23ec20783732a0219047d1905d08be488480f8f9b03f24fc48f6947524aa45ec70a81312a8541e64788e771d7e461e0e4952ea31354049e98fa30d6a4882707c63911dd4c06afb9300a4ab03fc081810124a95d3e4c991a6aa97552c47488f51c425b44b7a933f11e65d3c2f085d911da108c20b88f90672122c4a588ef11d600cc0548e0f2da223ccba78e9511dd383e47d8373081e5774b8596f71c1e0c548c4918703f241e498082cb05924cec8278db3295a18fca859618a0f35d1c8bd843f0c7204c4a9793da9d2b18fc85d574f91d65bd4479954b11d223bc47c974f11ea0ce4019933f2da238840548e952a9623a447c80a911ea0ce499f94872e0a51dcb844e9591f60dcc20795dd205e5c2cb7b8e15062a383c8c4918703f25404320863f0c7223c423b8fa3245e0b2c16282c926763b0c8288ed11b7a36cc7fe92cb1d295d3eae288f49c1f03fc6d58e0f02065d3aaa5d5012a9623ccb6896f511de23e483c88eb11ea23e42ec88ed129647bc47884772baa0c6c18996a11c2a388410490ad01ca01fc805927b035e06b4162939329de05c4ba751efabaa192477f90bb1d9a23ec05980b51d7e0dcc20791ef026210fc8cc507991d60c6c18996a119760c6424585250d062e9477b88f521fe4cfc68c94871f8e5404320863d0c7e18e447884770546414cb82884d1092104c83c92b3205e5c2cb1191dd151a2c5c7a78f571866504491f921916c62dc49118f4d188e2dec4788f3d1c2a23d499f8e2111d6590c2b18aa31e8e528cb08959d217a4fec7ae96b5281230ec62990a7189e48a4b07966505960b14ad18ec320a257faaa5c8f511e65b44b7a88eb11f2552c47888ef27861764476894b2ada446c81b88fb1b9a54bc9ed556d986623e45d28b17282248fc47596d12dea23ccaa588ef16c62dc49e185d916562ccc476935d2e0e4fecb8794092432488c7a68423188e314c9148b7b16da2e0cab6960f082e32ec292868311e2122c47a90ff1a323884702902517325ad461d8c4f272623ec20795172e162a347a7941b217a56e485c960b2a02558281bc63f21754e4e31f90bb8bc242ec77f53c391e65b4461988f9174a2c5ca08923f11d65bd4aa588ef16c62dc4292868311e22dec47a90ff267e34649e188fb27264cfc47988f911de23acb6896f52a964f0c47d8cbb18662e9458b9411247e48645b18b7124463d3429288f111ea43fc68c94872eaa2a8c7a28f57206e51dc1388315222e446c6238f2311e2446c5949717129637347bb93da9e474844b0893fb2e1e502462992292ae223ec1b988f5081e40bc4788477174a122c6198e21290e477422b845f19023fdcad78c5b18ba5294afb907aa06f23bca439755267e23cc9e190370e0a1c0c9e95037a55e5404ab888eb11f223d447d840f2e165bd41b988ef0a4a23cc341954b11e211dc8ee905d08be40dc79190491d1a3c3c47588f911ea23ec207970b151a3814551954b16f62c5ca08923f2dea2d8c5b88b8711e22e942458c331c4240945ce970f28124d147a38ab9156e0444b21534591f623e4b7a83732a9623c423b91dd08be32046198ba5162e504491f921911d65b4447988ef16c62dc49118f4d0d06149447a840f1c0a115c9a28c4718a648a47fb970b15463d147ab8cbb16f643fc68c96112e062db4ace90bd17065ad4ab68c3b24c540de47596f511f2552c47888f311de1a0c29288f511f6103cb688e0506e611dc8ee8457268a311c22f8c812e162a3458b8aa31e8a3d5c65d8c33174a504491f921916c62dc49118f4d16f62e1c24590ff1a323884b508da91c2a590c81294a31e8e2e7485e96112e1e2db4ace940917065ad46298c3b245255b47fb9262a72723b4595894b08464d746e68b33188e5c1c9fd8b6d2e1e2e0ca048c532ada4e4c88d952f27b54e4e47588fb11ea103ca8b8c33174a2c5ca08923f16c62dc45958b3311da4d74b8393fb2e1e502490c92231e9a108c6238c532452583c5bd8b6d1706105c65d88f109163884702970b204a54045468b992ac23d3cb5a941b187642f462795b9272554be47882091eed4e4e85c960aaac3105c4a588fb06e623c423b848b1c42521cb5491dd2a56417422b922f22f64a5ca0e956122ad56be62388fb06e62d8c478847716f658449fd8b6d2e1e2e0ca048c5318d256bc5bd8b6316da2e0c62388fb06e65c94b5a8c3b189e5bf4b54863f0c7a23ec22f905d0d064cfc680952b0fc640648bd95c92c5a50749c955af971e50cc5cc83b52d6a340461d971f2d515c965bd88f12e4a56bca975393a7264fe4840526391ea23ec207970b06e6149434188f108ee2e942458c3323ba417422b845f268a)))) (q (q (ReplayFast.packedGroup 6 0x5d2e9698fdaa2cf1a042cb9146a6db23ec2c9882d210d578610595e0a25708248954f438fae3d0ab28c8fb11de59442cb88af0a46421c74d8e5ca5d34ba447a50218f264082970c8f50f5a4b8447a4ef3915e544a830c6b928f53f7647d929b229a56f47ee4ed7a79a3b02b2bc8e90d12595aa89c8fb10d6544a711c353008e022c104912f01f94a668299298a057190447f5345abfe4d12aa2c47b04a25512a2ac8fd028e5152b94c1b71d853dd61048f74a0431e3c7bd84df20415a0689791b2ad774b4c8d9564b9d863d8401f82ba9edb23c40e4818b031a3db2ba7d2d306720ca27ffcfff1ef65d3ab44c16b2d1146fe47882091f753a0e8558e819e265c1a7bfc0470412581aaf8d5f111f140868109062a61323e413f93089bd723e42478deb07123dfaaf0c4712bc154ae457952a9f7723c423b814721594ffe478847727fd51c6a3896b4a18b101c86250ab9eae5c1c8559610a5bb11e47d1543d91fa11d4a1e54a181fe5282891c8fd027a0f349a9560786be5a12887c04708f23c7c0459407225d57c61ac95f0ad1305a475f4f7fa5a63dfa784cb6316da3c244774e13a90e233c47f54c981fe532274cc0a90412022c1ab8e66a6230ce49ed91e89c4b2e647ae4eb59dfe3a22b98d38d081e3fb4b73528fa51e3afab77d2b31091498e8e1899f1fc9506ea04941aae07217c37c96e6a4cf23a429f9266a68b044476155a591d22a3cad253599b1e4d62acac9c32b294d666c68d9126b13c3e634960eae2f56e488088ee9e4723fc1b984751f45445e8798c32a2831ca442954c1a9824502ab0c27d2d49381662390f32ce9422613b9088ad2f4accb4b50378a46420aab6ce3d20795a66abf969923ad5a5e1b99696a9a30ce4a6854578fe6200c4275665acca515a847d587211d4f0e3fa8cf0accb1aec8834f5f86ae02a4ad64fcb9f963d7a853c08101f1590e9208c8b240a328ca2e56238a4a23a2a77d5010c82475aa62cf8929894e4e31c88f0a69f4d3c94d550ba4da4b4c82052f78f864bda9efc6e30f864f7ab69d2612da64c7a92dc03324b55cde27f95189db33ee4371951eac133e24b0452e786ae512a884c781221139ae73592e72025485e141945f24d9483e7c492a509ee3e2a995c67f1f09487e45a921eab5f535c629561b839247b2a62c4f90e814aee95d88eca69f14843ca8778a89711e4a25552b9d824a7c2c79044adc723c423c81c72dc53c2690496b0a5774aec76084ff0d2a3c227a1c6b9286d4b3647a827725993e3647e88b71f193d567aa8f429e9323e48978f48ac5718e4479558388f2560ab92d7252c55462631186251215499e47487ad09ae3b8aacec97922714a7631e88eead531f748c14e2f91ea102c7174feb9e8a4842a0dcc531bc331a4b094e2186625802b68c085231d407e0548fda9d2b18f4477551788ea475aaa5d6fd2c1654c485c94632b715bd61fb96f4a3df30c4b1954e7a4d6539ab7ac8f311de1904b7a91ef11e211dc5bd954b2a2e43cc37c8c4711de23e45d2848b1d2a23ec1b98cf3203e30c447996d121fe4cfc68c8e21290e2c5ca08923f243223ac69c8b6316e2488c7a6922d1bc2178caea85d911da2cac9ae8b332e0e4fec5b6970f170650246298c692c1e506c31f8eff1fd632ec36d8d012c321d3c3a4946317325ad461d8c4f2dfa567cb549235087e52ac94e9746a837552ca8b90f3188e407c61888f9174a2c5ca08923f24325bd474a91ef11e22d8c5b892231e9a48b447588f31bc21764476935d16562cccb8393fb2e1e50246298c692c1e178c5bd88ef19e65b4487f8aa31e8a506cace96b51876313cb7e959f246a499c47d847706e61eb42929188a4cf23a454793a12d6e42e49338c8d194632cc91e952b087e4b62a95c8fb1b9a34e423b837319e65d1c7d183a72a5607249a794c4a86b328c659529d91da105c4a58fd1074e54ac1e6924121663f2c7af94c71dda3444682945b297e32cc6518c8b06ae022c64082f11f223bac94e94349bc347bc74a948711e6552c80f8c3111de545cb7a8de1087e4b648798c47174a2c5ca08923f24322d8c5b892231e9a48b447d845f19023fdc82e86f9267e2134819911d1a722decb7a837319e65b4487f8d1911d623b459490c926ae2ccc5518f45242258449fd970f2812314c6349613246a586c87f8525197656bab0dc8e9151e4e84b1d959d2d6a30ec62796fd1916328c659923d2c364cdc995920f242e3b62b0dcfff1ef61c549f68cbb2b921474b548feb1a013b666578ed91dd2586a6f0d6f51d2a23ec1b991ef11e211dca808fa2a19323b434c95f50a021b6c8188e752cf941c601d904ea98b3a7ca6251ef91de18e44795319811652b270ad12f224d545e47788f30c8223e4b7a842311d623ccaa58e9511de545c70a88f108ee23a4a43933f11da176488e848b11f60dcc71093190c7e59e42a2901923de417421f845708be108c476869911e2176420a8965267e0d642b38f3520e240c477793532866432404580ed1bc20bc4885973727ba382caf390fb2a1547be47d847706e654047d153199c2a5bd421188eb11e6552c74a88f911de545c47d88f111d223b42ec8415091638841ac80a92632115c79a82b91ff94c66054835908ee259424588fb06e63884a4397471f460f3486081c703923ff498c80432989542e01691649c2b) (ReplayFast.packedGroup 6 0x1464aec513d91ea44f48ce57bb9dee0d5cad657b99ef25764bdbd1ff11e95ed61ab9774a94723ac09981ab22bd58ee7a7963aa78f4f1ca5188eaaf6753b49689184af631384344855ca55323ec47788af0b2a420474292a89df33be459e923f28222c5c58a8953167d5ebe47488f511f20ce43db4f0191ee53ac1a4503391f640cc4384f2f9dee151a794c8f523fe3ca2864d0c911e54be619c92f8a0434084475501fa03e23e2b69d6d311dd4d162bb9344accb23dc3d69664aca359444754fff9ffe23da98fd40b263d57e6afc88e89cf73bfc73d540ba8163cba900d40b24014db671f936ca98b38fca6252dda5ba23fab6ed6dd11f158b671a962ca6574cac4744e3b9c763c02b34ce312cd154667189518aee75dcc47c53cda79a23b2b9ad73511d955162119544af5b1904479569786fe5a5ab9bc5d72e6d5cc62039730aa2f545c47f57ab9c4223e2bd4c64111e55e9e31c88f2af4b18e44794df59c8a37d2b39c75d2ce550161c181c728095de6bbc88f2a6370a0498d4ef19de232a29bcd3791d0542ae85596e8af4723d41989288af4323e424782771c415e7e6c88d8d28295e766cb8d9328295e6e47e936921cd5e66619871d18615e5e2e29094a3a73cf434b90aca65715cc99552c190ea4b026f8cded1be2474aa7bc20929ed58f643d963caf2b23f423d90289deb1f6c77a5565ab7e23f2a7bc08b29ed5bce47a80312de549f693e88eaa3df47bc47a4dd19ba25592bc9d50124ca225c8eb5791a7a623cabc7d3d311e55e36a728ee8ade70b04956563bac765bca6edd0dd1b42376abc5c64111e55e2647e9171129a45b2a8ad26d2a294f2e475886709c23f82780c8eb1e02219c9e5578786660caca7e57859b7a36cc8ac4db99b8a36e48ac578391f20d8405495acae8f08d4ba34e698e363e2438a8e689de332ac9ad8ef0af031b547d7873d0eae4552b8ac22b239551d6a3a9715022e413a9e5c58d27955dfe47b833500de472aa84c2272a1144f64c3913c9e173b0c93d81bb1e1554663808eff2a3159a643d9668a2ef08bc8bb5761aec223f2b40c8f906b25a02bbecfb922e5368686e8da11e215dee7b781eb1e695de64d59134a6d74dac42653b5929e45aaa8dd2b306f20dcca8d93b4aeef1a0c8d58f8509ba147c94d57759dee46cabb9c3352b515dc6430885f11d600cc47a4e839d065ba284fc8eb0d12170484f54e391d61704a71576f8c8223babb6c06f2c355dae71088f8aed321ec7e0576786be03cabb2ce1311e55d8e47e927f2ec3091ca915085994648e4a55924121663f2ca638eed2c933444682945b297e51be8028cb29e7311e4173538b90de4e2a758d05d114647527b9d1e31ef246ac7cd93b323953bd642f906ea6f35c1c89296e8ac07176c47956f3965223b44758b15224a5bca6d6cfb90dc60ba2bafc10506a203da9b3c48f11f1451e47e91471d85477e47d8ec304663e627acc64111e53a9e09f8e66a4033cbcb5a530599625272b7dcf9b2395585e75f822f23315836872960c9cdb414439d4eb38b2e3acaabbc8e9035649ec7b795fd80e24fc2b9ac1ab02764372aadd55b11f5429e07f90a6a0b3556482c50d38d221a6c869557591e2022c10496891ccd59c6b3888fea25723b420e80472255483623c9412a6d7272442552fb84563e74b5254b39b8636d41754e83a42a23b45958b331d054d2e5b693fb17124d2ab18ceef0b4642b2a70cd931b1a02047c882ea9cc318840db88eca9d71ebca754e7ba0a65a2ab58c3532a830944aa056bfad7e23ea797cf4f242a2cccb838b6f1e5e5ac4477568fad1e23aa9bec24f26f9559e68893c19dda4f029bbc8eb0b824dda8fdc8ed21ba51ac93d52f98f5e0cd473553298b1e4ca29b6ce4109ba5812b69d2032da55a3607f968cad6f2decb5b561dac3a3432ba4c0852e91457e8af88eaae532a8c9d0940e9c0b30c470253c1a00e4f04a638e131ea94da6959837329b14ece19f93b2a82b2cf459f941511d6449447693692e515d3e0e881cf01e13dc66ef8dd522b15a26478813b22293f6e47c92d3066a3f6aa97c6f910f654baba5d74b11f1479616991e52c0f0bac1b0873aa79b06bc01f901aaa5f1b8c3e1873aaa9f103c47a86f920661014aa752479a02491c47e50c5a18a09fc47c4ef39de623eab38c4771f45431686288ff0c8223ba8a3d04f048e45c2b2bc8e90f5a13848d6506389c2418a862c8f911de18e447886412a02431424795929e934e14b0055539eca554aa89c3e107ca3cd26eccdd92331431647790c50c8223fa862c5cd218a23ec47788af06fe23f4a8988f507120e1c4bd8f48a18b23ec43090c52cae011c47d88ef0b2e1a04a8086390c7e23c4104914711e210743e988fd1f2e4ffc0a38fbb048e59c28a3d1472a5e4a7c9e6960711d154be4788209008e107447e90e71f2e4ffc0a38fbb049a091c6db8ddf2a5e5a22b38cdb72ce15a26b448ec3037606a2862c8fb10c223e447d88ef115e165c82286c111ea1ae424790c527a64f34ae288e8acaf23bc32088f911fe23ec47788af0b2e123cb2b92b306fe0e1c1c48f7111fa544c47a974f11d221849b65657a5aa23ba9b6c53b11f622bc2cb904526da1ae4b2b84d527a54ade35c92b6a7073fdc919574f86a65d3a755c20f226d557e12382bd0575503609d8ec2ace3058cb48d27b0351)) (q (ReplayFast.packedGroup 6 0x23d4203965f21715446360885f2a2142e682a88f89cb723d426e8e5b2359514e6868d0f1072514c59e8b3f2f3e58949d488eb0c5e411e9ae88eca917522cb7e5367a6ce411a735d2f11cd536ae46688c920f9368e6d18dab1ff9360e6c58d831b0e23fc82691c4ac175bf4b0595db2171614e4768047084650a2a06d1652819614647e824d2a45613e3e99094b09b4f4c479584b91465672952cf891f16220c27c92a4a0ab09dc2478400a8bf36246c3945e9fab011c7ea539ba7364152be1c8eb1c6a38c443584d92f85612693288b723ad611e55c8ab7292e51fcab4584586ae03dac21ce472a6d6106654879f195560fe99f841b2e0960f647d840f11ee08dc1989058b07321ecc1c88fcb07751dcbd5583991e24cfc44088ed041246fc0a380eb1e234ed4788583791e61a0c477583591f223fc2478f69070e0e241fe9710b0673bbcb6757cb838a4f72ab3d45b2acd5c36b8697caa0e300ec07e55ab86ae3ef2a20c8ed16524494c0f5133a6965c3a6ebc8fb1bae44cca2095aaad9f5b3c4764e6d91f24ecc97f4fa3a0d625ec7d15823b04639b4a284ee787960f347b783571dce50648385831a5163e02b1dd63b217960be932906cb05b23c4041981522b56036c0688eca3ef23fc1c091f69bf323b447e90e71f2e37e46d0522b881e1734475578991fa091c1e59788a45348a491595db18a560ae5b1934a9e730d7c045824b1e7148467a79210b053032477355cf8f3a573ac13ce8f27116096245848d1211443688688f4b047011c1ac9450a6f7366c945519191ee01c41858341232144367c4910d26f550a647681472851608647d86bd1056450ab92d7252d695dde8219776a64f23b402097d30412022c9934fb183063ec2b89d4971c125c4c854581f96665c1abe3c85f11025b9a8a1d14311f53da62478f68aee74cf4bb952b190964dac9584d919b2a365c6c888fb08be5f1ac0ec0e72c61578624695e0b037233c3f095beaa23544447d53af91f61f5c9d74f5f9ebe23e2c0cc8ff091e55fac0bc2052bf5471647f848f25163da28e0c8fd238227248e2543d91fa108ca1e539591f6165474286670cc24f948a6506390ce418ab8fcc4721e65c7a924d249272960566db8dc505d5604e71893d311dd52f644094bcafeb09fcbfa57ff919e5ffab12d5352c495ffe77f97feb02314942ae580fa0b65feaa0bc27f282d54869f295209f8721847e14ff19fe223fa949c24b2525603609d81ab21b9483e37c920eb01708ac9474ddb9ed223fa6d0c8f1028e36849ff8fbb1b6e376abfdc6832ff545168a288eab013233c47f580791d613848a45805aa6e4202c01c8ff08ee475a7a8c2271ea146e68dc88fcb00306cc31888eaafeb51dc13897f49b6311cc89bc427226d453e9c697712309450e8a1899b229d3dce2cb85feada72d8cb6951ffa3fe3dca843c2312d4158e645c869f10f258e2a90c8fb115e56f4a9090869b3323dc47a823712ee36646d891caa37321f48dc57ffa0a65f3ab65c3532d95371e475840f1b8d5ff6ad890f928c5371e6e388eaa50b176443e88489b8f371c9428f91006245a27d0c7ad1f4152f6a5e88ecaff7147caec531f8a3e3b12ae3c03b2b8d498628c91aea57b178c95e4f0991ea0d0c0199276abf35ee4afc50df846e437aab0c22f2ac1505e1a99416a28b13848a250aba78e2d8c85e8f4f21563c244779261263e466ca318ed528295fe631e88eeafef0d4c8da555184525542871c8f1028e438abfad6e511e9491ea5f949d1e62491a860d0c107a60f6479a4fb59d824ee4b9b50fb967e2cf45c78b91233619b487d574391f6117cb4e97431f6a04cc761574391f608d4ba157f391ee117c9af5343a68623f2bf8c5972f855fbe47881412b4145be09f916eafdb4dccadc57eb989e552eb7e954b18b95fa64778b831e062dea9b9d19b26e5560613b88f8aacf34149219566aa73413ca9c9580ac4752bc75f96a5845a5a92872d0e52c465832bf3d3d311e53fc623a8ff0afcb33fc1db8d009f7f499445b957eacaf23a496f868b0a4a2654b2b5373a202518c4788ecf2b623b0aa3dc8fb0fa651eaaefc8eb2bbe4dcab39c7e32ce5437647690dd12523efa8acc63911e53fe6201887d1ff137066da8dc122b158969b1962528295f8e1ad8f34a4c7498c47e4ef190f6414c4274ff9881e4e347fc88eaa62754043208f80a6e723ac2e293732625407680e8ecf1de15f8647c83572da9376e6ed813d1d85530e7b294c2afbf0cd4afe518f80da01e48c74e9f850a3a7a759c86b1d655f7677b88f906ae3feabedc1ab026605fabecd1eb1d7d5f5e55c9345156d4ce63a79338afab575499f89a527995f4e4768161041201048945515aa2a23e274dc8fb0b2e218474d57d191fe117c1b99670a8fb23f423b837328f93fb69c6936b10aa100c7f64f8d91fa21ec7c65205af3a4f82b24cc8b194648e4a5592412c924812be7c7e110f62122be6c27129014eee3f0887b27753ace75988faaa975bf4aa5875718b55f2e6459084af935274a36d005195d54c691c94ab2482320447b93b121665bf47e59531298e40f4a3656a98e065aa2acec8ff2b3a41aabe3c8fb06e65d1abe2c25106be0bc2ba3c8fb1d86413cba357c391d64ae48a257c188f656127c9c8ed0a02220c7c957bf8412011c0d455fd91d23dbcafe8ec2af7b) (q (ReplayFast.packedGroup 6 0x8dc64082330066103c43d9375192e560c23c808920824b744778b63072a0e446869575174a5ff49168ff71d9259f427f97db15462ca495d8ef925c62dec9a58b6d17065c3cacb8de1194248e4a5597e524824ec485996fd1f96313ca638c3b1dda53ccab5557591da49ecaba968b1c9e53fc2f8977924fa45848e980bb1eda50329dcd3751d9251dc9e791c8aaeb23bc31c9574afcb33fcbf2881727715f6e0428033295a5d2405d8f6f03225f6a938c78325ba1df482e91a4a8f34174a3c51c9a5a221ec42494f9255e3bfcaea88ed0dba49ec8e4915f113e0e541c692dcb10300cc20793db2efe09c413b887b223609d496993751d9251dc19c87d32dce218440287fd279e21249578eff2baa23b436e94a32392470cc4083152d523a64044961920d241ec761917f072e49c2c40c89f2afd5dfe47b823708be5dfa8e1d26508ee470a9e7d3b7119e564a7e1ce13091e3f0a80ed49d203a32bab55d7071e263d12996d32d2d564f3ab6ac35304e25b52c3fd6cd1e2642f2c3ec209011602a407e54238412508ab5dd6bb11f15b2e0d781ab2d9561ee93d82fd060653f2c3cc8f7115e4692c3bc8f1251646fabd8c04720614fde23a93f6afe323ac43597f0a14b3f8c34490a4a2cf459c4754fb3ada64feaac0c4ff11d93f8690896ccafe31364bf853b9a85640c279fd5b71bb23cfa783cf0711f961d61ab937ca8e330cc47a8de12c264f84627979d2b6230ecb6d94709e8b3d14b8396112a3a3faa971d86716665844a208b171fd55656aca88f6a08f3d5cb6d8b17224a411c58a55958d8222bcaca92e2a26748748995869a4125b4c91193fb30d1438e87188fca15f619c857561398d6584aacfcc6b2b3d583e635960ea45331a4acf54d7a9ae48a2c35d4d718a95026a0492289e2b502462a4f5d97363d72b5acb9b2d693be677c8b70a6633be45b952199df2486291fd23f16e15b4e91f8b72a41348fc90c53c7a78e482285ed3c721793d5e9e38b6e9e9f3d3c7ab52159e9e48527a2cf451ead61be435986e9bf337e44785327814e4c9ac05cd89301536866d088eca817502cb694e5b9cb623a2c1ed83d11e960c6c1888fea5f7362497d56e988f23b627d8c1871f615dcebb988f8a2df23c447e8f7122dd3a0e31c88f2ac473e74b114e3ba7a623ca890c7e322415956b2a88f6a0cf419c47e55abab5623e27eacfd511d9604e71c98129ed33da447f55e1884e57828a7c85f229d3e867d088f4aff75fec47456a584de5a92759ceb311f558f63e9963ca98b38f4a62562d9c6658b29cdd39b11d13e8e7d188feac732334b1c56738dfe59cab34ce332cd1546671a95189c6f38dc71d4f438eba3d0ab9bc6fb2e6d610e71f9842b0e323e4c388e1306724932c30c3392b1561b67649018b0e361c4547937930e22a3c7a7986d11fe5ff461998611d065ba434c86810b8244d477b8fab11f2123c9985861b0e22a3c7a79215247e2dcc5d298611e2a5c3c5b1934aa6f32e947a79215247e617c9bc863930d560ae31f863d2b0d61be2cb929b0d8222bc40a50898b9a219c9b55871b0e261b447f853b15463d1447c97fd1866422490a923f174a61bc7d58e8330c22dcc78a982b2e1d61be90a923f174a5ba4bd2986ab0e32e94c3688ff2ffa30ccc38986f15463d1490a923f0c7261aac37cba51e0661ac91f8ef928222cacc378b16b0e71764baa586bb0c261aac38d87130e618fc781868330ea18f447c80a92a02138434186710ad615b42b195c5256a4ee49e988671fc2560424797a11f665ec447b4fe1a4ea47c474798390e863e7c7f087490e321944b0258758b9a44d2c39d2810bb25d52c38caa31e8a3a0cb7488f91f5642262479088b0df1704baa57b18a4a5ec2bf8c8eb0d025fc2c31cb2b1df24a04c308ba51e2a5c3c7819862a3b70d5c8fe4db99b72476ac36c64111e544ce9119132b0d73c54c31970eb0d35c3c78a5133a2663c52848c8812121618e5b993faaffb5ff458b9411247e618c5d28f4caffb5ff491f8ef9242a2cac7a28f4f15462a3c47985c10a761a643448fc711f20ce492650938e0a424aa5ed4bd11d9619e7a29214b0cb233c3ed90e0a12713f484957fd974a618c7a64f07828e3c1aa9ad19b2f3e54d4bfe5863a432488c5b18b70b0c348645b99222afb7103cbed585f95464e84857585da03221228dbcda31d853e4e47685d311da1a647c95717aae623f2901d2032e2d381670288f4b0470824c11526f91d2433493791b6b0b30d64c2c56b7a0f65772943c3ad250d448638194369c0323e41388e00aa5323b4441952922423b1282cc8fb11ea23dc11b9058a26f083c1b19136ae2f5c5cb5b585b845a415ac2cc0472e915346a6888f8b0af56fc47a561791d623ec22f94a302c252bcb0b50f9a92e382487c90a8b0ab528c7b757e1a8ee1be4bf088f4a7b323e41ab93d8a1735ccc47c565fa9d61eb492688e8a7df49aca7252bb91da220c95d56c9866a562a8bbd17711f53c7e0238f1eabcf23ec6c7813322f6579cb644e9191e2022c1049689305a3dbc8388ec2a76b0d5caba5391a5661f846ed5527aa4e4e4299ac8ed03764cd2c29c8ed0846051cc298209008e4ed299ac8ed04124cd2b2ac8af2ca94ebe47d88af275d419e23a9066a8db320c47b926b28d9460e3eb91831d224fbaa88c8ef115e04c4a0e81672a22) (ReplayFast.packedGroup 6 0x514699f888111da08240a3803b1e214516475886b2289417e2e0905f2851547679e8fc6a9f3414ca7c561184665a82bdbc4e52f6d3d3e7a797072c22547490851bf91e61764b3c55b3a2364f6c9e788f32b6623bc47e80850c7246faad9c8ef30c209dc9db88f3279e23f49ed911b1d9251dc47692af0bb24accad994511d4a446c9ed947704e209dc13a92d3279e23f44799861276e0c5447788ed255e1764440884d2e0a23ecbbf90c923da3e6c23b8ec92ee24acc71a87e91d263a348ee92211d461c9c75c5771aee25eba752d11b27b651dc138827704ea4b4c9e788fd11e661849db831511de23b495785d911022134b8288fb2efe43248f68f9b2eda3b2482e84412f5e38d47498e8f1d1a3f3491091a50e3a3a9475c55b3aee259c2a28d3db28ee446c138827704f209d496993cf11fa23ccc3093b7062a23bc47692af0bb22204426970511f65dfc8648085271a4acc23b93751cca5de479e915b1b3e03dca288f771bce4144ad98eef027e01348e88f6f21fa477c85a8ed52676115c0fa8e632a6d5ebe4768277279e23ccc3093b728ee4abc2ec88812e0a5ebc27f8e332cb61fc4929867311da176447786391e555ebe9e988ee9d733ae42a697af1e5e49743dd50c991da17644408ec90d3259e4b679533219257bc78685451cea560c7578f232fa23b0404490411f7241747498e8d23ce3e6c9c491a524421f2475c90389e233c444764df396c623bcab596b522022decb664dfd9bfa37cc8b95095aafe475c47d92b321295dc6322889d1136435a9e7c8f304ee51dc9e788ed1bbe23ec3e992af276e09d490d53cf84ee377c47d87d310f64f6c88d827525a64dd47649477279e4edc246848b062a2124a7c885311e63bfc475938d2ee2575447791eb08f2022482088f71f3622bcb5482eb20d261eca1394252e5e3d9c84092cb24e651149fc53cf84ea486abfed05d114641aac40d3f90cca19bc3a9890a9bbf23cc9ed82792efe09c413b887b223609d496993751d92346462394770672377c61998812ffa23ac58a85cd2822613c67993cf1c6638d4bff8d3920024f3c71a827727b63b2471997ff22360c54ac95001a00238d47648e332ffe34e443d94770b9a613c679941118664b4c9ba8d19188e1b8cb34955d15465db49d091ed010a3d1464088ef16c63e6cb69934b197646c47098fc110922e9443292b32e1e50247fb958125ba5d24a56803b017e5b7c54786391e8a2db49e394112da64d2cb87959716f661dc85e8cff2d6a30ec627954b2c264ec296ec7bd1c6a38cc47687830efa4b74938905d1d2e467c79692570f724ee4bd75581acd21b8c43d947730465604a405001992e560c8f5847901124104ba88fb9190241a44778b631f3632ec7098fc1174a505491f88491fda4acc96e905d20022decbf288ef0d0238d471985cd276a4b2c27e85451cf63e1c7e385ed0f7e1f2434990810cde4c52bf2c8ed16525104b3e84ff26962db455197e5213a5c3c5c18feb2812565cb668ff728e25ad46508c3b189e54c468696df072200bc6d1917ea00318e447753b99fc651a29e7c2771bbe620447593db10f63b2488d947720324f3ca7c4ddfa7b609e4bbf827104ee21ec764827525a651dc19c8ddf27b609dc764827525a6446c19c8e331c6a5ffc9dc83152b254ee613b85e304e221eca3b93b90e3a55747dc86e32b054ee69dc936a9bbf4064b73871d1bbe21eca3b8361062a1d1436e9751119e3ad26efcddf2ce64ee475a4ddfa8ee560c7dc91b12c321d047099051255e377a9dcd3b723616206019840f04e221ec9ed911b04ea4b4c9ba8ec928ee0ce4c4093b922fe400423c808911de5d4c95987e120324e448ee831521de0bac7dc955d20f6393caf35753a00211e4207803306724ee48bf827104ee21ec9ed911b04ea4b4c9ba8ec928ee5d4c207827104ee21eca3b8361062a564c46793bb27ae2124a7c86dd11da57543a294a320f55d4eac191b11f72384c42494f9255e575447694a32ea63a62aaed6190e82414427f8ddfae9223b2800c40f00660ce49dc917f31023b7c9ed827104ee21ec88d827525a64dd476494770dc64004207803306724ee48bf8edf04e209dc43d93db1d9209d4969911b28ee38cc71a96692ffe02146ef96690dc621eca3b8361062a52043a2955d2afe13fc846846b2fc623b26efcddf058e5724b7c94029bbf09dc13896690bc6103c0198339277245fcc408edf27b621ec88d827525a64dd4a3b8da31d8604cc8bd8e171bbe37541f393df27b609c4b3480851c6a38cc764827525a6446c95991992722123421e8f3522ba52b495d53dfa79e2122800d01920021b8c207961927be41ec16782cb211a23b4099813b22f65a748278ddf07ce470c931929722ad40068008361062a23bc3a2864120f60b3cabf81332d06470a800c6e3081e21ec6d18085200241ec099917b2d3a413c6ef8dd52386498c8ae500190f6500c10491b111da384c95757e3afc640029dcd88119e630cc20793db2efe09c413b887b223609d49698ec91a32311ca3b92d1046608dc14393b925661f843f190191dfe4e447098315109a32ecaba86e326ea00cc207966923da02147cd916309fe49c47c351639f3623bc476927b295a02ec7b781330276458c34085ef25ba51e4ad055759d921f8c77f87e11a7240643f292b318b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x373447a823708f20cc4828835704125a24b4f912f2296463ca2f8ea30ac23e6cb0c97b92d6d594ebd596e304ea486a7c7d54729fa11ac83551a3a0864e6aa39d47311ed494e9fc808b25953ca6a8086392b41510e3fb9080a3c73aec8808e24a5f7362c1bd92fa9d775b6c75d5299aa0218e432088f12b964a6447c974b91fe0dfc2478f80a533572c31c864111fe23c433886752a0223f494c88f9091e564cb1e88faa53323f4ae5864111fe18e447886730c7a54043058f3d0d06414447a92990a4a11e47d1905d11f2123c7b495931b064acc1c388fb2a961a7c349855f09ee13f49e986dd0d7252dcba58f8523c61ea43d88fe928863ca4275887b24a6468c7f252998c72572c32088ff11e2540423c8fa311f23da494c88f5091e09dc0b190511e7a23dc198860b236a0d341aa954707ea3e3a94cc64111fe18e4ae588f12a0223dc9b388fb11fa19d431f863d253223aa75ecebd2ca540ee829903aad0b23c4bf7910eab97540431c92d92b9546be7469106ab9718e447886730ce219d431f863d0c82540479e905111fa414c43d88492e0a40643f184fd2b9623e48d796852cdd46be47d92b32b8223daae5c63f11fa19d4338863d20a621ec424901909fa392431c864111fe19cca808f3d20a223d447c95cb04ea552aae5cf3d11e223f443d970526d64e3442492b32b96149447d8683235e5a1447a88ff11e23b8c9c295a12a960d5cac0813b30b546be47896851ef15bee47b8727066208dcb7d91aeab9723d447d88ff11ee416422f95cb066208dcadb83150636464caac8dd91c0603d4a0f8f3f1b4a45fa9dcc0ad2c45495e89798591d7d3a5e7028c8ca50723ec47b845f081e08dc19891932ab209c46ec8f611e7e00c414c586d8e523b8a8ffc8f1028e5dac83c4e8990f63a22bb5cd8b1b124f6cbb54f5dadfa567aa95c8fb0d8254aab57c8ff08be5aba8a3c85f20ca212ab97c2772e5d448e8919146abcf2d8c9a54e0186b23802a39c8f5066208dcaac919329ea51ccb504dff987648128e5c8f5066223ec8c991cb2ab208dc20790592f465a846d48445088652bc6ff8daf2bce3b0a7a4c8f924a23d22addd3e12b753aee5bd8b831d763d72784c8f5066208dc22f8f0923fe49da755c46f06b63aaaaacc23708be55629e2d5af27894726ab595351be548166199204a29330ec6ce4f499e9246baa7cc87b29f1481690297eb26c65b32902cc3311ea313cbf596fd240a5b32b3dc4fd2cf539563ae9120a3cf5b6c8f35273adb6405276bcf4b2c154ae647592b91dad395e72b92729cb3396472a9148a7ab23e48d99525067244b2bdcc0332f7142ee7b290baa07721ecb825359affe33fa94ac8f7066a23dc22f92bf11d65fcc94a9359005a3e3c06380d103f240ec77593d49e0f23f423d8f069bbf373447a8ddf2e164a448e4986d2505472611682331b9a4b4c948928325163b249ba905323915ffe0a384231e2155e6abc97fea4e323ac2cb8f9eaac30decab0554b86ae23c4b71912f22955d260b281632f9d4b7699e937ea53321ec94c55818102042c0794d9db0d63672c08c7ad302160a6c14924c9c43388447c545da4825172aaecb7b170623c47128f5d2a6a3aee5b196ccac9323dc6419648a37721dc42d884ca28b45144754eb1a5663ac28a2c59722895fee43d9484a8ff51fcbfd5829817260a2960c8fd2582214c8dd8fe510c63aea800c37d2ab55ffe8219142a88b1a5ca8652739caa3de28c9c8f7046e117c8c951418e1e45028e5c8f7046e117c8e54f6787660edc788572fa8ee21ec42454259c125cfa8b8c8fd08ea49fc8b84fb580fe4b9c6e19844a07321ec81c515181520c4c89788e922a23b347da5427a56657541ff88489f4f103c9c68fa711e940e6a2888fcac2742f4adc8c3311ea59d4902920aa14b38cc71a90a49d4b2ca447692e3281e3a92b5ec37906fe5af447d51b7acea56c48cd956eab774dccadd541fa83e46daac7c48f2b1d407680e8cf4a78b37849e29612a8bb51749e051e7970637ca757cca1200a48d465994ab297e559ab42c3572d093c36774923d2acd530616192acae7733cc47d93ef24d6527465a8cf52e7549be87f8c9719395fa65d288ed11d64d7494096db2fd237ca7bacf7511e146367c882f0a0e33e447b79070a05323f41b99028a19b23a4866918d24de4464a6057cb967a2cfc70797cb28295ef634197bca4bb15dc08f88e89e5f06bc01f91649e57233c47f84752a753c5661d8f14b0231a0cc08565b88be4752bd8d0512f613b8643c88b91dc146b6474947f0a3e46b2987c357261d4dde475868126ed398e90896cd2b72311cb3a98472415416647a88fb11ee117c1989058b01f603c4744ed5ab7254d4a2c50b5a7660cc482457af987a3d2aba5c8f904ee0ce4ba5516d91e6190447753efa7de51b28b9c8fd22e625e48b6574b91f2123cba5548da17a5b34a4b96feb0974174c25555f8846011c1ac955eac0705b4b0188eca0ab101c82a554188ea5502ab7d56f29193ae678795db2c1d51067a79441162d3a8eb6a88f89d27022cbe252e396524b8abb8d6252d9936766f096132bb7576c627544986b251226d3cda71b3a45aa6cfc08b1b3d36f66de92caa3db020c23681ef22b5432647a82bd046643aa981d48f2ce953969358cb529ca4c0aa58c0b529613a96b6d93ad1ead) (ReplayFast.packedGroup 6 0x5b9c728873927d64ca4b2f963711d202a48fb519d91d202a48fb88f6a0ab058c82a51f7a7b223a2948c2852521541ea83885f2a2e4acc37c8ff12dce0e0c8fb96dd0d82217cb2f87372339541e47b88e9066a562a8abd72122ad403e828933f0c1a3c428abcea311e2051c47c95010c7a18fc8ab9587201e541c959837f06e60e041c188fb115e49c4b8193692d7e1cdc83c8db0aa0f19046ed500fa2ae190447895011d46051c23b88f920a223dc807950723ae23ec95992712e064cfc44082091e21455e75188f1028e23e447a915725720dcc1c0838311f622bc83c8f52a573190447895011bb55a46a8696909ea718fc31e868311d6173443085971ea652d48b392b920ca4ada8abc8f511e223dc1048ea311e2540432088f92b3a417423b91d707064acc807814722ae47fc47d868311d6173443085971d3647348a695372af63972775cea32a0218e496c52c38cd216448404ea39d4614ec77b905111f2452c9614ea39d4618e44784ea39d46540432098349d473a8c77587ad11fa4a6434190512d3621ec37c88fb2cda540498f8e1320065fec475945f11f23f1cb908e510c7e4f4c80c95531d9a1b74b738f371ff65c74b0c871b0ac260427fdc56122594c7e75188fd2a025a6c47d86412b255c7623c835311d64c6c6e692d32b0a3afc122904126ea0344066971ca00717347e34eeb9dd6190447f580f9a1a343cc0790029dd741447758ef70a7623e48a5863911e14b0e31c88f09dd73bacb9088f09dd723dc75188fd08f23bac96188fb263e23e42478ffb09fa262ca8086410c7e4b549e997fd1b064a7c1c386b7296e21ec90783fd1fb65a127fdceeb11f2123c828914b016602d482692d4b00f40546f9531f91f211e447b8eeb091e4b0c3418ea311f6580c98f9417083a4144280901b300e3fecb65531f891e3c7c05980b5209a4b52961ceeb11ee54049b34eeb9d4643cc64188f719fe23f494c868320a23464b4d887b0df223ec6798eeb188e4b0c70988f9091612347e38ba52e42394430185cd0c8218fc9e98b2b11d62c5c94098631a72406476686dd26ba517ca0896d327f648b4b738f372c325c3c7fb84f70e925e6438d87152b2e4c7c6f08e431da6400c65d908519165bf46278c3b23ce4844546820925294b0e47b88fd1d465a6c47d845f2a021904acc514b86ae452a775c8fd1d465a6c47d86832532540437c887b08f223dc8288eeb1c2623e4245848d1f8e5584b908e510c061734320863f27a640644758fdf2dce4b0ca2f8dcd23d654b420c82b306a6022c71192cb1bce0bc2a96c86311ee558479b845f2a0211e49e6952d20364afcb1c93852f0e3b749cc91ab0e4250da775c8f711fa3a8cb4d88fb08be54043209598b01f20d441b980e9bcf379c7755603ac06058c8a24f379e6e23c28f5c37b06fa4b4c8f554378dbe50dc3c392daa57f06ac95f8fd924f636cc6de51eba3d6578aa0bd41711f1601e47d8ea311fa1a0c47584e110d6165cc038e5930024c7c35e882b30423ac489d531f8d064c7cb02552d88f25b2c80d579380fe03f29f1d60b19155dcebb697729f1f2cccb554db18ff61ffc89e4ffb91fa3a8cb4d8ea324e209fc863863911e21904a8088fd06b2082437196011ff636c419980b3016a3e3c82693e32f2621eca9656fb8e525beab42ce45301d4f8e8288eef0c0e4f8aa2fc1652ef142e632088fe9d473a8c31f90b89d47190447f50b98c7242e28a5c209229542e647c863d20a223c485c853b1fc63b3479b50b98d064a6485c88f90c7a414c47e887b1d4623dc2928c81197623d4a808fc70c82394430185cd1dfe34e480c88eb1d9a0594b98945f1d46320447c868325323f1c30185cd30c630cc5d28b1728224a047d9970f28123fdc475816526ba3b3459586411a723944a80863d091e3464246848b11ee32ec47a8cff11fa414413883532d0a23ac478847911ea3d9472a92d12dea439480d82bf057a49eca7e80831ef15a1664b968509ee60a475188f90d064a647e385cd11d623c447b88f51b9a44bc2b093d4b05323ec678903f115e1ae4a5b903d246652ac92093c11a223414a2d94bf19663284c149148a8bf311ca2f8e1330c630cc5d28b1728224a047d9970f28123fdc475935d165623c42478d19091a122c67f88fd20a23d94b548e5511f633cc9688ddf2dea2a3472b901b242206b40d781ab23ce428461d9149189e4ec4b7e956f294a08248f6545f91e211e4973951f2fde0d5c897945f1bee3a4279bc2092a95517e47588f108f24b9ca8f8357041239dc6fb8f27305a3afc12b945f1e6e532a7bcc1ef259560a68f392112b8a2a328f3cb7b23cd42e6b9088f5217223e447a9627253218f475188f711e2414410498290c8223c4a809592b05323ecb548eff2cf63b04bbc8e49119a2324c148ea311ee23f43e986e310f61a0c2928f7920863f947778f28ac4f23c423c95012a3e5fbcb6e8def25a95446a8891f49d4718fc31c88f111f241447518ef70a760824b134ea39d4623e447a88fd25321a0c43d95012f72123c7e38e510b9a178477f8641203223ac8298ecd0dba5b9cb4f88f108f241441ab96e30412568473b912f22963bbc75f904109ee4fcc7f28f9b24a61feca21569f9f8e23ac0b288fd0dba3b34478950110f623ecb4f95c0af7323e4b2988f49d47190447f569f91e2)) (q (ReplayFast.packedGroup 6 0x30c458b941124122a3c7a796d324463d349168ff711f223dc37c88eb26ba3dbc3208d3911fe325c927987d16564844b6d90f52e1e565c6f08ca1246e2d8cbf4863918762dec62796fd19163d6c64e923d197623d4b4d8cf31a3252fca2d936f30de33d4c2195b12e01493e47a969b19e621ec62390f318622c5ca089209151e3d3cb6992231e9a48b47fb88e90c8223fc37c88eb26ba3dbc23c8d391a32325c55195a523b63a64104808b1db20d5c97393a101523d5c828803b0082364c09993e9249e5d7c87a87412dbe041c0818e3d2e1e1d449b89597246637846508cb3247a440c0d588ff25ce11e4a8f835706e60f348f0937d07663874c188edb3049440e67f924127823444682910328b62dec8f38ee916c630ec65796cd2dd5440e3d388f50df25fecb4d887b0cba440c32c86570a564efc8e092b30fc65a7477f8e6f1f4e1c54388917520ba117c841852311dd533632088ff1ede23ac47c88e911fa0dcc31c93d09ea7190447f8f53290e190447f8f6f08f25404abf4f539ea61c0c38293d29ea73d4c7b788eb299a21ec47c86392d8e538411b8331081e5bdc763827900564a2414c87512c321b749e956f78c723d4c7b788eb299a21ec47c96c729c25bdc29d82370c8223fc22f8683081e373423c928f1d4650043208f6f11d623fc6e6928f1d4614ec11b868310f6103c23c852521be23fc23c911b04ea4f6cba8831b2fa202248208ea305b236b286fd70b2bf15006a0090df1f363ccc47588ff1b9a4a3c23c911b04ea4f6cba895c10112122c18a94272db24b2c6f18dc69e675c2cafc4de384ae378c7999744ae173b642b2873aa51f08dc47f83732fa2072494756f79ea63dbc47594cd10f623e431c96c729c208dc32088ff081e37349e780332dee5c2c92d92bd0ea2586436e93d2a9c308dc198864111fe117c2078dcd08f20824045835725ce39dca708fad23fe3a8cbba8f711d3243f47c8912f29ea571c76695192f7a3ad27b8c08b041211e4b448f7102660724a5783a4ad8f5b1c381870527a55b1e7a9863911f253345d296c730e62cac9409863162e50447d9970f0a7623dc2928c810d06190447f887b11d64d747b78479188e34e468c82091db20d5c73b92b71f5a2a3467f8ea31fca484439d8cf323ce1594a6b91ad19765404aec8ff7287e5a24c168c332ade3adab63d4cd2ff63d4c31c864111fe23e443d88eb081e3dbc6e68ba508f234e468c8aa30412022c76c83571cee41a47d68cff1d461d0495b8a8d197647fc7f296c71656176495792b30fc63f8ca80863f25aa6134b44982d266643f483d9150ad8f33cc58b94111e8a3eccb879869190223dc5bd88eb26ba311c64b8feb23ce535c8d68ff7194250fc91b948b29565164704964116c65b1a7f2c7d32dce1ff47f28eef2a0256828ffc3570116082423c911b04ea5a24c16912f21f94ade4758dcd06724f3cb914f5391d223aca6688f90c8223fc7b78dcd279e4ae2a66c64111fe23f47b7814711d6373447c94cd0c7241e2909c5cd10ca23249b5536fa6de521c9094f0d99663c32c37c8f52d3633cc47d86f9174a346464b987d26de2cac67a9211293a5b34c3794989ecf01047b352b98672569ab10cab9156e38242c19370a87f325c650923729563204a1f88f6ad8f3fac67988fb188e325cb6695b92916322c7ad8c9d2e7652fc731945b18664dbc8798cf52d8e5882a6ad18929a961f6bfd85d9255e1f8cb3e56c795722adc704949d0b065b1a7b7c63911e151769b8945ca35b311cad78e6a9e43020c17c8f20afb34c6cab08dcd25165f62734c353048a5544ac2541388f60944a09552191f615bc2b885750ae64a6ca904f8b9f16538483487150e363b0c7698e691f123bdc8d694aca0b3446c82c55a7ab4e23e2b03c8f901525f826d6cdad2c0d5c8e47c80a92e113e2e7c5874106c25c8a8e9c08923a54f4647e820901164f441ab8edf1f5a3dbc020987c9f5b022c23d9877049e547a7b7c8fd08f6051c97997951ede5dec2108fac9b6357642bb80fcaacf33fcab350e991fa0dcc874548b987a313ca455637a22e5882925ca8f162e4844475935d11d25b34adc924b2e7d4ca66e693ceb0872e44c218b8e9b2f365c6ca956ea7d738f471f97269c8f39147239726a3ef36346c7956e9cd7378488b9148abdb541caf650378c8223fa740ce811e9d46565b190bcaa0f5404a8354fd91ee53f4aa3927b00e20c3c8ca53c9915e4d849e48f7b206d61beadc8e04ac873fdc8a492352956590aa6cd6cd292e503a708d43d1c213bcec3088f8a523618447c550791d2541c47a88f906724932738c8f906724f3c80f57d9a5a65f62728c12f22bd5baebf596ea9d67618447c505588360dfc82a5507aa0e23f4b4d90511d66394427b88e923b623e2728ceb31ca21b04457950711fa414473888f911d24a44779837925a93bce47488f9115e23f477992d525660e1c1c4904d25a64104a6c83fd07e65074b4a80cf019649f2738c8eb0d02165c77993672b261f54738986e9d6718e44784e5191f223a447b83352b15541ea8388f8a3af4acc3ed91d6a33b14743b093ecaa0f11d4a83837329dd541ea8387db233a233c23a97fd10be536444f86f91ca2541c3ed919d0d823acc47588cf08ea5ff442f889f0df24e8c1bf90551cd623a405491f69cd7597c7354e51abd2) (q (ReplayFast.packedGroup 6 0x479c8d68ca1196648f465d8f67297e559a74cc6391ca223dc8028c8327a223ec9be969b186623d481f96170c8223fc47c8cf1162e50444758ba51ede11e46238d391a32325c5518e9901160d5c7d68f45151a41a4beb8cff30d23ecc61d970f189e4654a049597235a583c7828ca1246a3c32728d3d111f64df4b4d8c33207e585c47c8cf1162e5044475935d174a190447f8f6f188e34e468c8c971ca261ccb908b2b2502618c7d98cbb2e1e5024acb93b127a223ec9be969b2e4223d447c8f6f0c824f3c47f53b1951a48448f38c3b1d723d9c67f93b11902401491994ab24824f046888d0528b652fc5b18f52a79f5b8c9e792b89ea72dec6238c9723ce5b3461d97eb189e567c6508f5a9ca34f4447d961726fa5a6c619903f0c8223fc47c8cf1162e50449048ba51ede11e46238d391a32325c5518e511ea6022c1ab8f45151a33fc83496d324463d34b908fb32e1e5f5ca6b95af197630ec75c93b1189e4654640959f1d5d46566238c4f16f630cc47a97eb2dfa611c8ca4f53828e18e4bad537dae424df447e4fad9cee3eb2b0bc64111fe23e49e888fb11d63dbc23c88e92c2e21ecb4d88f5067200cc7a988f71d3261f4bd382090116581c1ab92e701525b2483494cd2e620bcc17b91292e6a5a3cc12905101c638bc8f293f09d3323acb4d88f5006621ec23c91db1d32082404596071db20d5c97396c920a206acb8297310e820bdc246848b02ca457cafd812f211a4f3ca304f5391d223e49e888fb2c2e5a6c47a83390c8223fc4758f6f08f23944c3e8b2b1ea63204bd3820901160d5c97380a920d20b6483893f101c644a2bd3c87b02ca5c14381870527a561f6c3e91bf0c7a150c8294f5391d24f4447d96172d3623d4c388c33174a2c5c4758a8f11f23d4cb8794091fee190447f8f6f197640fc69c8d1924224ae4bd3947719fe5174bf493b199e2311c64b8c3b235a313c65093b1246e5bf4a5593a8af4f39dcbd38fac9ca323acb4d88f510f6190447f8f6f08f23a640d592b928ee4f3cb98815f1ca151762ec88812e094ea667888fb23ee4fac9d4945cac2f23f4a8097a725b13d4ea088f4f2da65e9c9fd537daa024b629e8c64111fe3dbc23c93d1290e5404abf53d1a7a2190447f937d200a3d4c47a90f318622c5ca0888eb26ba2e946238d391a32325c47c96172d3633cc93e972130e62cac94098632da64fec916970f2b2e3c3c9199499264e23aaa4cca8d2422479c61d8c4f2dfa567c6508cb3247a526429d887b11ea1be432088ff1ede11e43d6970b225952667828ee928b64dbc67a8cbb293949f67a988f52c2e5a6c679887b11f24f4432088ff26fa40148798c31162e50449048ba51ede311c69c8d19192e2a8c93e94991e8a33fc75196d32a32488c7a6922d19763ed4751887b0df2190447f8f6f08f2546404583570d061494ae38f8b10a61f8c9e94fb599063fdc91994ab1f6a176431f8e889f6b320c58b94111e8a5b4c47a90f3186223ac9ae8ba5188e325c5958fb51fd630ecb6d8c4f21ea5bf4b878f05191646b4a4e8c9d1942574c9964e1581160d5c70a570b8ac25c2aae3c35701160824a7b95c71dee5762b0bc64126fa3dbc47e95012fa14f4632088ff1ede11e49e894872a0255fa9e8cf5311ea4f44474937d0df223acb0b987d11f24c9e32088ff066a3dbc6e6847901165db41ab951f20d24c9c75f8ded2e45585e7a988f527a25a6c474937d11d6190447f8f6f1b9a11e4104808b2eda23e476f8e9906ae4b9cb64813327d20bdc246961708123cd29e8c8e90c8223fc7b788fd06e623e447593d10c8223fc9be8f6f08f223f4be888f9205223a447581d503a607348f094cc9faf17647eb54cd86ae4b9c0549070a6fb190447f8f6f08f24df4a4395012afd4df67a988f526fa5a6c43d88f7299a1eb429286830c8223fc47c8c810df243cc5d28f6f188e34e468c91272e424db4c399863197648b47fb960916c633cc47a90f3190230c46238b1728224a04b6993fb2e1e565c6f08b7b11d62db45c1956b1876313cb7e943f1ece33fa893cf5311ea4df4b4d8cf310f6533432088ff11f232048798c31162e50449048ba51ede11e46238d391a322a8c04583571e8a41a4b6992231e9a48b47fb949919fe18e49fd970f2b2e378493e8a8d2fae30ec62796fd197650fab04cb8f1722610c33696089ecf11e4104951f1ece3eb2bebcb171e8a022c10488eb26ba2e9423c91e72a023ed47a390ad2d12065cbeb527d86ae022c10488eb08f23a649f480c7018604cc0d5916924fa05947d34fb5962e2cac7f597e8a933190447f81470c725d6a9bec64111fe3dbc47e837326fa521c989537da99a19047b788eb11f24df4b908b7b11ee14947a988f50f5a1a0c9b6853b1902311c8798ba518622c5ca08920916c648fc9118f4d245a3fdc37c935d1a72346464b987316564a04af3970f2b2e37846509237293219047b788f911fa23fc475972106e64f42a4cca8d225a4a9c90896cd2fd230ecbf594991c0a56e4c21973f1f1240e42b285610e7d526664b8f5b293232ec923537d91fe11e447e8373028e4bcc8148dcd0412022c1ab92e726fa44bca7b8fb5295a449c7618e0d30624a2c8f0848d23ba079491754cd8c8223fc7b78479299a521ca80957ea313462430d54cd9ea623d4a66969b19e6320462390f3174a) (ReplayFast.packedGroup 6 0x561647e8f07226250f42118251028e4e74b5883812b063ba4ac29173267a3c9447480451c06386c15d927b1c16385c80d81a930e64a5c8e98ee4a1bb437479793d12b8a23d29dcc8f9263637349dc4f2fa1ba23d432088ff2a9623a4b908f2f30e6521cb134f2f974a2c5c5468f4f2822552c474972130d243746198fb32e1e50247978cf128721f4c29d88f927a223d4138864111fe0d4c65d961711d64d7469c8d19192e2cac90891e7187661ac75c95db29565784466948729e246d464094eb229244b4650952120e632cca5f8fad26155786a1c88eb2bc2059431e863f2075578686e972111d6190447f93d111ea585c23c95012d1223e41a9827123a6578423c987b008e4834159901aa3a723e419b848b23693cbeaa588e90a7623e49e888f504e2585c475864111fe3cbc8e998732a02521cac951d38c8223fcb0b91d3290e5404ac951d3ac2e04ec475864111fe3734aa5847927a2474c4758209301950e6aa588e90a761a0c47c93d121ba23d41388c330c8223fcb0b88eb11f633cca1c8f2f027606ac0998f5b290e5404ac94f5b91d6190447f96171b9a2e9458b8a8d1e9e5044aa588e92e4261a47d9970f281214ec9e8910511f20d4c65d847926ba34e468c9873165648448f38c3b30d63ae4aed94ab1eb646048e9c16128be54048e99622a30323ac20791610056588cac1949523013cbe47a840f11d2149429d86831ec258341198ec300625bcc79794eb24ba44b2a1cc8f504e25b7ca1c8f632de5437686e864111fe521c9e89617254e45e4b4d88faa54f437432088ff290e552cb0b88e90d0614ec29287ad254e4b94b4395012b25437686e93d10c8223fc47c83532c2e11e4041940729665c84c0a81c71c45437686e969b11f5437647590dd2a9659bc2a18545203239a40b28e889cd323ac9e8864111fe23e4b0b8dcd1cd211e4adf88eb10f61be4bfd93bd29063b34a518ee91d860acc9e6566f8c8223fc9e888eb2c2e23e486e8e69263637349dc8c3116c65f64640863916f62e9465d954b162e504469c8d19192e46fc595986325023ecc5b6970f170650247fb966f02ca517c79e869f0d2618f431f958726d6217c431885919e643c491994ab2b9e30ec8a48ca11d1232cc71a92bd25de5a2c5479119242258cc6c7803f26b2492c7a5566fad3623ac9e8864111fe23e486e96172fb2320498d8dcd277230c45d28b17282218e4aa591bf25023eccb87966f30c650247fb8b2b06a632ec23c8d391a3233cca80955123de4452ae7cb2b174a2c5cbf4956b24222e4483a9373151e193cae7524ba4960a7c9065359aade3b0cb7e803f26b250fa734cdcd263611e41228e6904fa3ba2aa8c8ff2aa209f4b8e51ef962e2a3c9088b7b028e33fc8f78b8f0396074483480a91d214ee647c93b929a159be5958b172a025fa49088a8f1e725c7286ec8eb24ce43740b2863f1d114376b0b82092a9623a429d90dd0fc659ba86ec6f910f6552c474987327a2585c475980d0a761eb434192a70a4a4b94b4395d90aea4cac771864111fe23e4af0835308f2214c38d95012cde564c36e848b30f6437477781471d464b043a34f5b9976325c62796fd245232847ad94bf28b6490c9e08d111a0a504c67f587b835e61ea774c35326365612b19cb7b2c2e23ac9ae93d10c8234e447f8d19192e5b7cb208b632d9a56e4b198c8b193a32bc774945b24864f046888d0519fe0dcc82795449cd30d4c23c82451cd20decac2555191fe11e4475971d04960decaa891a123ba49ec1c9839522bd60560419815259561eec3d9076aa97190447f961727a2011c1048f3911f25c84aa550358fba40d2aedcc97246e48cc650900519024522914d2292bb6567aba3c45f0846094423a83732e8e413caf557df9b2a364c6c688e901525f7ac20d07330825352b29cab90b062adab0bc63911e147be6188c3b11d64d746409149287e47bcadc8b632d993dbe47d840f04e20cc422f9561046e4004b405181856646029e8c64111fe4f442e68f6f11ea1be4433961710f64dacb73948725664b52b0bc8fd2a0218e496c4f6fa7a217347b7864111fe585c47b9653290e4df443d97e110f623fca4388f70b9a11e4b03984f109223ec95995011fbd5f8647493af1dee14fc29e97e130b95d6e3e990e0a6fb23f4a80863925b1594e320961711ee23fc47c97212ca5585eb0b937d2eb64f4432088ff290e4ebc29f853d203218f4a7c575b91fa4564a8092d8a75f521c2e686811f8e4a6431e863f20a653e4a339018a6fb23a432088ff1ede4df447c8e83279d4df647e86392a024b62b0bd3d10b9a585c47d859710c24df443d984f275e1c149e9537d8c8223fc9e8937d2c2e23ec47c88af1ede23f431c81472eb6424c31f93d320ca4182b0bc64111fe3dbc23c95012afd4df677988e8ac4f190447f962711f14f469e888fb26fa5a6c47a864111fe585c47c94871ede11e4a8f97212dc6486c6f795011bb53b9629d88fb11ea217c37c86830a4a22bc3d68ee5254e44346d5859521014df63208f6f11fe18e447e81472a025682b0bd3d119e223ec58b941111d64d745d28f6f0c8234e447f8d19192e23e4b0b937d2d3640fc6198e5111ee320c80286391d3261cc595928130c63eccb8794091fee48cc7b393d111f64df4b4d863911ea23e47b78641279e23fa7b3ca8d2422)))) (q (q (ReplayFast.packedGroup 6 0x4f62c32c8eb25d2619447c93c92eb64edc31c88f12a02376a9e4d61725d240dc47e93c908ee051c47588610b9a541434088f90c723a7c870953d0fba4c4ca80863f27a6414c7258fc11f8e549c79e82e521593a7e9db9312a79318e447852cd86c25632a1ec8f5186250f2974c8f925d2123c81b51b381d246cab49c7c31f5d4ba681b961711f24ba405482092d264b349e48e9f06fe56b482680852c3623f4bc193090dc621ec7d753c991f24f241ab90eca7934b34b4992e911f24f2410480a92c2e09fc8fa95070dc6544493680852c365e0c43d8faeaf070d843e19783017a03da8fac8f92d2623f41418e9f08364ba40a3847728d618e48fa52cda79223e4b4992e911ea4b3413b905511fa37aca888e70ad2740dc475969310d64f243608597115e36bc9598379208936beb4993c92c2e36bc8c197c29b5f36bc97457c391d6165c34097c327a536be98988fcad275a4c47a53c991f25b2447b5055a0aa40da736c7950a4639b4b2a52e98c7223c2b21d0ff190223d43608c311a0230ecb8f96432cbe4ba49e455079dd6541ab09d2b52f1d4dee6f8937aad233b349e9543b808e23c410488fd2876461e4788147230d50eebb188f111fa50ec0a384770846057c0e39690a87723f493f98511d7d47d6478820908ee051c0b1841b30ee4a2c03f80852d2247d4a1d5511838e54429b1d3632c25400680088fa9b4323fc47d83732a02545a7ddc8f108ee051c9458fbb1bf2368493f8daf1bf9421e47a8331210d5c9e13e828124ad5b8659596e128b22e3c5c898432cea19b4b9353cd884600fc9e697ff1e7a517ac2cc48d226f11cc89b576191fa108c1ac976130a2051cc2c98531f623c94bdf5649a1e6311cacb8f0f1a0223ec7e88cf31a7230ecb8f92292c9243fcb2193ab1901596eb2d88feaabb17847b293409b633e6c6d855ab91f20a0cad54e259c4a4404aae551391f608d4a89917ca8cf172ca335249a916322a860c209011602a41ab90c101ed38761e788149dcf082477355ad9d4657b278cc6d70e923c6290cd21924462d8c77c56d78116040401d80a906ae03f2a0dcc3111ea311c879941ab0ff4e84551972930fd5dc6bb895b8a87b30ecb8f57ef91fe4b14ac955a191f202a49ec574da91e524cba652a19e062deab0bc6412c2d56f647d88af2b7a4a6c950561791f2585c47f848f2b420dfc23a94eeab4323e41ab961711fe123ca80863925aa5684bf788f1070e0de44a4943d011611e4a25912f22b65b5c7d195ad1c3a095c1688e1f249150f647c848f04fe3ce4af850838d7e420a9e8d84728b15cfeab5940f1c12594cb9f51f59d7e413409791f4ac2f585c9e8864111fe50f447c83532b06190447f93d12c2e5614a1e88f906a61734340887d0c7223c488797f50d32521c7e3863d2cfa3bdc3f194d130ad5fd687691792fea23eaac1c8fd0c72108c12888f12b063e5c7838e11256623eca4390e0a87b4f4432088ff287a23a4ac296170b9a4f4432088ff10fa23e41a9863911e2443c23c98732a0214ec7e2906d2afe23344649095272251ec47d9477107a3a2c2cb91b51c7645349c28e4d234550f647e863904a211d4478951f11f15616b0b85cd27a2190447f958511fa0944a1e863911e23c1c89888fb2566218447c83532b063844a439098a87b190447f958511fa11d49e88251084650f431c88f11e0e44c40a3838122e65ac447d88e927a2614c93856b191ea23e41a996b1273a09c4be096a31c06474cb25804507a637748b582bb1c164a5aac2d3d12b0a4ebcb2b864111fe4f44b0b85cd10ce60aca4391792d3623eab2bd5c511e960aec15936a9ec718fcac353afab0a585c34093d10c8223fc47488f906a618e4887853b275e521c7b1864111fe4f4447c910f08f2585c2e688672cae23dcb4d88ff11f6117ca8d953a9ec723d413894f1236a23dc7b196632a9621843e988af1fba5404ac9554b91f65404ac953afab0a585cbad961711d2190447f93d111f218e4887853b2a0223ec9d79592a21f5b8c88755858c7223c2b0bd3d12c2e561432088ff08f223acaa588fd226250f412883811dd223e2aa5d5852a9623d4ae293d0aa97552cb4d88faaa975614b0b93d10c8223fcaa588f711d65f6447c5585ac2e4f44ac2957311f95616474864111fe552c47b961708f24f44ac292330bb261cc43e9501290e18f431f94f12b263f9c47a908f11f548ce5d28b1728222a347a797211f665c3cc34864111fe552c47b90051906585c23c88eb26ba4f4469c8d19192e2cac90891e729ae3fdc91996d52a9623dc8028c9719062e9458b9411151a3d3cac297211f665c3cc3488eb26ba2cac90891e729ae3fdc91991cb2c2e4f4432088ff2a9623dc23c8f2111f223a44758d392ac246f4ab3816502c23c949458ec92b265f44a438ea32a323a22ab3c8f719063464b4d8cbb11f211e47909005192e33cca559567297e32cc65091491ede30c28e5d69b11f55b5647a8c332292328465988f919765b54a788271066252fc8e58f31207e4f0420792fb1b325e8c9458fdea78333c4a5f945b24864f046888d052ae633fa8dec8e90a7646f4c07556799e6559c21193cd2e8d561647c864111fe585c9e88f39008e5c8479b554b8c8223fcb0b847911d64f44aa588f906a6561432088ff27a223e41a9961721ba11e4b9095013029) (ReplayFast.packedGroup 6 0x51dc98b9594a367585c6cd88af11fa4f24974903711f246cc98d8423226223d442f8f25028e614494597610c7e59dc96494872ec65d74bea92b0a5934ba4b0b90371b3623f48d98423226223d479288f927925d8431f9677028e11dc96488cf0fb61d7cbb195e9268239b477f8373285d5f562f085e31eca23f423b85e31dfe5f54421955d2a7250bc9ba927ea59340dc6cd88fd2366108c89888f51e4a23e49e4863f2cee4c6cc28928b08ee55fc73693c9206e23f479288f923664c6cc28928b2592600ab3bc7012b0e41942c796769cdb585c89888f51b3623e481b93c923663c947ca8e6d2636614494586c110be23f421188af25fe4ecc97592f12566439c8688ead25f14bfe97f91b2a5e34bc49515761b0a24c6c47e976124ad3c9631c88f0aec7585c6cd863f279223e498d903730a24a2c47e814708ee22bc0568ef725924b4cbb18f25237e4f34a918ecb1b9a50148cb8fb9283a3b0ca2297790bc63bfc8328f650d72524441f9044a88b3cf4a2255399dfe1ae42f1906511fa4d04a9c977caec302a4bb05131ab8a46ce97491b30c7e40dc9e491310c7260e46cd961725d25aa48989037279223e4b21863f0c723bfc967870527a54b3ea2e92ceb07323d437c975d2a0260e28d9d03711f2590c8d996a72c2e366c8b788f511f25aa475585e10bc63bfc7b2851d22264932755d16f11ea44c4974903711f2590c37c885f11fa60fc4258eab2566439c926833d21815a9e246848b015223f423b835725b24304b538445204e4a2a8d9c8f92c2e4ba481b91b31b3644c48b788f52c865aa46dc863b1dfd36e6246848b0df2217c47e983f10964acc86090e6a367585c6cd916f11ea23e4b5491b30bc2178c77f8f650a3a444c92651b3a2de23d489892e9206e23e4b2186f910be23f4c1f924d10963aac19e92b32182439a8b7c8f9067245bca3b9722a2df44c4b0b92e9206e4f2447c96430c72366cb54945d259e178c9e952cf91fa11dc0a380a904120ce401992cf28a339dc47e918724fe0ce410480a9028e11dcc1f97051e2251ac8fd94511d86057c8b795b32365407e47c833928ee407a967d785259e36e2b21c63911e144c66cd961711f24edc898964311ea1be4af695f5115e442492655edac8644c447c8639276e57b446789a7151e4ce2884c785221159de360885f115e23f4b3b8e1d2f354ce647a90f3188e30c481b93c911f22e9459592191e9a48b490a935d16665c1cb6993fb2e1e565c7878b7b19764ce44788209015223f40a3933f256a23f44788477267e60e49bd8f10a56b3c440778fbca6732d8c9e4935d242a2cccb838b6d170630c4623959725d223d437c96170f86366c31f88f9174a34e487f8d191f5e4c9499c86d5256a518c58b956b242230ecb66971f2b7248a47029235191a5b246518c8129c9590e47c833911fa18e4478903701525c22898d03711f218e447888fd028e11dc9db88cf134e02a489888f52c862204b4b835723fa5a9c946819b2685590e89888f5151e485431c961725d240dc9e488f911e22e949ae985f2e0e61a4b6993fb2e1e30c4a0486f910be02a447e84771976233c69c93b71b363464595972923ce493419a964319e20d5c77396a71c325d441b99026a26340dc47c863911e223f405483392e1161fe7fb9234aec30e0cbb04d9b91f202a46cd92b330fe44c431c88f0b0ff320cc3f863911e22e946cd8b63243a4f643ef87dd29fe46fc5958ef911ea584c94093fb2e1e506c90c8c311e9a4af431c88f11b361f6c47b88fd2a025f4295ed2bd19e2082447c8d9b25d21f6c47b8b6327921f7c3ee94ff237e584c9408b6d1906311c879922d1fee2c5c5958ba51a7232ec680935d1a322a3cbef9211300e30ecb6b971f2e1961fe47c88f711fa18e44789037066a5c2295ec7dd257a4f4a90ecd9b25d21f6c47b863911e22d8c90e93c9174a2dec62393d91a721f7c3ee89c71976320c680935d1a322a8cc33923f244661fc47c88f711fa18e44789037066a5c22c3fc8f518621be48798f4d28ba48b45958ff716665c1c9fd8b6d2e1e506cc3f8a8f1fc65e3c58b8feb300e5b3461d971f1916328ca379239248e51b470295b9171e2e44c21919b0cda511c7c49085278644f2c3fcd9b25664ba43ed88f711fa2d8c9e4935d1546619c47a86f928ba2cac599970716da320c90e923f244640dc5d28c311e9a311c879922d1fee4e840a384771a72271c65d8d192e5261fcc038c3b2e3e322c651946f2472491ca368e052dc256e458b85cd23e24e9ca28946b2c815e3e2e6978f2ef21c14ae59466a7b323e447b93b727b1614647e838130a14cbe1ee8839265e56ea6cdc8f9206e23f447b83351b36619447a80a92e425c2696c911b2e11619647e8d9b25d240dc47c9865091a122ca4388f7066a4f2442f86f92e06212c83793a302ca5c8447e814708ee23dc104976d285250c40208fbb24fe37c4a84952723f653f46f491909b3718e4478586591f223dc19a986506ae46c2ac6c8fd028e11dc104976d2b1a58047888df11b3603a4945927f30ee192c7c05865815223e29e4c8f901524ba49e488eb0b9a21ecc2788f930ca4acc87093b72d3651dc47a83392d294f2697488eb30ca4acc87088f9276e165c81b88fd279222bc9b4929111e94f2647c92e9206e23dc47e88eb30ca4acc87093b72592)) (q (ReplayFast.packedGroup 6 0x53e2994c8f506725c1c47d88eb2652103c019918525a2585cb348e5527a545667bf915911fa051c23b95012229400658b92811e9e1764baa8a8ea27f23243428863227d566e440959a9eff18e447854cf90f6533c7f687052031618647c98611efe400447a8639279d3b863e088cd0d363b82c30cf7f11f2618474196a6b0c3400447a986111f13dfe31c88f0a00340047bf96172e124edcb3988f90df25284a43848f2ff65da43418fe30c7e3bfc7e395cb1b215da65b190f3188e5284a43900111f25da45479379245a2e945519867091e4edc37c9089162e3d14b6993a11eae43d4b8796172e0e23ecb84967323d230c4acb8f0f2b4a4d74371887b0c8234e410480a921fe32ec679980718765c7c9149235295639bcc1196172e0e23ec47c9001276e5c24b3997692942521c24791e918622a8c37c9089162e3d149d08a8f1eae2e949ae95a5300e30ecc3396d321ea5c3c62395972e3e48a48799379245a3c3c68c86411a7202a4bef973b25660dcc9428cff16563a5c842573b91f25da4bef970711f6117cb0b9001276e5c24b3986411a725284a43848f23d243cc6238a8f26f248b45d28aa330ce1be48448b171e8a5b4c9d08f5721ea5c3c61895971e1e33cc65d90ff26ba5694c038c3b2e3e48a491a94ab1cde4e3468c848d1dbe02a4b9d8cff210a3234702920316560d5c8ed93190322544cc2a582386ae022cc1194030f061df438a871121ee469a6c8d6172ce654649e94e97a4063a5ab9dd70711f65404be84e6f98622a8c37c9089162e3d149d08a8f1eae23e45d2935d2b4a601c61d98672da643d4b878c472b2e5c7c9148d192ff623ec6e6887b015232ecb73936b1cde4acc2ec8ec91656480c7028c8d19465cec640833508be5f7c8428cff1b2255da8f4c6f92ff6373443d83392652103c73b91e9260e1d4438e925b1cde08b498e54a1ac2e4edcb8496732942455ca8c93d2a9435c1c47d900111f2190405494a1151e5c1c47d90012ed237349db8e712e12585c32090ff19e63464a8d8b172b4a2d8c47c8ba526ba34e4c2f96c91901617e65d90f3188e30c455198672412617cb5596d324463d3491693a1162e3d5c87a970f2b2e3c3ca0d9235295623e4054980718765c7c6458ca3196652fca2d936f19ea52749f78e0524060d5c92691db26322cac06280c10322061c8b4576991d6546e37c8867276e5c1c47d85cd2a3623e4bb492d4a94323e4bf78e18a76f400410488f901525c1c47d88fd06e611dc9db94492942448a9dbd70711f623e480088fd06e611dc0a392f3276e3b7c6d0848d2f29368632097071b4223f2bcac8fd01520d5c045979526324c3cbbd91e0a76f400447e970711f60dcc47588670df217349db93a721ce23e40548ee6a76f23ac43385cd0d025c1c47d88fd06e64004b8488f92c2e4edc46488cf119a596c7128f9f279638dc8ab8525204254647b2865327d938965518b151e8a5c1c47d900111fa11dc467837311f24edc5b18b6d30ce5b4c9a59209244623ac8798c472742585c54795a5278e3894912922d2c9223e49db9860ac9330c4b248ba52391592647d88fd197623e405496491a323b9ca2a50018c7223c2891c8fd0846448ab84c8f92e12400498888f50c724f3ab84d00111f24c4447a88f701520cd447e86392e11400631c88f0a6235c1c47c931111f623dc800900b11d65f64b9088f0a01723e42e6886722b223c480588fd2f5a563cc15500b88be0dcc8055311a00223dc47c970711f6585c37c931110f61b8c775952f25ee5864be98751285a400447c88eb2e0e23ec82888f708be0cd42b5856704125854a2f912926bd3bae7758cff262221ec87986f9188e400447c88f719065c1c47d9617154602a4c3392092bfa0824bb6942d11d62c5c9ae977f1b9a30c45d295151a323a047a28ea3259a5b4ca8c83572676488ca6487511e9a58549168ff72a9e17645958feb2db643d4b87941b2fd230ecb8f8c8b1f1a4212aa7c63f1d113a0647c80a911ee57f4bb6970711f64004988942d11d63734a8a8d19174a585cbbf8c3126ba2c5c551986727423bac67f90f30df2311c19a8c83151e617c74096d32fbe56947ab937921ea48b4b878ff728362d8cc038c3b2e3e322c8428d392a9e5d24a5194f72fe53e3669c87e12a9e3e342239742a10b32ec47c8cf311f64214a7b96dea85b21ec2e6942d2b1e47c2afec63911e13bae47b970711f65f4ca8086412fa14b3647c83352c2e4b3477594812c015f4e31c88f0a0175eb4a809670aaef55dc10481650bb2402cbe9803b2bf95f4e47d81332fa60f348bb8ebea62323f4b8388fb06e623dc22f91590c8223c4a809670a00323e49db88f7066a4932bbfc6f911f623dc22f840f2efe08dc80093112a861d449835707ae0e4ba46cd969b11ea40dc47c8639279d5c1e31c88f0a15f42bcb83513190fa176442851b38b9a60aa9e4c7d310ae21d4b734d9bac2e366cb5493c90e0a4f4a9e4d6171b365aa49e485e327a54f2697493c91b3646cc898903711f223f423b81472f8e521c104914711ea517431c94512a0254328a3d6172d5218fc77f975d228e403ca8c57c7af8e585c47c91b301524c5c80f88f4af8f5f1c47a986111f15f1eb0b92e9236623e481b9595066a44c48ab951927925f1cc099064af8f5f1cb81933f2b1944c631c88f0a62f) (q (ReplayFast.packedGroup 6 0x23cc89a92672552606471b967327a538de47788f5226a23a498688f324ce4aa4c0c87ad0a4a23f423b837323ba417422f8e3711ea23bc89a88f324ce1d749e94e37a0921ad49e9502391d6138481188f511d6138471b88671f423b02c0cd61708f2606447685d92ae623f431f911ea55323e495488fd11ea44d447d88ef11e6499c4748683261a450cc1a9716a55323a447a88ef261a23cc47d92a908ee44d436092670d061eb42928e5b23ae123cbae9852a5535c5c2478f82a3af23ec341852523ae4aa494e94c2a28723d447d86c1115e23a43d6852510be59cc72d87d3228654ac3b0934ea92f59cc79d911e9d4b2a34a2088e91d4a5b6c55c8ab7292e15f4b7f530d91de5e94478513591f223cc89a88f7261a4d9c477957111ea23bc7f7930d226a123c7c18f6311f94d9e9b388faac0709fc24792e71e72360cacc82d124f13d8e31e85d910be21f43e98f6310a93fbe4778fef0c8223ca7f7d135261a23dc47788f51fde23ec47988ed041223a434196031faa123c13f912b24e244dc86395f12a8e0e1c8ea530d91e223bc31c88f2a26b44d4479539ba4fe600a89ac8ef2f5244d2b8bd61711da217c31c91852e2e23c289ac8f711d223d4477913511ee23a447a88ef273623dc47488f511de4c3447d8e7b2cf65f4475195191b6223bc744967b11ea23e447b930d2dbe176402382092baa44a42f088e911f223ecbe88ea32a32373447486832e4e3bdc78f572791f63c7c104804706b25c9c22f88e9016602d48979549295e3d449a291dd03ae03cab6fcf1f11f623dc05996de9b6321ec88e87e327a54e6e47592710b9a219c47d863911e25f4447e8ea326d6546437f93d2a26b23b4bd288f12eba23ecbe888fd2b7e4accae0575d8bb240d434193d31c6214fca8c87012eba182489a5691ad2244ba744c8ef261a23ecb3d8e7b1d1223bc98688fb2cf63734474853b11ea23e43418359008e08249cd80b31b613a2647488f511ee5f4475195190c7e3a226d8c0851b625b42b3dc8ef1e0623c273dc8f7261a23ec22f8f2311f94c36986969b11e94c3698688f511fa42a4c29530d91de18e4478559da36652fc47e8d012b3a490422f8cf126194e6e47a88e90a7646fcc298ea32a3223e434195d50bc255242bb93d31d9a388aaa4d33d11d2576428c8ec11d9a3afcb409549270a5edc9cd501da93e5ce492290b31f96531c7768d11203a529c67851858fa644c2888c5e30e02212abe4d26b2f9146ce8029434ad6b401491a4f1d816602d493f562991fa20b4b1456df91e223fcae096e31c2a52baa4dd49b11e1398609e8e609f4323d437f8fa0a3ef32748fb96c0a12f343468790972dbe0fa40868f1c9cc339848b54f459e8a2db454688e9170655acb5a9843236548fe91f9208aacb384c959897b06e6559288fd019223d4c6e01e81112ecd43c634d869121e13c760878908af633cf4bd850bd965223b454688eb162e484485e584191da40f4c208f1ca74b365c9d25647ac8e3b12854c6f928b942f6b6693ad217960de29d8699306e3f1a722cd971c8e5ae29f0c8f108f223e479e951f011638646f78dd1225d39ae623970f2b2e39ac6f0956b30864f82a45d48b191558865518a8d11d24c8c9118c9d1916522cb109202accb3decb32548d9c12480a85eca8d11d242f4b665847b08e503a85ed337217a523472290a8a03b344481f901cac6f311cb1b920aa36742a485e54a79fa2529ac0fc4ff28cd47ce1ab91f2ad8b527c982935b2d8a49a2a20d21528814fee99893fa9d7356bc75c568d86ae5a32bb8d3732ee14566ae18d1922b14f1e9e3956aad5b23f447d8fd119e63404b568c9721fe48d4a1a981ea61b4c348d94f139e263d3a8d9cff126524fe668c8eeca95333c49a85329a00e4ca26fcd33f110237e2af2d371264551ae47e814708ee439ca3595e49d733c3c75c90f32951407668088fd1a22344c6868d0f26c2340c1ef901cb10362043aa93f8b03f52aca5f957f99e623ec47e8d011fa255faa24c0a928913c4e789981ea773531c7e55329a98e3d52b56d237193a52acc0596aca7d732749f596c0a15f3d1478990aead5b4904a5f96aca2b342cc68891591ea9542e14192c52a1555fea2d96aca2b33bb4a634f7fa48a516c7e88cfeb0c333d4c305013a9d6404a921cc47245a445ca04545ba8b6490ac30d45b1a0d602e6518cb4a46f328491b5223994232d2904d209244542ce69c90b2a00f34e480354c79a72531a78bcfab1fa63c5a7ddcfbb11f9416682c88f4ad7b4accb5e4d8b9b16602a800d00111e55fbe4b697ee9c2b361470a576baed623e2961d2c311dd46768ce88f69c03380447c4fa7880a3e9abf8ce312fe1557e138955ea6f34de447954678a7e519a852d0a511d15c2631c88f2a78f3d5c9e3529384de4a4ab16c7052c594f169e291ac9eaf3d3c7ab5707ae0e190447f5063a0c623aab83c8f92e0e23ecb0b970930c23dfc8ac957f290e123c99493b911f25c24c308f7f22b255fca43848f2652585c31f967323663bfc475931b22214ee647a8339277209c4475863d0c7e21ec37191850fc639ea888c6f90f8621ec3718e890a8a13f48888746aaff19047bf970711f611e4a80957e9cf718fc82987c311ea39ecb3d911929821d1a8d9c86723654ca6b0b863f2cd221ec80c9185265259cc75a51858c7a) (ReplayFast.packedGroup 6 0x383e59e8b3f1c1e41fa9b1cc4726c54cbe3bd877f0e7547ce8f988f89d6f414ca33548da91a51628dbcc4728b246dcb1b4dff986637fc6455363a6c658da7b9c68b1ee5593e47b85251e36593c7be508784e2421a749c47b1d255ecebd991a4b08f53b46d4573f9e8a4494b9f5793a31e4f6aa6ccb7b11e2590476194d92b7152d6475868b2969370647e8147008e448c6e09792a49342f49245205991630cc61d8c4f240a611cb7e5087ae7a421cb205201a646488c6548cab26b632743d395692dfe322c9008eb6a6c334346879361265d42be8579440aca7594c70495e4a0f723bcab888fea31f463c83d572baf3a5caa7b9c61f09b63dca75ccc471d7152d62e894b49bb754046ed575d9c26123cbae579f905a21ec3e9938e9fc323b45958fe0a17b2a8c85e8b29162e23ac54688e92f3e594c87d518d86a6092c8c6579f962e2a8c5468b29217a5e7cba05329992e40149915097a01a57dc102909701ed52a6b9c924529523bb68598eed2652384c9dc54a99a22344ca53d4a729513f869ae8fe09bb723bc6ed97a911fd42ae855934d28153d165bd8a8d162e3d3c5b68b8311e223acab597251e8a3d1c7209424a91b365c7239624af3f2a8cbcf948c9f0b23a428f857d1f0949d66f091491b2e391cb5c91e6b00f48547a796d31eae43d4b8791491bc23914900573f951a23a4b9f98069fe33d5c5c14ddb9bb623cc7f8948711de233cac992749bb723d44778ddb1d4223cc7f89487309646e471f584b91ea23bc75088f31fe2521c71f88f511f623bc75085951fe24accc25837f11fa20b4a81906d24ca58a423c88f0a37323ec95991b9256623ec1bf89a7212138fe7218e3f119e44e482e901711fa600cb15584ba56623b447a88fb11de3a844798ff1290e233c42f969b11fa612c4bc939f0c724f4c4788ec7028e3dd49cd4ddb91de23cc7f88ddb11de23ccb0b88ed1d4223ec2ca8ff111ea4acc89a837f11fa20b42ce9503305e40226edd48725a944d689a962b8c7223c2750c8f911de3fc44798ea12c560de4a4392d4ac573fc447988cf2c563fc4a438ddb22da23ec928962b1d423fc4a4388f511d223bc7c1959911fa4bdc47997dd07120e1c89783fd21624044828973728fe0d5c7fe5737ae6e23f495286f727a556667f894872c56376cb1588f511de3fc4a4388f31d4245b44748f8324a223b41c48387225e566475188fd0dc642c44228faeab330ff475057ddac563a847f8948722da376c7f888fb290e23d447488ef2b2a5f741c48ff11dee521c93696d12b320b6cbdd5251ac563fc4a438ddb1d423fc4a43827f07120e1caf8516da2da4944a0b8ff12c5611e475094871ed2360c7d183872a3e4b9c1ab912f1bee3c9c12b8fcf1c3e0b4416a921724f1387e8d88e1f1c0e3c02928c8f31fe258ac7509487119e3e0aa0bc8e911ea23bc47d88f32c2e23b4b1584791d423fc4a43827f282e494493888fd2c06232c44c8895118e5ddca27951eac0723bc4798ff11d4258ac13f847920da3da49599603290e4944b5f88f4aeef5ddc4745271a90e233c7c1562b91e258ac4774ea191e63fc4a4388cf1d42564c93852dfa5be2c5a938cea111e63fc4467948711f649c495987d325d949c647a88ef1fe223cc75088e911f649c44d388cf290e5a6cb81909111fa4cfc476814704123c44020939b0c72461aabcc8fb10be23a434196670c7a561c28c95792bb144d647d89a7119e521cb0b8ddb11da4acc84852758c7223c2750c8f311de18e447856bf91f623a434188f70a4a1eb4b5f912d2caa593475050fbab7243eca2c53c7b00e449487d8b17278d3fc67f888f30c8223ba7f8c8f911e623bc47a88e91fe249d424791352e6e42a4bd288fb11e2447c47e97d127fa23da88fc5d92e6e18fc88f53fd8f5a14941b997d12ce2417431e93d31eca4ff289ac8e911ea23bc89a88f31fe249d424788ed0df24fd4781969311d223d447788f324ea23b478c8ff1306a23bc47988ed0c724b62b49c8f72fa223f475186e310f65a4c7d7933b1f9223ac6e695c10f06385495994af2dde214c7648eff0e224482c1ac8fd2ce64f4a781c8ef1e0623c278cc6830a7e178ca8c92991f8d4fd647a927511da23cc24788fb2d3623f49fa92d8a54b5cdc95287d727a54a9644186e3298a4a9494d8ec5289a1dec78c5275a4ea23cc9fa983511e149d647988ef24ea564c31c88f0a4eb23a4479913511ea1be468c8ff111de43cc6238c31151a485447d8cf12b2a42a4b4d885f24e240144768b2b11fa34049ae8f132a2e11d4b6992b316c648249a5927522222db49138b17245a484465d901523c6565c7878ba52fd230eca1e92292d6a52acace88fb11ea1eb497591d6ab3b320c64591b32b3a52fc6868d0f203a0f7441c926b26e63814adc92a12d993fc647988f5226a43cc62388ef18622a3490a88e92c2e23b459494412e6e5b4c9048ff12c7a1234245848f1e2e55945d28d19215223ac58b8f4d0bb25e94908922d2eaa23c45bd8fb3154611e4ae092e701165c3c1ab8ea511ee3204834941b17063fdcbe58df3287a322c811863f223d408e65d96acac7b3fc447788f32b2618e44784ff191de23ccb0b88f511da23ec854848f1fe258f447e534b96c64d2ab1ec5d92c7944d6477957111ea44d447788f324ce23a434187ad204623e447a88ef261a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fdc91b52359e1e48d287ad60f24693d5e7ab90f4adb75b6c87a560bac16567ab1bd60b19195bf6b7e8c8ca16f42dcb1b50afa15e4f1a7a4cf4911d142f685e88ecadf75bec6ed511fa23e23ca9f0c69527c148ae91594cea7db4fb4bd94f199e3223ca9cdd39b11fd362e6c28d8aafe338d4bf850afa15e411a912d2252485536e47c835929b561d647798750c8223cac21d1b71cc6610c87c553d91f24f6cbd5587591f261d4478953d1dae41ec47e8e211bb561d6b9088eea90f461c9cd4e219c4247cc13c911b01664e6aa9ec8f91dae23bcbd288f111fa54f483d848f290e61d444088ef11e61764b8287030e0a5962a9ec8fb2a025f42c3ac8f911da61d4477863911e561d647e88f120f623a476b987511de54f447d95012fa154f624788f30b9a521ca9e90e10fba3f8c31f93d32ef2414c94c9466b0eb3b5c47e987511e260fc47c88eb1d2a57545d28a8d242a23b45958f132da64d7458b92112db643d4b87987523ce41ec477986329ae23f447898531d72311c0a3820908ee461c5bd8ed711e634046ed848f066239dc68c927f16c63f8465d96b511da178cb0b96a930995ad664191ad2d6a5fac9ff933f1bf247ec7dd843f2f0a5c52c1fc8fb2a025f429ffc8f30c7e5c6274ac8f911da23acc3a907b11de23f48c388f31bb6123c73b927f11fa23c40a3820908ee521c74a95010c7e4ffca869053307d5fae6418ba511e630cc61d97eb191646cca5f8f3129525f249b092411dda3444ae18cf108be08dc20797d12843508488d9472b0eb23bc31c88f2ac5f23dc457962eac8f591c47b4ed791de3b5c31c88f2a0735e7487c4ed791e623bc47c907b11e23b5c81c94872c2e23b4247987519763b5c64b8c8111fa23c4474907b2072521cab98a8d2c2e510490a8ba530d22ca49fd970f24863fdc476848f16c61764baa8b6d15465cfc6ce92371a32311c47b8cf329561904924957f1f5637fca5f9653281d61d6a2e87030e0a596281cd07b11fa376c81c81c711f261d4b6e503991f241ec47e84771bb6547c127903907065b7281cc8fd2f16545a76bd5011dad60feb82983f207251aa76bced725b223f276bd50111de3b5c9e2978b11f6564c47853c5a78a3e9447788e911ee5aa476b88ed11021764292868320f623f447884771bb618f431f984d20a658b4ae484ff28ba2334464867529d239e47778f7b28666204868838107065b72868c8f7115e23c4868987928ae42029e2ced711fa23c483d88ef06fe11dca774ed799023e945469441242a41ec47488f711f22e94c348b2927f65c3c9218ff711da176447794872eaa2a8c2478d191976311c5bd8ddb1dae5e2c5b18b6d2e7e4f1492496ad1e2e48126ffcc4716f6320447b96ad16c637fa924ca8d28822ca49fd970f19024f144768b7b11e223dcb568b6324913b5e47c848f290e5aa4a2e870530993e9647c88e91f4a23ac344907b11fa23c423b8ddb04e20d6476b8423028e0824c28804730b2557c82f8da711de45aca8088fd11d241ec7d28ddb04e20d644788ed7028e23ac211804720be23dc6d388ef1ee623ec1b990e708ee0824a1990e31ed63b3c47b90d10a4a23ac3448f1b2716219cbc591dd25860e447bd98469e373b3c47b852511d61a2478d964f1ef659949c291a525a25e2c6d4838f23b945ae8b58e6111f60dcc9798de521ce071c1e4912f1f6e37040dc94dc9ee723dc29288eb0d1223c443094b52a023dccb308f7b27a63c747de4da79f4a23ac76b88f111fa108c023905f1bb6557c83d820906b223a434488ef1b4e23dcab8950120f623ac86288e91f8a521c47e88f1028e108c6ed827108ee543431f912311d62184a5a916720ca18047e1512391f60dcc873967122460e441c78fab238e0c4c6d44da79cc223eca808de591fa41ec21188f106e6439c1e4814708ee4bcca3e8209008e45acc2c8ddb04e223a4a19950d21c637947b08da7266a537483192ac9cc323c40a3916b11d611dc43085972a02459ca868e611e153b5e76b88fd20f623bc6ed827128753b5e5468fa5162a3d3c47588ed224a2ca49088b7b2db62e0c1ac8ddb04e241ec47e88f108ee23a4a43848f174a3f146f98ed711da23a47d288eb0d1223dc43094e3213e3dec4778525296a4f4c3ae8fbc9daf23ec47783732ae23b5c29f8ef72a4a5fe4a80971aaff323dcbfc8f6511d223dc477852520f6521c47590a520924f4c7458e8d255d3b5e76b88ec9f7b1ae4c3c4f1d91f2434478e8fbc9f4b23e483d88fd1f4a23bc6ed8271287748c405980b524fe4b527d2d07b1bb63e94a1d8e7711f13e9647c8fa5151a5104594907b290e23c447e985311ee11dc6ed88e9091e09c41ac8ba5306e2a8c70488fb11de0dcc2928b6316da5cfc76b853f2eea54048ee905d011655348d74d9d951a510459493fb2e1e2dec4788d9d229230f46198fab217946be47b97f91eca53b276bc8e911ee32ec6408a8d28822ca49fd8ba52e1e4854c3494d71fee23c447e88fb16c623bc83d83730bb2346423b8b7b2a025de431e863f23ba435c829905d1fae61b4619914918765ab46458ed7217a51a48dd88652cb23d9486991aeb0db376c47487ad30d95cfe5bd8b832e7e23c2704c8f111fa614c83d848f290e23dc477945d2d521c14b2c58378bb260da83fc5d90d2219fc7e34fa58c8223ba6fdcdfb1f49) (ReplayFast.packedGroup 6 0x461c83c96712a1a4f6c1ca946521d541e647898751bb6051c1b99079213608b41d6917aae6761d480286e310f65cccb1a870509fe1e0c39d563591ee4014b99875d27a623cab99c8f111f237d4b999646acb70d5c86c56e5ac8e401447998751dc21764371887b11ee23a43418ddb0fa618f4b72965b1c621c14b1695c909fe52d4b1a8ef127923fe439d9333119253ec3de94df0f26434c2ce9188ac8f401447998751dc21764371887b11ee23a429286831bb623ec3e988af0c7a5b94b2d8e310e0a58b4ae484ff296a58d4778873b26665cc446487bd29be16549ca9080a9bf23a447b88af29be565447898750dc614946ed96471ef653acc3c93ed25a21fe4401911b22fe470c851813b21026204a194df5b0ea4014371887b11e223cc47b88e90a4a1a0c47685d91dc237d429f87052c5a572427f96450e761ef4bce8e1320fe5474a808ea92cfe1e0c04584790f1a1df474e919f291258c42a7953723a2420473e91a8af3b37d438288ed200a61d443d86e309fe1cec3c188f12e664014c3a887b1bea1c1437188ed09fe1cec3de8e311c6623cc2ec88f711f658d49e488c92f3a1674a5d91cf1d7a5e7abcecc81200a23dc87f8b2924322a3490a94411f662e94b8792251bea1c1447488ed11e6607c475926718662c5c9088c472b2e49d4c3f8cbb19e252ac2ec987511f655f445794df0fa659a4551903926ca376c43d97310a7e5914bdb95c92c5a1b8c5bd88f10c82149447c86832c8e3deca75987927da4b443fc8803223645fc8e190a32f3a4f44a1a94bf22b233fc09f9805286539165bd96c11c8a4f42b99c8f30c825404ac956e591d25aa431e8fe29beb23b46fa94b991e61764c3a8e132fce18f431f96178fc6435a6fac8f3200a23c4320965b11f65404ac9565b91ee5aa49e956c5a86a49acb624f77ad524a74760508391ee22bc841538f91e21b8c9c7944d1dde3ddc9cd57cfae0a5bbcbe7965aa90f23c4a438ea2ac1f23dcc3a88e911f6583c4578df4a00b23cc80288f911e6585c47685d930ea21f447486831bb652e4b72835304e25ccc70995712f4a4a14b828fed2dde2134baa948511e21f8c47d84791fc648340458fc72a3a54041229489285660b47ef8dd311ee3b0c292986d007a47e4bb357339bb623e4b72827129722e9465d88f32c2e23b42ec987510fa2a34a208b29192e23a434192152e4253c4bfb9733246223c45bd8fb330d223dc64093b32f1611e49c8970f0a4a593446688c92ae63ce490695f1016a33fc946928b1bde4acc1be93e1212a039c06f88fb19e255e4c2088eb162e2a8c55b8c332072502490050058c8223fab72d4b911e6585c47685d930ea21f4bd496e5200a384cbd297052dde23c447d95012b814016b72900511e6585c47694b92f52311c5d288f919762a3490a94412da648242ec987510fa2ca464b8ddb2e424d2c4788b7b2e1e11e49128b6306ae512c04597ab2ed647cc13c911b24365d44946981d20d65a6484a8dd1070623ec6788aa305ae30cc4758b171e8a037c67f8c832b2e2adc9c156e591d223ccb0b88ed29725ea46238ba511f232ec2ec987510fa2a34a208b29192e1a0c90a8ddb11ee3204b728e132f4a4a14b829755290a447c4788b7b1f6661a43f188fb19e62a8c61984792e1e3f8c5b1835701165024acb8fc72a025474b2c92fd20d25224a15982d303e374ca0a8b171e8a42f4ab78e6b2c4255b4787923cadcb5ea4b9088f12dca5404ac956e591e6585cc3a88ed10fa1764b9088f108f2022c6ed88f906ae4364c0e8aa32972547cbd48cbb11f633c4b72903f309e30cca778ba511e6585c4768b29192e61d406f8ab725aa52347a754efa9de37be478808b1bde374490d581d91da61d4b67950130394e46c3a92852a024e42729c8e911ee149431e8fe31ca658baa5cc8f30e061c149e94f9da95e3e74a5c548d875e33fac21cb7b11e2376c546984311d13d765bd8f5d291a445aa9ad1b72a6a4d8ab2ec80710ae59729fcc29d2bfd596eb2d88faa0732ca45469211288223b48f3933716522a34908944111da2dec474972523ce40e47f853e3af5e4f8ab52c37b2d49583e47d87d32b7954fea5f8f7ea1eb43d4a9f960ea7a3376c546948b27a25b02b62d4bf293e3dfaab6cc812916327491194bf1efe55b472196c49eff61847bf90b327f23f2aa45cc4729155bceb79973d2c225902ab6cc8111ee527cab696c5988e5b12a8bd27f2a2d4fe6a63923727f23f4467f9350afef5fdc47c56358fa6435c82996351e75456647d8cf1207e4562bfbc2712fed480678a93829e9f2a3490a8b171e9e5b4c9048f572e1e489462388eb1902565c9009807297e3fdc7989158a4032c5c54692151e9e5b4c7ab970f188e565c4758c81300e23dc9008ddaae5746dcb959674afdb365c72397ecaa672204a995383a706601ca559323297e570c92290b31eaa531c91b93f928a64d44a2c949f2f5e4f8c64e51179eba445cb0556fdadfa445cb1b54a79eba5b04b9c91b3200d5ce6802987ea2b349048ac5007a95652fc80357c9a97e5f24b9c924521663f2ca639237294e4fe2803d5c328b6401c91b93b8aebb5d744794d859b0a3624b964f13a42a3c4ca204f8fa5c6619c7c753f99a264fe2803cd11200d48de68893f8b0d730f4c3550b39a3242ca787cf0f246d583eb0792369fef)) (q (ReplayFast.packedGroup 6 0x5daca3b827922365f3cb9888c92cb613fca348f4129020d843de90d9016644bcb57939b11f61f4c45793c92afa3fa4c3a8f3d0d223af4821938e9fd347647f49265116a61246e493e51b9e18ac8b04fe9a89a3fa43fd8e872101596e6ed88f92f5609e4a3b978b2cb661d47a193d2acb723ecb5780b32cb537d647986391be95d5e47c80b321b1410ec3a88e920865d5c7f44df591e623dc47c88e91bb637d4b99853f2c9a57ccb528e22abe723ccb9985e32be6384c7188e3330ea23ec43d9562ac9b23a447997330a7e23b4b268cbb174a376c6fa91052e6623ccaf98e130bc623a4341853f11f23f1c476907f2eaa2a8c8258a8d242a48fc47b926718663d34a208fb32e1e502434d835911e25404763827116f64014c3a864121fe3204a5a987f214a23ccb9985e32be6384c47698751c6238cc3e990d6a14b33cca5590a529d61ea43d895252de6587405984792c462d8c86d92fd19fe55ac92090b31f96531c91b95c3297e50d496f96c0a14b320480288f721fe2a3490a923f11e6499c6198f4d28823eccb8794091bb64414474853f154652d4c3f94ab081e23b479e88f12a022dec3208525214a44b47718b172f6e40e48648b63217a5ebcb609435297e3dfca4f926b2cea022c23c942b2636456c6e98ec32b023714a4a82f0ac9b51a4475504b91e623b4c3a85e31c6238cc47d87d321ad57ce4798ddb1bea23c432095f320954b7ebd79469217952d6546921528823eccb8788ed11d2452481c9469162d57ce47c82712d4a57ca825d04b11f237d41ac88f311ee5ccc93388e90a7e376c13888f1200a149434188fb115e52d496f8209008e59344e18f492c02564426893b325a21afc89695ff1d8a61d447d87d311d214946ed8e431da63d84ade4ec591e223cc47486831d8a3e14a11564d9bea4b7c02388f104125ccc47488fb296a23dc82588f906b223cc933853f1bb609c4802964d29d65fdab26c8f711f622bc47485250d06376c896964d1efa4e5caff960f1da63d867b0938d2c194b7e47b8ddb1bea4b7ca7597f6a5bf2e94546921528823eccb87987511da21f447b88f311d25ccc29f904b154623eca5a92df165222bc3e98cf111f237d41ac92671866178c7638ddb04e244145bd88f1200a190487f8525190232ec34190a51dc6593458b8e4d1c9240e4b98884927924524464987f2956467c4e190832b224b44b0682bd2e265ae4a2c97af2d8250d4a5f915919fe3c749c3928aa33f23b447b8f7d233e434ca5d504b91e623c482586412a02564a825d00511e623e46fa88e92e6614fc6ed827111ee412ca759600a09723dc82589c311ee23ec45798750fa658e447485250d0644b4b2692d72656420c82d85752b7a4a6c9ca921f27c9412ec3a88fb0fa658e447488f70a4a1a0c896964d25ae4cac82585752b7a1e4c9f2573391e618f447c8df511e223cc47497330a763bdc94e804722954a76479929d27a661d43f18e391c2623b42ec90d6ae6723dc47988f91bea4f4c7668e2330ea23cc94e93d30fc638e470988ed0bb2435a711c04706b2376c13888f111d25b8c7118f37225e15dca92912ca53b4a7447c8df51bb609c447888f30c825ccc76695f2a47f2d8c91f5733a7a623ca96fca8d242a51047d9970f30d2535ca04903925be30ca94ec8f3253a23e4b9988f711f637d41ac8ddb04e240147b291312cb223a447d88ed11ee22bc6ed88f91bea09c42928ecd0d7242d4b719680acb33b0431f88f2a26323cc70998750fa640146ed88e90bb24a14898885710ba596477b95251ca5596647b85250d0659647e386b921a661e2b99c8f3253a23dc8028f652e6623a447d88f7115e376c6fa852511f21ae485a97f6ae673b0431f88f29beb2dec478900511e661d447b864121fe32045d28cbb11d21a0c5469215188e21ec6fa973316563c4c90c8fb32e1e4894b2385e30a7e499cb34870518662a8cc308e131f8e5c14a80929911f633cca3388eb162e4d7490891e7235a4d94c3f93d1295650d4a5f8f7f293e49ac23c968916c6610ac30c8f311e21904c3095012b256186c3a90052c8e59a455188f311ee499c61987050bc65ccc5959219151a48547898fb3174a5c3c9128df510f6311c5bd88f10c8243fc6408cbb1bb623a447d8cf1207e52d4c27935d162e48448f391ad26ca61fc9e894ab286a52fca2d90b31eaa531c5b1923730c2527c9358e632b62610ab23c8f32c8e384c6fa987511e2401447c8ddb11d25b9431e863f27a6406476694f911d639dc6e68ebf230e3a8c764c8f108f21b8c43d8ec90392406482992db0f161ceab72c8f3200a23dc47d96a927a5435633d86790c7a4352b23d64711e223cc32095012b25591e479900511ee23ecb5493d2ae6761d480286e310f65cccb23870509fe1e0c39d564791ee4014b99875d27a623cab99c8e911e61764b998e132eaa61d488f88f9200a3b844788df504121b8c43d88f70c8214943418ddb2c8e5b94a868e331c6238d429f87052c5a572427f981f24564b1c83f8fc72a021cec7eb96ef1d5223acbdb860506c21ef4ae8967f1d3a3cb4721907927da61d4371887b11d223dc2928683265e470473f8e8521014fb69f6910729da0c6c9ed92d12bba0214b6894651b7603da796c8f71ef63df488387b11e5a4964819550da9725cca83cc8f12ba208246ed8477028e) (q (ReplayFast.packedGroup 6 0xdcc816902f25a248827fbcc9d19e623ec7fb980b295654fa75dcb7b11e22ca44758b151d763fac8e45223992e320447b9323244647dc9b8525f95464e8492f53eb990245249f58ff7200d4fae640914926ca320447b932324464fac81e5441a8822ca4476940f1fe143ee59488ed2f6243ea7f8cff1275a5acabd8d3a12c75429e85397b128315fb6b6097ed27c53aee9718b2911da23ac58a91251fd65aca937d43524de602abb8cd0d1a1e0fac41a9770ac4b48b4a048d971c8e589475d5305993a4c12903d32324464d6cb1f8c9d282a481a982cb2911da2c5c98288ea9bb723bc4798ddb0c8223fa8dbd48b2d82365c7239770aa6b30cca9a4ed596f623c476a91b72df9523e5b18b7b25fa311c47888ef2e4a4d94a47574dad825d34a45548fad82523ca498e47204a522cb6093a52b71481eb6092072d854c16a4f9305195232ac9ad92690f4e5bfc85b4df39f1e4cc26edc8f311de376cb9088f9091e09dc6f9838707125c426f9c8f92e42123c96a5273a4e637cab90c8ef11e65c8432088feae435c84bc588f311d214f4c3a853f203221ec86a578baf165eac479918d11d617344748e132ef24a6447988e90c7e18f42e68eb72fcd46368c688f32f565e2c47888f91bea376c19888e91b9a40141388e012d02361478c96909b0b376c6c2823704e20cc4207829f22a940168c68ddb081e37d422f97ab2f1623c447c900511d223cc341987510f639dcbac85e329e23b1caaa8ea324ee61b437c96e72676406438c871f24c149de479978b11d223e46fa88f1231a376c20794f11cee5eac76395551d465d642f185e130ea373480292771d924f6a93bcddb1cee103c22f88f1066223a493b97b71eca60f4a398443088a52bc09d8f749ecb178c2f098751eca3b8c3b3912127a53b1e32088f2a9e323e46fa88f12f165eac8c6975911e6178c104987510f6373480288e90d06376c3e986412d3653c47518ec728ee0c6c88d93db29025b9c04296d10f821ef442e88012a1e3e6cb2e4ec791e6401447c8df52f164634bd58ec711e25d642f198751c261904b4d94f119fe4d74c3a88e90d06190443d8ddb081e08dc19887c32cd25404be88ea32f9a3c229aecaa3188e2a345958f13174a4d742e68b172422479c6199365242a3eccb87923f244a376c2078b7b19765ce447985e3200a5aa49e95739990651cc8d6973927a256c48d994bf16c648ec73197c8a9e3376c207845f046e23c4be8837329e25082bacd87510f637346ed840f08be08dc4798e130662401447497792a025d64bf3863d0c7e4a6495987d32a321c14ad18dd91e8249dcaee831b2f253c2678494731da65e0482d55559bb608dcc3a97d106e6555488d928725155f9e4798e1330ea5d643f197e6a31b23e4bd588f31c265e2c6fa900511d261d46ed88fb231a14fc29e8ef71c025d6c4758e772f6a178477f8ecd2dc6461c75f8ea31d915ed66fa88f3231a376cc3a88fb2f56384c47c87d306625cbcbda518db0ea23ccbd58e1311f64634c3a88f32f56384c47d978b1bea49fc79b88f31b161764bc588f124fe614c67f8df51bb6380402380e12bae2e94546921511e617642e692811f665c3cbd58e1330c65e2c9ae8b2b162e48448f394d71bb623e48829875200a23ec32087d3207e33c45bd88f11bea32ec43d9703217630cc8438c831e2a529cbd795b916c63f8279bcf3710f642fa79bc8f91bb6011c79b9689088a4a4a8c6d75b11d5575e16080312bad5a26023827111e20cc404584792d123cdc8c6822b22a5362ec3a88f32f56384c47d87d32eb142ee2f185e10c7e42eabacc87b2eb149febc5987511e623a480297ab1c2623ec3e98df511f2376c43d8e772eb217842f196e3230e3a8c7648ebf1d9a4f4a8c3c8f10116461c93f8d8b30ed53c6b5493d2aeb35d6442457abaf5637d4a788ddab0db23a4341986d2df542fec3a87d311d223cc3418ddb217e4474386914124c25c62bd5cddb11e223e46fa97ab223609e4a3b9875200a1b8c43d978b11d223cc32094870e760d84bab96e32a7959a6c3a96690c7e3ddabc5c8ed2f1623ac7e188f330ea23a4a5c87e50fc63f8ca349790a97323cc7099875250a1c14a5c4fc39bea23cc476978b11d63f0c47d88f111f2376cbd5911b2f52564a7e1d87510fa23e46ed87d31f8660ecbcb578b91e623b42ec88f111f237d46ed833111d21a0cbc5827129b638041ac8e131dee02cc05a97552a3a556c47988ed0bb2376c6fa978b29b6384c31f863d30ea1f4c86b555b91f608dc22f840f295e3764aad92832d2244bc7ce852524ce415cafc93f92d415e2e47988ed30ea21f4474978b0a7e14f480c90d4af1723b447888f91bea376cbc58ec72f565dac13c9751200a61d437188ed1bb637d447988f91d8e5eaca3b95f515465f3c64188f122365e2c5469215247e51047d98ba52e1e489462385d910fa2ca465d87d32cce613cabe8c33162e565c81c921124ea4d94b9c8e45236652fc91d91592fa23efc3fe944caea35d4447d51599bb623e4bd582792ed661d48ac8cff30620e0cb6e4ec791e61764c3a887d1bb60cc480288e91c2652e4a80911f1d8e572438284ff1e825c147f696ef11f6432c11b9277026604c48bf82750636463c75f57cf91d21494476978b11e64014c3a8ee10dc6176443e88f111f237d43418ddb2f56) (ReplayFast.packedGroup 6 0x5e34b384f23af1a3c8a8bcd78d22f15706bc695c0ab275e34ac94ff59fea23fa7e9cfd311fd4776bc691dcaf1323ec47e84772f120f2cba751df81fe04048ef578d91de1904479526ba4d65e32716ce2d1c56605a980d301209d367e79e86991b3d4ca699492229e6b5c1c47752558c9623fab83cddb2e0e23caba7c41505724d4c7fe974f083e041408188fb24aa3cd49178dfa9ebf23cc7af863911e13d7e47a88f906723d7c13895a89ebf3d7c479970711da3bdc47a88f9067258047c997792eca562abbcc8f30d321764bbc967d0a86585ab00c8f511f20ce4b00976524995806b0088f32e0e2a8c97188f9015223d47ac8f5f1dee3e0447f8c4711da21f42ec833930e230cc5948ba52ef2399479e93fb2e1e5024acb95a728ee446cad9972f26d63fb4a2e96ef0fc623ec67992131dbe04c48658c812c8a2c5c93a90db11e65c1c4768f5f2c02569ca3b8ef70bb24dac47c88f52e5e1f8c9099645162e21f47f696ef28ba3e0447f95b311f604c48658c811dbe2a8c97180a918662ca486c8c3306b6462a86cd0d9091a462a86dd0db21fe022c23c8357285604dc73350db9e7a23e405488ff197623ccb8388ed2b16022c23c835721b65d7c246909719fe3f2ab22c8f30bb217c4b229790a4273bdc47c88f511e65c1c47685d92b4e5cbc3f1960111d6484cbc89469151d569e47c88f50672569ab00c8f911ea0ce4b0097652499580647c88f51eb23d7c77b8f8111fe5804ad98ecb28ee23ccb838b29154637cc97193a1188e23b443e85d9197661c46198ba52e5e3fb4a2e96ef0fc623ec6798fe3151e5ca4909813121963204c3f8ca919564d6c87f87a10f4e325c73995692c7e5b6c9168b6326e65c3c857959726ca452487a94ab2ada56e4b1d970916f561fe47a8ef72c0251dc479970711da3d7c2ec887d1fda5bbca2e8f8111fe23e4ad988fb1d965cbc3f18fe3151e484c09890cb190233cc5948aa31be64b8c9d08c47197661c46198ba530fe23d477b960128ee23ccb8388ed1ebe176443e8fed2dde51747ac8f8111fe23e4ad988fb1d965cbc3f18fe3151e484c09890cb19023b7c594972919e64dac88d8aa31be64b8c0548c47067232ecc388c33174a4494b8496db23ce2decb8796251e2a4d948db9149286a43d4a5f923d1efe527c935958b011611e41ab848d23ba2d8c82e977111f604c401981452aae433ca19577199fe3f2c84b9771260561fe58b8f572e1e5024acb927530fe52ac5b196c1286a52fc7bf949f24d65cac31c8b7aa42723ccb838b292e5251dc7af88ed28ba33cc77b887d0bb25bbc47a88f91eb23e0447f911b154637cc97193a1188e32ecc388c33174a23ac58a91252e12484c8dd8f5723ce2decb8796251e2a4d9492f8f5d21ea52ac7ef8ca919561e843d395289fbf2ca46f98b151eae5c3c6198f1511d6311c9b28f5d16f623b48928cf311f623fc23c8fdf16c6320476a95352d89580647c88f50672569a7c0c8f32e0e23b42ec88f90672233c3f0972f2b4d3bde4798ef70c8223fa77bc8fd11e623d447c83391dee5d944678f812c013bde77b88fd08ee23ccb8388ed0bb223e447a97791d66446c86d95b29d6723e447a83392b4d3bde47a8ef72eca3aca7c0d11b2b660e0c7c04ef791e65c1c77b85450a8623b47af85d911ea18f49e995c50ad2435c82998269def23cc77b88fd08ee3404b8388ed1ebe176447a88f9067232ec7ac987118662ca45d28aa32b8a4b8c6f98c471102391c019908128ee446cad9827904ea0e0c0a28ebb30624774bb2848b091a0c5482e8fd728ba4e3447d8cf31fa2579cbe8955702625c3c5b18c81219e5024acb9433162e3fac93a918b1f964d6c87f9415192e3a9c939808b27d63b4c9a48e78a10323d447c83392b4d3f2ec3f9435295652fc92095c3216648dc7e5518b9fd62e94bd2948ea4eb3fac5d29274a86723cc77b97070d025c242f585ef02de50cc8c590810ce607b4b3591d89d7719044795275af4a49d2723cf5f11e65c1c47688f52b8a311c5948aa31be64b8c68088fd197623e47ac987118662e944758b15224a3facb6d970f2812565c723976509161234b848b7b1d764d9477994772236517447d8cf31fa25734be88b6319025b348d6974d21ea52ac92090b31eaa531c91b95c3297e50d487f8f529de723d447c83392b4d573632088f29c8f23e419c924c9ebf23d447c83391ebd54a687895289f97531c7aacf552eca3f2a8dbcb63236d5b067f590af26ca5b026cbc8f32e0e2ca4b9493a1154623b45d28b63215d5b06b6097ed1b2e391ab95cc47186623d44799707165223b45d290fb2e55391e72395cc9d4f022c479970711da3cf4753942a9eb323d447b83431eb25d949264f5991e65c1c4768f59110623d447b83431de6176447c980b11fe5e8411b918520b251dc96850599fda5bbc82c95c0a30b23ccb8388ed230a5174a3b914eaf4323dc77988f32e0e23b447a834311f65174a3b95a6b01723e4479970711da176447a87e12e5e602a779c8f711ea0d0c7af4f5991ea3d64bb28ef29eb323f447a88f71eb223fcbd097d111f2446c96857a191e65c1c47697a111ea23dc1a188fb28ba51dcb9157a19eb223fc47a97a111ed602e47a83432b4d4b4647b88f506865c8a874d10b21d14d268288501269159ae828966aaebf022cbaf502f91f6)))) (q (q (ReplayFast.packedGroup 6 0x21645519449212e2a3cb8790ab21f6502478a914927c65ebc93790f5297e48f47bf945b29ce42cc91b95c319fe55cc40b8e932a9a3b848538e0f205a4f9c7cc4e0fa23e2a3c7af8e191652606c81a8b7b10fa5e3482e8457233a383ca4b920b09fe2e4483a907d1cbd5a6e2ec97212d3623d447c83392e465c8447c83390fa65cbcbb2924c9c335c1c4774e5f8df21ef43a35065ae0e23bac0dc8f330363d7c47755bfae424dfcbb295bf11e540d6479863911dd46fe47985d9237e15142a18f5f2f1a23ec81a88af20ca397cb3e558991da4476b8388ee9f5317647d4502ba0564474ac490b911e54476b83902b2eca23cc4768f5f11021be42ec911d1c321a64b3c94bd0a86151473a8ec11d1e15a49c44e199c322d8c7af970711da1be488093571c5a23dc87f8cbb174a40ac78b8b171bb64e84a088a8f16523c4c9988aa31eae5c3c8798c472eca4de4916921111e61764440884d215223ac64090af235a56ac479902b2eca5c1c4768f5f215233cc65d90f31c5a23dc88090ff19022e9478b8b171bb64e84a088a8f16523c4c9988aa31eae5c3c90888eb215e46b46239379245a56bc91a94ab0df21764440884d11f659ccbfd948b1ebe23ccb8388ed2056376c9d08aa328222a3c78b8b1711d62e9487d863916f5522ea45926f297e3dfca738e050e3a1c8c39395c91f9a4c1c760877d0a3a469aad5c8fd1a0256aca4596c1240630c4bcc93370e461c9c7e68ffea20340ac47c848d091632ec5d28f5f2e0e23b478b8b171bb64e84a088a8f165238b4789933115463d5cb8790f3188e5d949bc922d242223cc44090a919e623ec47586f91902325c1ab910111fa33fca2092e7011611e4b748b6320d238a4a6290af2f9656bc8d692031e1e5b0ca4594ab265232747fb94bf293e570cb0f900d248151065b19440a203440423a88f906ae325c815848d0916376c0548cbb174a3d7cb8388ed1e2e2c5c9d09411151e2ca471688f71e264cc45518f572e1e43cc623976526f248b437c88f30bb222044268859215223ac89f8c8125ce389ca8f8b632f96365c7dc9203235a5314a458c9d1fee40f4a4f510196c65106479902b2eca5c1c4768f5f215233cc65d8c971c5a32045d28f17162e376c9d09411151e2ca447b8f1326622a8c7ab970f16f2510447891012ad646b48798c4726f248b4ad78f0f295623ecbd892072b7252fca4593051efd50467af86f920565d94479970711da1764440884d10b23c5c58b9411215233cc47d88eb1c5a23dc89f8f1319022e948798b291bb6311cbd4911f2f4a5d5447c8cbb11fa34044788b7b30d24fec55180a91fa211dc916970f1fd62d8c97e97252b5e46b49918e2d19022e94b838b2911ee40ac78988ed2eca5e949fd970f1ebe3c5c58b88f30bb25d545518feb11d62dec85488fb223e23f447c88812f5223c45b192fd2e4a46b462390f3282261a49168ddb01523404246848b19761eb42928fa70df25bbc42690ff2b56523c61897990e464cec82883571f9a3ff4817922123bd4c8e64b951f06ae3c3c7dc94ab298a4904ae194bf264640f681e937121e20404ada4f13aeca5c1c59488ed1e263e3c5478aa31f8a4002ad5c8fb19e63f447e5502ba0564acc96a502b91e63d7c815970711da176484888fb2a02564c31c88f09c3342e4479502ba05623e46ed80a91c320a14a3b95ab1ebe38b447b965f11e65c1c4768d83258a220c37194c51ef6390c9c9859d2d7a4712962d02b11fa0dfc96a4f7bae0e23b4a3b8f5f11061b8ca6288f91c5a23dc7bd92c52fde542c47d8f9b2ca94b16479863911e13f363c287831f99360e8158e2d11e6360c31c88f09b0723e46ed80a91c320a14ad583571ebe23dcb2f924d2fde11e46c192c52a16512c8e288fb24da5d2c7d197fd26423e6c06780cb25660fec1f886c12caa23f477d8dd6ab6b23ccb8388ed11021764a9995b51cf140ae81588f29c5b38b485c88f2ab435d941fc96ee9c5b23cc7af970711da38b444085d92b4223f4b4b8f552eca42a447d845f298e23c4a809670a98f18e44794f5591f2376c19a924cad932e945b190faab4323cc31c8f5f2e0e23b471695a111e65a6c47d956511e25404ae055a1ab42376a716c8f9091e56846ed5325ae0e23b47af8881264946c647c970711da3d7c2478f16af1b23e4bc688ed2e0e23babc6d72101525e3447b9721066a0d5c8d8578d91e65e34716976521515e3647988ef2f1a18e4478578daf1a23ec71696c911ee23cc477970711da5594a8095c111f55b2647b96c92e415e3647790b911e538b67af88ee9c4f022c1ab9068a1f75c1c87d8dda9c5338a47138e2ca23f447c7af550b9b06542c6ed553391da1764a99513f8f5644fa96ad2d511e54de69bc8ddaa16742ccbc650afa15e23ba8efd1df1bb54b7696e88f8a7a74f4c47755dfabbe3d7a7ffcfff1ebd5d76bae8f5ea33b46747af5655acaa3d7abd4d7a911fd41f683e8f5e9df73bec7af5595ab2a3d7a9bbd3771ebd5fc6bf88f5e9dbf3b7c6ed5241a48242cc91b978daf1a3d5277ccb6311de5c1c5948ef89ebf3d7c6ed578daf1a531a7e5d78d1f953fdebc68ff6aa2f5e34a8b50b3af1a42ca7bfd78d1efd606ec0d88feafdf5e34bf7574baf1a5d2a6c1d78d1b053e8ebc68fa2a38b5e348e2576faede23fabe8d78d2fa13bd677a88feace3) (ReplayFast.packedGroup 5 0x370cbb288f91fa60ce49264fd391de3f4c6e188f921223eacbe888fd11d65d9492a837310ce5c84768978d2e0e40ac476835926ee577c35d8f2b08ea0944040924d2de2597c82e82e725f2430c3ae949aa4ab4864b904fabae42370c47c976511ea0ce49264dc3a12223ac6e18fab1ebe23ba6e1d06511d93f4e84888eb11de5c1c7af8fd311d936d66da8dc324a94246848980911f65e34b90950111de5c1c7af902b0c7218f447697d111f223c42ec88fd1dbe36dc9a395931e465bb4955976520ba05146c68353010659f49fb954d267a3b3435a875d20265aea6c6c8fd1b1a020407f835f1c524fa40549255041a0bfc183930121d1424685c88eeb01360247af88eea6ff5c84bb2937eb01323e4c049091205623bac04c6f930123bd479a88eca12342447fa97d111fa0d4caa087df0fba3b44477863f1dfe5aa26c3c8fd1b0e0e0ca8b8dcb20cd424683288ed0bb242426dbcdb71b8a495623a825106a60bc27facff524aa5f44b9080a9010203fcc228f3d06ae52b447680f920a24acc854505186ae5c8405480ff010252b447685d921214ace95988ed0bb24144bb288411fe640c44778eef20560aac8334ff586ae5c8405480ff010252b44768ff52e42619cbef88eeb0cf2a8cc3383572e4202a407f8081295a4b8cbe888fd174a61a459493fb2e1e6114478820d2bee11ec5bd8d0126b636546c98d8d186250249aa81fb11de2d8c815919b1f2a4bf4ab994b104a25f1465d8c812ad6565417f83071b7e4f74be59149151e442c845961b29b245c49f183c719e23f2a9aad7210152020407f88f106ae5f4447e847b2f1a217c477902b115e3e54ab997c526aa56546df919d219a18f4ac357dfab8a40aa7cac8f901525c1c476902b1f2a5f7cbb9975d11f55aa6bc6863f2b0e5c1c47696a92a664c947c494ff25de4bd4acd51bfae0e46fc47657d1ad3623b4b8388eeaee75dcc0e397d0ad3723cc47c969b19e623ec2ec972127423864594981b206a2dec478887d2f1a02a45d28cbb2b5251dc23c96e901160d5c90c9765091a122cad092851fae5fec3f188ef16c63be47af902b227e46c4789967d223e43cc42c95c5055e0a04154827d11d62c5c9fd913315463ff45478c312a3e0bc49458feb2d925c3c082963b215e3b843cb91dd2b8261acbd794091c1e32046f097ed21ea539c937926b29563dfa90cd179205623baad4d721303623bc81595a9066a32045d290351c322ca490c95c518623d3419e832f06b25e347af913f16c632ec054969b19e623ec2ec93a116f623c443e91792dd2022cadf9765091a3c5c78995650fca1f8c7d4967d223e23ac58b93fb271a)) (q (ReplayFast.packedGroup 3 0x5e246ed51b18152376a7e9d70711f6376c4758fd311e223bc8d892189fa723cc31c88eeae0f4e0447988f52fa223f447797071fa623b4bb289a711025a5c96a502ba05623baac4c5d92b114e062478ddb11de4e048154fd3ae0e3f4c7af576faede370c47e969b20ca23b26e1cdc32fbe40ac4774dc39b8623ec84887dd27a65fc447757dfafbe23e4854937f050209f46da978d212223ac6e188fb2e4223d4bb286f925c25f4443085cd2dce4cfc6c392dd25a65bb403590cd0392534cb2888f0a153370c85491bf11dd42a6bef88f92e4202a447a8dc311f642a4b4688ec9fa742a447657df91de5f7cb904dc3ae42) (q (ReplayFast.packedGroup 2 0x46c4b83938111e65f4447e911d11f623b44408fd31dbe0dccac4902b1bb611dc128835322f25d942468fa728fa00b4a248d9f2bde5b3c0e18eef20ce3bf415c82a328ea4592bb7c63911e151f69c088f32fa25c1c47d902b28fa23f423b911d11da22047e98edf06e65624bb78ec3209e5e24c199352af13) (ReplayFast.packedGroup 0 0x8f311de42e447c902b1bb6571447988ef2ede)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004008000000800000000000000000000008400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004008000000800000000000000000000008400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004008000000800000000000000000000008400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 179, 207, 218, 235] 0x80004008000000800000000000000000000008400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
