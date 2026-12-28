import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1528f4)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xd219422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5602c)) (.fork (leaf 0x10d1a7) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1111b3)) (.fork (leaf 0xc21642b819) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1a232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1161ed)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c437869) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15687c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xee15c23817) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f62f45d89b)) (.fork (leaf 0xbe15c2781f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x15e2b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc59837)) (.fork (leaf 0xf616c2984b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10a163) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e27c4b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1548f8)) (leaf 0x1822c457891)) (.fork (leaf 0xee15c29817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e634c59873)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822e45a839)) (.fork (leaf 0xc217c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10d1d3)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x73066)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642a849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61cc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a25449815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18ff1862e)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43a839) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce33c63847)) (.fork (leaf 0xee19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f62ec5989b)) (.fork (leaf 0x10218428821) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b435863) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x15e29c4782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1538f6)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742681d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x13623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x6604c)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x10b133) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31843) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c434851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15787e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842f851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc5382f) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1558fa)) (leaf 0x1822c456831)) (.fork (leaf 0x1ae17c2b847) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10e1c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d638c6586b)) (.fork (leaf 0x10e18d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235469855)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xf61742d853) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021f43d86d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2f45682d) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642b855) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xce19431843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23a472869)) (.fork (leaf 0x18628c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xbe15c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17aeee2a4)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae1642b847) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d432855) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432825) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4d88f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba1542681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1922a444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5a034)) (.fork (leaf 0x1161a7) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642b849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a625449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c437831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1887092ac)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x15e2b45582b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1a432863) (leaf 0x122894))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x181efc2a8)) (leaf 0x1622bc48831)) (.fork (leaf 0xee17c2b847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x102159) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce38c63867)) (.fork (leaf 0x104a07) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31843) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda19416825)) (.fork (leaf 0x1da2b45282d) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1762dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3a472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10d1c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10616f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0x123896))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e6f52a6)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xae14c23817) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c728e3)) (.fork (leaf 0x102175) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d897) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10215d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15626c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xe21b43284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6d05a)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1121bd)) (.fork (leaf 0xe619c31843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c428831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 29 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c31827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1021842c851) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x118a2f)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422644b889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x10e1dd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2bc5582f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1857032aa)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x11718d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee2e45b897)) (.fork (leaf 0xf617c2d84b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021f42e83d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d21e434867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1111a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16228448889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4e01c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19631461883)) (.fork (leaf 0xea1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee19c2b847)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a6ed2a4)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ea1d439855) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19226444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5702e)) (.fork (leaf 0x1101a7) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b21842c857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1181ed)) (.fork (leaf 0x13625449883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1171ab) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 20 1 5 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1568fc)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d639c718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x16e2cc53837)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10c163) (leaf 0x122814))) (.fork (.fork (leaf 0x10813f) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1816fb2a8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2b81f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1141d3)) (.fork (leaf 0x1da1c43684d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x79072)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c638a7)) (.fork (leaf 0x102a03) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1e62d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xce18c23827) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x109147) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x109151) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742d84d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c234467891)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1422644a889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba15426845)) (.fork (leaf 0x1de2bc4782f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17def42a6)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae1642b817) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc4c839)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63b47586b)) (.fork (leaf 0x19623445883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xd619c31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c434831) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1762d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c31847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842e851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda13425845) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023c4748d1)) (.fork (leaf 0x13225c4a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc4782f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x184f022aa)) (leaf 0x1622b448831)) (.fork (leaf 0xee17c2b817) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10f1c5)) (.fork (leaf 0xde1a433863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xbe16c2781f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d638c5586b)) (.fork (leaf 0x11518d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba35469895)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc53837)) (.fork (leaf 0xf61742d84b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021f43683d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x16e27c4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c2a819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3646b897)) (.fork (leaf 0x10a16f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x420740c815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a472869)) (.fork (leaf 0x13224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x87)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0xea1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153876)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xee1642b817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c634c61883)) (.fork (leaf 0xda19422825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742a81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x11e23445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1b21642b849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x101133) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3583b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a625c49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c436831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x188f0a2ac)) (leaf 0x16e2d459833)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1a433847) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10aa13) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3785f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1a432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15587a)) (leaf 0x1622b454831)) (.fork (leaf 0xbe15c23817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33837) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2d857) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235469895)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2e45b837)) (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021f43d875) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21c434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2b452825) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1151c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c48821) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c32863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10716f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x104139) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18624c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x85)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x202304588a1)) (.fork (leaf 0xea1b434865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1722844c889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x154878)) (leaf 0x1622bc54831)) (.fork (leaf 0x1ae15c29847) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e638c59873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xe21b43282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21642a849) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x1762d459833)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43a859) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f899) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842c821) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1151dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x185703604)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1181c5)) (.fork (leaf 0xd219c31847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf617c2d81b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1171a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x105163) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xc21642b849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15629451883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1121ed)) (.fork (leaf 0x1a228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be35c69857)) (.fork (leaf 0x1021c43786d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742d81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32855) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xa213c2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3faa14dcbe9054904765bf82cf023909e61668278813f3d1421e8f46813b027404f8b7e85333c5c796416f9efe05bc7c0428fa0160a3a14bcb8d079a119214ac4c70bd10a4e60685f0852321ec5c3417582ea4052147c17520250a061408b8a851b17fc2f9428b94c62e42144c5ff0bd90a163a8815e8507119c5c6428187de2fdc1f8427f92d630a44b44175a01e05d4808427d981e119a13cc239054509de3fa8c3f0fed09d64988b9084e711a45c642718bda2e4a044c0890daa2e2a136c17d0a7509ae0b4874b0f521d0a134c2ad17da0a9a133c43b086e0572132c96518a625a2131c953159a258212fc4b70be9096e30e85e884a727441294257971a11ec233825587ae0f640a9425393a6057a042c085109109465c3861d012a0962090c12102460572127cb870c3e026412c424d8c3e17a2125c97d13020562124c5e907aa0f4c0a942478c062122122c08301e508c65c68355038508be5be8485011203ca116c3c9078e054a114d031208106560ca8e8a844f06547444225832a3a1a10fc1951d0904360868d9a843b04346cc4219821a365a10bc10d1b29082e0868d92830306046c642098302362a101c1811b1108060c08d8683ff06046c24183830635ba0fec1831ad907d60c18d6a83e7060c6b441f18306359a0f6c1bb1a1907ae0dd8d0a83d306ec68441e78376341a0f2c19119d5065e0cb8cda83c3065c66c4199833233320dfc1991995063665e81bf031a32ba0efc1bf195507765bb875a839b2ddc34b41cb96ee1a5202acb7900a9072623e8b8c838f0c644898b8e838b24bc52f41c388ee119a0e0c3cf02a506f63998735173d06b602b815283373a844988ea2832b39fc0008e80832735c43ab8d72831f07fc5c1418b810601fa04fc6e9013e2e1a0c1cd6302d235920c0cd811b0605fe0bf87750eee2e1c0c18b9082ff2e0c0bf8181170e1de45c841899ae22f5c6b941879b3a367c0c2c1ad036e2e043d28b82821b363c0b68d90820334dc0808d388017002c6a48d371a72061400581ab037635240868cfd1a1a347c0058d4b1a4e34c20c2cd11179e344a086cd391a6e33cc5e18cf48017070408681bb1a1e06ac680819b19e2065c6708189030e062c0c78193030a002c81f903d18e1002e0058c7e830b061464641938326325a0c7c18f1949062e0c58cb4830f061c6624189832a334a086c1bb035606440cb81991a4634946888d131a1a33f467f8cf319ea33b466d8ccd021a06340c48cad195e32a464e80b51935043665e8cb7197204340de41c19a4e34d20dfc1bf1932059464d41bf831232720dec70b16fd06ee681816b1a0906ae0c8819b19dd06460d581bb032206340c48cbf198232e46568caf195232740598c9a8377066466741ab832e33720cdc19b03320654668419b832e337a0ccccc7000633220cbccd502ce335a0cac1870322330a0c3c18b030e32ca0c5c18f0316328a0c7c193031e32520c9c193032a40f481d8c6e832b002c63e4193830a322a0c8c187031a32c20c3c18b030e32820c5c18f0316324a0c7c18f032240ec81c8c6c8323002c63d418f830a32220c6c1870312327a0c3c18b030e32420c5c18b031a40e481b8c6a831b002c63c418b830a321a0c4c187191e06240c590352066319a0c5c00b18e906260c28c82830f061c0c49037206a31a20c4c00b18ed061e642818596f23202005cb7518e500260048c23001505ee0048c21001505d60048c1f001505c60048c1d001505be0048c150015001e0048bf1001500160028baf000d05b60028bad000d05ae0028bab000d000e0028ba9000d00060008ba7000505a60008ba50005059e0008ba3000505960008ba10005057e5bd8b77173505765bc8b75173105665bb8b7b172d054e5ba8b79172905465ac800a829f2bb4005414d95ca002a0a5c949000d05264a38006828f251400341459282001a0a1c93f000d050649d8006827f240c001413d9202000a09dc8f1001504e63cc8006825f1e5c003412d8f2a001a095c793000d047e3c8800682331e2400341178f0e001a08ac7410005043e39e800282131be400341058dee001a081c6f5000d03c6379800681df1bc400340ed8dde001a075c6ed000d03a6375800681cf1b1c00140e38d86000a070c6c1000d037635f800681a31ae400340cd8d6a001a05cc68b000502d6344800281671a1c00140b1800e1a1400240af800e1a0c00240ad800e1a0400240ab800e19fc00240a9800e19f400240a7800e19ec00240a5800619e400040a3800619dc00040a1800619d40004097800619cc0004093800619c40004091800619bc000408f8cd2002203ec667001101ee332800880f318c400440778c5a002203ac5c3001101ce2e0800880e312c4004406f89520022036c345000901ae1a1800480d30cec002406785fe0002032c2eb0011018e0ca800480c30644002405f831e001202cc1530001015e0a8800080a30534000404d828e0002024c1450001011e0548004808b0294002404380f60002018c075000100b60398000805701bc002402980da0012013c06500090096031800480470184002402180be001200fc02d000100760028023000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x39a20f3c0071ced07860f08219017e35e410141e1830e36920efc1df042e08040f98d7683bf061c6d141bf83ce0cdc19e81e1037e077c1a843318eb22e12196c04116f907267b481c91ecd09264fe84a316fd03d643f8883110a2204196892702be1a844b2831f066103ce5c48b7d007e03d4079837317760bfa0d8cb930c3609220aac169036205dc0aa4443971a0f4424c8368816f059c05b809500fd0a265c983b90bfe0a245f685f28883059c04c807e887f059c04183bb00fd05e60b481af02f20552170c2d105c110f61528be3055110e65c288511856213a21ac7f9170510ce2f88b92886317a45c9442f8be62e4a212c879170d108e4268b848843212c5c2441790a22e1220ac877170d104e3fe8b8287d70fac5c5400180022422208ca41171d103e5338b90881b00144a6440b94be2e420bdc17b0cbd03de07b8b7c881311bc5c6440788da2e32202c46b1719100e0b586fa87f726bc5c5430380020c0a1fcc511171d0fde0b4815487df0fbc5c543f387e62e2a1f8c3f117150fd60b3807e81f703ec5be43ed81e62df21f4c0f516f903e607c8b7c86eb0dd45c4402f82ca00ba102c20517050f9e1b98b8887cb14645c743e38a2a2e3a1f0c513171d0f7e29e8b9082e305c42e741d983b22e020e9c1d31701073e0e78b8083ab07545c041d783ae2e021eec17f16f61dea1edc1690e85097612e8b8684c309845c3437d86fa2e221bdc37b17110dde1bb8b8887a7290c5c743cf948a2e3a1e4c7e517010f1e3ef8b80878b291c5c7400980122dca1e1c84917090efe51e8b8e8227044c5bf43b18bd62e4a0fac1670d9507a638f8b7e83bb1c9c5bf41998e422dfa08bc72316fd043e5c08b8f02c6045c08781dc808301045c440bf83ea02fc6ab8d591a9e35346938b7d025234dc69e8d2b0332032e6888d1301962e3205fc1e91a6e0ec45be8d271a56066468880bf1a2507460e88b80819f034c0678152877b2dfc16d804b02250ede6ea88091bad0d461a88cba83d307a46a04341868240121d9c34120050ec60f48d42867b0cf46734337866e33da1d6c35506b22b5c55043ab970e026c16d825887472e14369839f970a220c426439d9fbe2b447f0439b9de60e7c77a439982d61b4c4f486fa872f38a44438e2a872b3d144ea8f46872739941688e62872338dc71c8e291c5638745f78e14871b21c45c3438b971a11945e5846e86f30de45c4438382fa150a1b8cb8906fa2ecc1bc405380a61ab45bf436f956a0c921b6c0d50c920aba103c20717050dae1da846a86d311ac600846484b7096c5c94363971e0c542ff851086c3188c12c435f8b4a068c2c2435b8f521ebc0ac42d996d61a62168c2d105b22e1c4738b7e83d70ad415241e5856a0a940ddc2430482054a0d5c49b093a2dfc0c8c6e70e3d06265c1877305a9060e3de87bf02b106060b28692821b1ee43d9815882032e144288c37109903fe3a6884880b30164033815281bf2e1c3b5888110e9002e0c4835b021a06040cb8d7f030607ac0f2800b032206ac0dd8d5f1a9a35846888d2701fe34446a68ce301be2df207fcceb19fe04046898d111a9e35346798cf501fe1c0c5bf41019a1a33ec6858d211a6204046a241e583ca346c6938d2e83d7349c0f58d311a8e002c6b0435b830e36a20c4cdbd1b760d6c6d581891b590d6e0cb8d7b041208740fec1871b4d065e0fe835b03d2351c0cb81eb1a650d6e6ae81e91a8234dc69c8d5b1a9e2f4c6a641e9832e349c6974199831a345a0cbc18d03ca34720c6c1e906b60d7c0cb819906a206321afc33d19d10d6e19b8cf886a30d445bf8cb70d5a32e21a8ccb700a632e2003ce71000e39ca1a4ceaf000a3ac21a3cb891d7a3afc1ac8b8c868b0d145bf8f7509463dca1a2cf7313fa3dd21a1cb89068a0d0c5c78fd515763f5a1a2cb811faa167c7eb43439faa0b5c7eb43419726400417d8ffe867f40840bd902283db40a4004902a83d7079469081ed066e06ac67e41e583d60cfc19e81e4867f0cdc67d433d99c62e14672808916f9066e751819b17220cbc750425984b22e1a19dc75510910ce65c3877311ae21e219bccf3013a33d219aceed1e023c0c7798ef51dce301c76f433382be05ac0ae430b80020d4c185433192ee2e7a196c96112d61a8418f815f12de2e7a18fc96d063d0c9e5638ab1154d0c2e1858302864b2aa462a8aa28647213c5c243219f76158c7de431f92e6057a18ecab5154d0c6e17a830c86332e3c0a5814514810c461d68b88861b254c14143079f76155c7de40e197061fe418080e102bd04265c78a43189e2912077cb7f01de04243904305908e2e12180cb8305aa04643fc42ff875e0e940ae42fd9706238c3b682d483830f2c0e042fb8c020bc45c742f98bde2e4a17bca171432056217acb8d08f62e22179c3db17190bc65998b848077048401d80f485df22fc4618b7d170200fc07a42ed929e25440ac40538d5e014c5c142eb818203140a942e989ae13540a940eb96fe1c8c075871e85c728fc5c742df9f7629c47de42dd93c627a40af42d78b362e2216ac7f517050b2e5c7854f02c21452164c2d3033e09a2161c7d103aa2f840e742c197220c942a6854517b614fa144c3b905110ac6803862920110ab65118a2102b10a866ed8df08237046c5bf428d896e0a3214fca6118a6299214ecfe902e2) (ReplayFast.packedGroup 6 0xce0d480328a7729fc53e815e89b716ac2d18aa4862702ec26d428185020c4c0ae40e39a9e04a46a640b581c602d40ac426b82b20ab43b8826a882b10545c34033806600ba276c4ed171914e605a80b303d105260a4814507f514d65c18ad70d560434252453395ae2e0a249cb851102124a18ccb8f0d421a9c0af81590e9a0c62194cad70d56258208fc3c3023e108a181c329060509de13b8b8289eb24ac0ac408d811a13d2298c495071514a678984eb9e563cf4275408b811613d2278c2cd09e103b607681050331149e0b4815881e30d5c1a9823481d303c40748198844737541118dd68a3f38a44448e2a8a3b0edc6e0818a8a332e14462887f0871145e5c284211866108a0c6cd270319021e043846e89f70ad427d8b848a2b375440b8dd688773eec53f8fbc85032e2c043843b050108566ea82151bad11367a2844d1e8d144e6ff8e068a2338a44458e2a85bb3d1416e8f46846f16ac5c14235846a08dc0a9450f92ca31444b3450d856a067c15345079baa203c6eb44df8a96137a282ce29112638aa132c249093209943508b7e89d7119419f821f1ebe119c10c84ea89f321fc27c4501849212644b284ff8d562dfa258cb87110212c227dc755170104de04483ec8263353c6a68131026e0572095c12b06450886110817089f322145cf44f79e7a3d4227ac08107e9038605580a7019a0382279ce8d038e3a3a278c1b5054513be5c680c908f60a0c1ab8353037501ce0398b9c89db11e414140d1878e03441e444eb88d23e4c27084e99f42139e7d98fc289cb24bc566896a89c73f7c2d58fe089c30d14112817506a207f4147820889bf15245ce44db856a0b2226cc88302bd134e5c6840518060a0a268c6a315ae25920fac6cf03e9105644186df0829132e5bf89f716fe1b9c35581e889932e340648479080913061518be1055112fe5c387671102109225ec7a30f7607ac5c042f1966a0bc45c541038786040c191448d891a2e1a25dc4310c3e2e1a251c0c3018e054a18bc8bf094622ea0e3c1c7062e2e2a25acb890b1600fc1ba44b38186031c23e44b18ed61092257cad3001112b611c8488886f2e040e98bd503b10c4e5c58313086e0fca255cb8315b60622254c7b50f620562253c499017a11c214fc29f172112964b0896502820382251c7ab0f4e0562250cb9309a228945c8449f8f6e2b5c550449d86ee2fd41bd4147879e051c17144938ea61082246c6db1106122e1488c3d082912260648348890f29b4537815e83730d5406381b8851b0cac181404d851a2e4a024c04d009210c2241cb930c3e10c4240c23f047a054a133c20d0422099a0bbc17707ed11f626784cd02a511ce0e78bdf03a111be106821102b90ebe06a849908e10dbe5c483150b320dd21a4c2cd056a067c15742f185e218245c7403d970200f410881d4868f1eb41b741b9806a06e401743438dfa07d21a0c9290001071e0e38b88867f3d447a9809f1e723c6c79240fb96fa03ec5de83e8867b3b3c77141e79d9e3ba20cac1e703290cde7178e42845b38bc724420b9c0638620ffcdb11b95062e6d88dc4830f061c1a48e44830f061c1a38e30830f061c1a18e1a830f061c19f8e04830f061c19e8df2830f00641058ddc803300640ff8dc68077059c009822d031500660f881871b65005e00c801716fa02f401d407f82ce0304041823700fd0cce1d7897112f60e9419942e796aa2102172cb550eb90a7617382e480bb0b9c02e405b894e016a0efc62b09bd06360c68d3d03be0cdc6aa41f1831a07c414e8d3e844f089c1a04345868a0d02236cfb91f9111ae7dc8fc688d33edc7e344679f2a3e9210fcf63043d11967a18f5688c73d047ab44619e863d5222fcf411ea9117678b8f2e88b73c6479644599dde3c1222bcef11e0911567778f0688a73bc4783445183363b6a003ce4f000d113e72880068897389c71d44499c4a38ea222ce271c790ece6fc8e0e872737ec708400b801637a210ec00b1bcd063610e818d1a31087668a8d2c83db40640f64209a02e07b20fed017203902fe05f8dce83c302fc6e6400b817e002c6e9419783c236d205fc39303fa087410480bf032e35f21c9c1e11b710dce0f08db683db406c0f64175a01a05d21a0cffb06810d467fb83b2844f3f4c11343459fa2089a112cfcf0449087e7b8821e84333dbc10c416f9eda05bc1a28f7882df05bc7c2419b9d3a066a10bce99042d080e74b8202832b3a4c0ca40079cc2001a100ce5f040107ce72e81f283cf39640f343499c5a0d1e70b83439c020cfe6f7833d9bb2082e6e181ff830e36ba0f8cd5303bd061e19b8187041607fc6ba8d5103e1061e0c38da0866f34ec14ecd151a5106fe65481be8453329c0df41ed845207b419f902683db07b4817422984520a7419f9024853b07b48164227844e3f9c1a18fdc844f0a747f84225844a3f941a18fda844b0a747f7421f843e0d147be421f82de3e2210cc219068a3dea10cc16f1f0d066e10c821f03363ab210fc3491d7508661a38ec8842f085c10c819b1d5508661a48eb8842f0d1c76342038406085c0cd8ea8842f0d2475b4203868e3b120cac1950406066c753420386923ad20cac3471d85001e0ca8007072639ba003c0071cf908061138201072639b2100c0071cf507ce11281f3072639aa0f9c0071cf1079e10f81e70726))) (q (q (ReplayFast.packedGroup 6 0x10ac12480f912d50a8e5c68b89078211dc18640d3859a0a8a025c0d3009600ba043c3f307de0c3c04341b58bf217f42e740fb8c8e06d201ccb7d007203ea1a5ced31dda0cd42298f1508b63ca422f8f3d043e3d44234821906960dca050c0a501422e0c355810c8abf28642d641ed9e4a3cfc232821f08d20d140ba81ed051e0d441128fc31f6615d410c8f51067e0e5479845139c6e0e441cb85128a7f28641a344f18abe14fc0ae41b5836a2f2427845e79de625ec77a45e59c6a37f410540038a7e000a097c0d1025e0f22265c4cb11c62dfa195cfbb1f7a29d4195416382c62e12001c55f0005178e37181e88bc30afc1e141b7836e09e22b7c5db0ade2aa216bc2d70b3e2e3c55a8b808bbf0ad45c08b310571085e72a82bf1ca502fe10b80bf0bba372205fc0bf1bc517766ea8dd71b822f9c6df43d19e160f44784432b9f760cac7de45db846e2b345c845d9878213b22ebc3bf18b60b8a2eac7310e6e057a122cb7d02a6128c12245d3970222fc196426d9722187413645d18dfa1bfc0ac45cf8426083c5ce45cd86b20a0a1fbc1bb0ab20fda2e0cf291f863cf47d98f51043215d2204cb8d076a125420444ff9b5a07fc5c08ddf1bc208546df818a8537032415a829a854f2e0c16882cf09fe10d214dc29b054d10265c6834d081116e65a68008821b2e0c08682d48b572e0c35585aa8b6f2e443b98acf08150f461e88b8c881311dc20445ab9706238c0c4444b819214ca1cdcefd07361502222c44b088a38a47158e211c2a2fbc70944f3847202ea101cd37019606320f9c1f30405085e05f8de48337085c279819b1db9159e10b8ed88abb085c76b450181b216e211bcae1046d0afe28082bf16f914065c088c91709035e06b870116fd13be05485b6897b0bdc2e040a3814616aa0e2c1c5172112ee5c68495069a101a25cc4950a01099624a8264895b2fb427743cb8f6e12f21c1c64909590d0e5c9882f103e12ea17fc82b0d9e0d0a01dcb910c3a0e0a006c00d007505b64b882ff12f605b2183cfbb1f7a0c1c2ae432b8ada159a019c0c500650c2e25c83cb06560c2a24ec49d17110bee2ca82fb05f107fe0c981fe8b9709244fb8b7f171a035420245c981b60a0a10ccf5f0431171e35582d48b8b12841d845c397062b3c18045b78b6e2e3a2cec59d02f517060ac810d0eda20842d645bf85a20b4c5c18ad7021a1aa425245b981b6054a2dbc4870ea610422d6c74d07b516ae04b897d125a16aa2c3cb830b0e0ca22c6cb930c920be22c3c9290a6909ae13581588ab3130c26281528a872e142c383c285732e1446487550b0e0ae2233c58d171d0ea606c83f484d70284049882104d5087e10f846686230ea41888b9c82df3d342ac8f5d02dd04be097815e88db2e3c7cb8f9d1f6a11b41a2817503da0a3c1a8854304490c4677983111de916ae17b890f00010ea677a8ef307522e222d2cef3180e3bd22d0cb9307623044219459b8d5625922cac64b1719098e49782628b272e040ec8bb503ad0bc61788b84838b2b340e2458f834e06a40a940f781ee2df22c6c755156a0b8a2c3cc4706090d661ac8b888b072e1c70983970aaf387471941f196fa349c0f844e9844a0d2e2ab84e886070c241a58302872338e41c88e131c390aae1558bc90545147e0a982eb005d144628f851102bd15762ae8b9c8b0338a41978e2a8aff2e0415a81d28af72e241bc8bf306ed058e0b187571701159e2a8856b1722057453985668af33d447e18f5f1f6608642bac5571f41157e2af8a7117210cc65c78331077d071e0e38b888ae715cc5c7408981122df2001c53b000605722b9c411186a0f12223c003088e05722b4c03f03a1159e001815e8ac724b4000455b970e09845df825c82c7058c1988b8e8a833b7c77f8ecb067914a65c4803f0b220dd211dc54104762e1a023c3ed008e0fa2275cb9304720932119cdd51bae08ac119815c80bf074402f81d289c304940938b9c865b2e043aa8ab5078d08a604c843e83e306340f880e31a6d05b60b6815e839308a40e4832d1e063c5477e852888a308a40e4832d09d50dce11484e0843f072410f416f839205ba0c9c19306e506562798194840713cc101421789e6085a0dfc4f308a1065e0c98196817f064c05f4187832606fc0c34019832606fc00c41f1832606fc0f8418d832606fc0c643b380160eca1c9c00b07250d161148344844f08a4113422584520892233c32d08cd08660e482188ab30cb47c84557865a3e4a2aac17d04c1154e1c88dfd1c0d153e5578ab3173d0cbe44b889302bd09d65c8815f090e249c14540f9865e09d207bc0f9176203da2a6cef306663bd22a5c6ab15b62582044c089170915261a9835702a50dae5c6847906d5151e0d381ea8a8b0ff41ff825886d30da45c640cb81962df20dac1b5059a0aaa2a1cfc31f8a0b7c7d58fae81770b3c05d82a88a83209c5c2453f94e215845c84533971a0d54271c47b04fb09f4139421d917e2e120f0c90f05c5002e0c9821d03c236fc1ce853f001507860f0800a873b08546d5432d9f1612847c641939ae20cb46b88d73073a064c5c2439d82c62e02196cb8f066235ca114c39d17223f842718532837f06fc196822889e713cc5c441c983922e220f6d01f03d914fe0cb80be88272e0c3b3880f08250ae615c84fb078514f65c680c909d9) (ReplayFast.packedGroup 6 0xe341f4862b06ae0d4c03a807103760f6c260807b0c2201940f8859d17390626064803f0a1a078c2bf400197262e3432483cd0bd22e245c88b851702176c5c78a0d16622df4064847b007e0ad418d8137154e000416b838d06ae0d4c0dd81e5098210f42c782d1170616ac0b3818916fe1aa4164406d8ab2185a01ccb89007e166401c848506c60eec315804702c201b40ae45ad904216b2219cef31dea179c21945e98bd22e4c5c48b8d079a12b45be41e79d96079c5c445e99702188c5c68b930c9216ec5be407382c201ca2d2cdad17022e0c6e082150cdd111e5c082b5088d07ae17581ea8a8318fc2d285408b7703240f5456185ee1132236c76d0141111e5c0803f0c590a7614e85b083f737040fd8dbe8287052c0a1443b971a11ec259827c838306a40d381c1088e163a06dce4b0401036606d81c101b10f460d481a7087500861b4807d00410e365c4803f0cb50de624c840680b7377c31d4037871a0dd2017caa518ba2a82010cb890bb6036c1ab83d1006e00bc1bc802100aa01d402d85bb0b61036606c8501088f1524146443b838217a20b7cf971e623cf4232821f171e3c9419f8f3904323e5c0f685751f763ef421d846d0ac2111c0b7467186b219c2334cefd0c7d138e01f857e89570d34271438d87020f9a08dcb87170616ac33488d70ee62dfc1c684ab017a138404e811a8ce70d6416b86718cb62e321b8c389071e0dc2337c18b054115ae5c683cd0a6314c45c6435986b22e3226ec06709b911365538c45155510a62b58fbc819f1264067836885633bac22982991d963cc476982b11dce3d147a381c913d23bcc775845305323b2c5c48f311da60ac4773844d08520722170cf310a9a111c780845f0c72087c79484691e7a0b82336c2a11c11192e3de864b030515e62bc8b8c8cd70a841054669893216ac5bf45798b562dfc06ac49901aa0da22b6c649172504364a78b8305da1dbc08642e18af20dca14ec2e1053a16f21bece4703e50dee5c4837d176a0dea0c3c1870329139e234857509ce0dca2b5c56b0ada057213ec27d171905ae7dd816b1f7917de5c680bd0a6515de5be8b8d171215dc22545cf970217dc0f885cf0ccf0aec0e945ad8ee216b20c0c5d102b21a9c0c046658e8e1d940134177847a05da331c3cd08f60324238466182b2197e37182fe8c872dfc5c186430d5627dc2f143af879a11ec1d740b5878e02d42a1465d92e2184a32dcb8908f60dd232cc9111491195e5be85770cae14cc5c4465796fa03245c6465585da149219dcb8516620cea325c2ed0001129e1e6847b094d09361e6824c89a32e1459884d08bc3183c5c744d18eaa150a164cb85097a05645c188210e9a178416441f7987a192a089c1f7022503fe59880fe81c32e0c07084d0838b07145c8455f8f661db42af4341921e285c1a04653921e0d02327c9f90011192e05580af053d111e7a28f47089a111c16e4647815202b414f460b971e24443054001921e24ac00041438286184a132c97b04c90a7e5c88487081e0a7c493876b02bd190e1768642838b2d440e2464397061aac4fb80eb0b0d18861c2827288172e4420581588c27259c613896a886725c40af43d1971200dc017838706f10d46441888109f225bc0af428f86a20a3a1a5cb930bee184c21941f18bee17ec5ce40cb819607c2158c3d105620d2a0f6c2b103d911b6158846c83930f4415881c888a30ac4228437385620dca22ec3d108b90a661e88298830f032c3108186831b032c0c642a18c420a821d9c6210765002e310800b1bf238420bac2b102e90a3e158828e8c7f0f44789463d8c4237da31dc6211be918e61e88f1488170ab43b8840a8a4b27dc353896089e30f94292842e89b32e445a88a0d125e103a25acb93085e2fac1d843f9910213621f1c037009501de4fb832880e70f8c03983f900ee0f8a244cb8908f612d211ac235091105ae278816b0a7510460648b8c8663058c2088c5d066118d616b81d28ad32e2416b8ab50ad22e02319c6ab01d6129221acb830d562b5c21a4631845a07ca0adcb81007e056a317c2d71545056e5c0815b0c5b16640e8462b971216641f346278b4a3b7a158c2b10c4e2e448038b5320110ac61588b868c4f401c3129008872718846fb83928723388c1c8412b827204aa311c7bb034a2e0a0bbc15b02ed18866f5823b1bd9154e5c38e151c42154a30bcb930bfe0f041d84615971a032423d82828c1f2e4c1e6861f07b72e4c1ed8430805300a40ae40e3971a11ec071460d8aea3eca305cb8f14da0f12304c33703290eee5c783150c1101fe04c83bb00fd18262ff83e48c0f38a41378e2a8c0b0b3c06a84c089372e3424d80bd04e5038e5c6849b017a101a00cc0cb16fe34e407180188c072e34324853c8757187c1d54601819607c22f9ce091c3a17922f8c55d1dd517be5c684790bdb02f420245eb916638fa2f4c1530132109a1edcc1905f109fe414882b02b105e6199827e824711f40bc40278f7a0f6a010c02700420de208dc053023500e65be81230071116e0b18542882f058c20b444f9e020cd47798ef50bce3b4c4b8858103e638cc723442d9de610a60b68ef487e7018c0ae439b82b6152210bc427181210a20f3c1e7073507ce10b81f2832b085c0ca4201842e08021f7c217089d001e10b800685af0b5c5c4430f885a)) (q (ReplayFast.packedGroup 6 0x2820fcc239059e0db20b6cb93171a2e245c0816d033e19245be82b5019216ec1348241048607e42a4803304ad0a964978654853b2e242ed8aa103f60d641ba426f8bfe1682101cfa917222e3c7cb82df09cd07961ec83d70b1e07920eac64903a905b65c98b8917062e440008b810bb62df415a8b8d079a1924064847b03d624bc18685cb12c2047c3548b7f075e13cc1ab8353170e07945a8816d0b1e059c20541fb85ae16642b781d7941a2e3a0eac2390c0905b65c88b51125a28842db411f925e01da035c1d71762075202bc4ff0c75008e77f863e80032e340008b89053a19445c9861b079a008c5c783db095a2df2011cb8d17120a743288b93079a2df4000861b004612b4218402d869a14c2011cecb1b5a065c05f83930c7a37f47058445171a008c14e8b93079a19445c48b7d08f60eec10184ff0c76381c1c883ef037e2e0401f80010c363fd46228b850bb63f2c250852b0a5a146c29784b7099a133c259843b1f763eac7cb84bb0b9a0d5c2a48edf154e0b5c1f3802d0476207c2f5808d170e38541278e4b013238740fd82010856062c2ae806b1dd608cc22982a100ad00b62ed8c4517260f345c4847b0ca217345538aaf09763b7c1b48ecb1b5a065c05f83930c7a37f470584450776080c27f863b1c0e0e441f781bf17022e145988f591fea2d945af8fcb005a08fc04c8229011a0fd42158f1b011201ac119811f01122e1459888a5010a040451b82a509f1047e70a854504ba07ec0c582a10be63934100855d1dd622942298101023e0a6413782e0805b31145c983cd171211ec32885cd154e2abc25d803f170a2cc45b28b5f170e22941d182b5026e091402383ed02020f0c0b6802d09f228dc18782a593c20fea14ecb93171a000414e8b7d05490b0e5be803f05850a965c48b81171e16641c6835705490b0e15a83e8854b2e2418583cd0c3619240dd83da807b0e6c01e429d971a0f345c485db16fa11ec1528b8100462e345be829d0f6e0e0c5c142a5805e0324324830c853b008c5c68b7d17122e042ed8b87007e11ec5c28b31079a192430a81c108220ad41ac8b7f026e00bc17f83630f7e15820f5c649059107061e6864901a9052626f83e082232e0415a81a702b5043623d837e818b1aac0868a5d0a95018e5c683b508ee101a030c4ab1719008e5c98b8d0c92008c1e684eb17122e045c68649004608e43028b7f079a000430d8b850bb61284295852d099a133c28084c1059a2e0c5be82b505360b241e5847b007e07ac1e882a7061a04dc1f483ed013212e4553811105ae0974079806100c60b0a032cb8311c611b202ec07507cd008e0118b89170200045c683e50c920f342ed8b7d01920ad423d803f07d201741208243038215241cc8269051a14a428f808f03f2015202ec3cd0c92186c218405580ca0a72011cb89171a19241e68149000213345c684cf0a0214ac5c48b8107ca2e1c3248b850bb62df415a847b007e04dc1f683e90222090c0dd858f0a920e6401980c50a52014c011808f03f216c402e8054829303545bf4111879a192426684cf0a020c6c15a84b7171e2cc430d84c103d616ec21e82d10222020c0168623170610ac21386ab049212e418084a50292175407682a482231264088842687cb19245c482c916f90f860f8817a83d71334267858f03d5072e16c81ca82f72e3c1f28bd507c104862cb85fb08fe0af40bd4073971e0494093807302410bfe37082fe873315241d74337891a12c40af42e396a609ea152c6db073109ee5c983cd07b5083e00285d483b310dc0ec816305c503161558269018a06ea0a1cb91124e050c20741e7924e19720efc58f054900060008b871726187c5c683cd04ea2e245c68b7d08f62e0401f8b93079a079c0008b871722176c5c78a0d03be16541078359069a0d5c1a9844d09060b5c1f3807500a20324202420f8c2a2e220efcb91171e28345c48b8d16fa2e0401f81e7172600045c385db041e1edc1c18b8282ef06740bb4195941a192c1074057841617940ca40518bb62e445c78a0d06b211345c983cd170e187c5c0807d091e16cc2da81df09ba015c11e804900a20be42b482bb057a2e7403c827b04c106567658e47089e07cc31c8ed308ba065202ccb93079a183c241823f00b109d65c982390c920f6a02ec05d0b79079e5c98001170e2e245c085db0472079c5c683cd0c92183c27584a116fa0a6c1c180c90592069c260808f063616bc55385b505ae077c26e838c815702c405580af04e9079e5c98001170e2e043118b8d0c920a6c5be419597123cc47ac84510c7e079c0ca83371c5238ac282826f0a9a0b840e48f1b1dce102476f403180620fb21ddc4990bd9083e5548673005d046e107866680032e245c08b7d007e2e4c5c28001103e2e442ed82b5171a0f3423d856d01920fa409b82c90636046c18d8b85103e2834598844d15660d8c0178b65114a03541b4810107762dfa08dcb8f0b3218ac1c6807500e20d5c1a981bb07b6183c03d861116a6116c08d8b5f16ca229406a83690af22dfc124819f01ea105c223411b81920f3418d8b81154217142fd811b033e173a22dcb810f6e188c5c18437055f078c15743bb849203d21b1c2b50c46227c22d8568859312541a6866281ab03545c6400197122e045c98b8d079a1924000859916fa032423d803f056a) (ReplayFast.packedGroup 6 0x26c37f85d105da0bdc093436d85ca2e245be8b8d08f6025c0008017045a0db425982a686db2e0c5bf85db00ca132c13e85d106b20d8a164cb7f05920bb41a085d086c7285c09341fd97120d340fe42e597122df45c6847b045a07e202ecb890b2201720efc18d0315025e5c48b8d16fa11ec5c0803f0bb60004116803301920d8c5be8b8d1712025c12182410a9205e204bcb81171a07545c38b7d06262e0c1168033056a03245c4847b007e005c00085bb0a8e13040ef81a90636172c1a0836d08fa059c5c284bd012e220c4e986df026e0b94201436d971a08b400b82a686c70d2c12182410a9209f21a5cb7f13ee0ad406485bb0a8e130421e81df0c460b445c1831b01c21aac03b8301094a249412980e901da1b7420185d507d10cf678081c283bf0f5c1ec850103bd0a9e1e682a68663095412d42e582520fa216dc03f08f60fb20f2c1bb06d900ce0648b8908f60d341bd8385070e11c401981e4859f2e1441480fe855b286441a87490ec6009a153c61b0861008e33480230bce0cf42c0860880b301645c7414982922e3a14ecf3f1ea10a5e5a784ae84a32e1c16d8250845b19245c6420f971a125414b420184aa0da20fec62106f5021e5c58485010d025e04b80910b7d004e00a801307ed048e1208013024507ee51188290cc907ce5c6864d0895066e1f7819a800f001c0cd41bf87de06fa0bac17503f907b631c845c838b18e479541c38c723ca205fc0bf0c7907067268200832b378431d417b8c4a2e445a98629170d01b60368b92819f033c5c641798c920eba039c073171900de01b8b8c82ef0d8c5c6416d83862e320a6c5d9171900b60168b8c82630eec5c6412792fa194a056c0ad09dd049616682a682430afc465410f847620fa071c0e3171903ce0e08b8c819718dc09040a1942616b204dc8210abd01ee1988b8e80eb09542184073878217ba02cc125024e138403981f10aca05ea028c381070a0e2a01ccd4f1a9a083c0984037878211e4269401993e22e7a00bcb8117122e440288a0d171e16645be803f0ce20dc45c984a1006e05b400085db171a11ec32d862b06ae0d4c03a80170b2a048400c817701460284251834b07b60da403d824900de2e7427282bb00b100665c78b89007e2e3423d862b0b3219c45c8892f170a2e1c5a8881f061e07e45bf4017800205b401b805116fa2e345c48b81172228345c7859906e22e4c6fe8b851fea12842ed83831d9636b40cb80bf072618f47058445019613fc31d8e0707220fbc0df8d27171e2e245c0803f171a11ec3158edf0b3219c45c8892f1f3208547d48fcb170e384c2c18b51103e0e5c726830f04022dfc00c80c90aba0a84775820b08a608b40f98ed3066a3b9c31c845d056a011c01c801700b23c6c0fd8ef51e523bf431f8f5903d901665c0862b17120e942cc804701e611bc0b081ce80a32e4c5c08037171205b400085db032a035c5be803f02f20a745af8595116222845c6847b170a01445c48b8d08f60d6413e4051889a0b5c32d83e706ae0d4c028844d05ae2e145c48b8d08f62e444978b51038a103c0a68059146a2af41bf8abf10b60b940874059970a2e245c6847b171e2cc451982ad06fd01465c3809b00a201645c7410f821e10e2156c85b06450a765c0816d16fa2e2401f819517222e3423d88b70539044e1ab82ac81372e1c5bf84990136044c1de848081ff03fc5c2411396fe12640894195806e2e045be816d171a2e140ca881f07062e1a0cacb8d16fa2e0401b819507062e1a051c23d047e1522028c5db172224bc32f852500ea0d4c1ab8b87014605640b4854904aa128c11f83690c3e10c4167805086c70f341bc4195800205b45c88b8517122df45c6847b170205e401f892f0bb62d441b1844d05ae196c1f3835706a606545c783890b2a01641bf43898bb600040b68b7d17122e0401f8179170a06545c78b8d06c6113416b865b06a60d5c550864901922e0415a81bb08b50dfe5c8830f03f22dfa187c61311b2079c4bd8336832b2e245c6847b06c607145c88771125e028c1878091054a06545bf859503f10d8e5c8892f12a2253c187cb9116a2102c0fac6e503e9044e5c38b7f05b6026c08983aa834306840ce815281c70d3423d80e31826126a156c1a107c507ee2148fba82f30e3c1c482f506f502861ec80a0823f207c45d40a184aa15640bb4037972600dc5c48b7d171a11ec2ca8b83172200040bc80a106b2047c0fc8b7e814305b405080d717122df401b8b8d08f6165413e40a197122df40b68037171a11ec2ca8b910002176c0bc80a103f32e341e683ba82f32e245be8037171a16541a6856a806f2e245c08b7d007e05b45c187b7172200042ed81fb03f20ab45068a2314422e3c2e88b8d16fe11ec32d803707ce0d640bc42ad97022e445c187b7171200fc14e847b171907e65c08b9102da2e0c3db8b8903f62df401f80010bb607e45c08b9102da2e0c3db8b8903f62df401f803708f62e320fcc0a1171a19c423d865b093e00bc1f38b8f02f30d4c1ab847b125e2e0401f8b830c920ad408882ad037609540fc836d00be10dc2e58b8705a2104c0bc42ff9c6618c2167c61f07b502865c18b7f0592237405042ad8c92069c2c7825502ce172c15686a904c50b265c18b7f11ba190a134c4691e020dcc31c85c083870f040e140a18ede)))) (q (q (ReplayFast.packedGroup 6 0x16645c4408192a2020204bc8a5113e2a82028c0a90ea6078a010c8b711722a8200bcb7d1726005c1798b81004201445c4408f8306286417b8b7f11b2025a010cb81056a176c02c80211726005c179811101ce186c5c48b8d17020e341a9803f024e15240cf808e824f2e040ce804903a1039e1798b81171200fc5c6847b07ce19c45c28b8717122e3423d813116fe23645c0803f17222834055881f024e1234064836904ca121c14f83f902be30f40a481fb0516039c09e8183131a06040e589908223005c5c48111171a02f42214189807e11ec1f4414989162e1a088cb93002e0bcc0888b89171a2e3c25b84ad054d04462ed8059170e2dfc46c8b93170a207c5c7801705e62e045c88b89007e2e341c6847b06b20d341a983e703ce0444251836904ca0cdc25682e2802f2df45c68b93079a005c5c9806f171a2e245c784b7095a0a9a093cb87103e2d44497830e820f2e040838b8c811f2e0415a805504860bac157405997122e0401080591726067c179803316f901665c48021172601bc02c4081972225f44c08b51125e102a03ecf0103d901665c6864900b1005e32b801680bb2e4c25b861b04e101665c08b8f0b322df45c0819f031101562718b80804301545c187b700422e445c38add17262e2407985ab16fd01565c980550c922e3202acb8901022e4c02a8b8300422e4456e82f3172215e45c34055970602045c087bb17260bcc5c48b7d00672e3432484ad0b7500865c980210c922e32010cb870066008440f8b84804300845c4808117260bcc0168b7c804302040108b8d170e08dc019808f17122e4c1798b831702049c5c784b70b3213c42fd8b7d007e08fc23d805506d2017403e805902920aec1f44127970e2e0c46b897d130212a45c28b8d097a25443548b7d047e0da412481a7094904364b6835080433b2c5c4808117260bcc5c18b87006608dc6d681971b7e372470980bf00162e045c28dfd072e382c2248e211c6e06fc5c68f590f6e03cc5bf8d370b5606347d5818b032a381c2c181c10aba041c7e58ff516fa00fc23d8021095a0ad430a8f9706ae0a9c76f851b099e13347dd82451e36049a083c1ef16f901465c6834d007e014408640d986aa129a047c97d049d01565c6847509221012019c23701022e045c982f316fa2e2401f82b5171a12b43248033019211ec0f784c106d201741f4808f020e015203ac47b097500865c48599096e19241798b830c3603cc1858b7f0d5609ec03a82410376036401041a792c2270420a40fd894210c2040cb81172602040378b8f0b322e22040cb8d172602045be40758352069c0dd8074814b1cc4201408180de2e045c78577002e12dc16585db000208b406580a5056a03245c4838d00660d5c1a9803f08f604442a481bb069601741f382a9058a023c0a4805907420e9c07e808102b902965c18b8100de2e3c2bb8017096e2e141c68b89069a000405282cb06b2176c23d803f07ce0ccc28786ab16fe08b40fc40a5970e235c40f80a4849f2e0c5bf86ab13ee093c26582fd0ba1097649789f70a95093e46e87b1095217442f1406f8cae01ba11fc0d7017a132a105c5671dd5082611f80b6814b2e1c3b38881014907f640f83f9087107de487856283df2e241aa848883c7207c1fc885282eb05d410440ab972207dc05541279dd6114c14c8b89056218c410582a11baa375c283822b05c102961488c2f097d026e2c1837c812f2dfc37389f70a72060203cc5370a5e10c2038cc1b076101be00b822d17122e345be806f00f20b9404b8b7d171a176c00b8001170201c45c28b7f0cbe030c06b88d90dce2e244fb81e90d4e0bdc04d83590a920d04293409b8966031c1c682d7089a0bb40b484a304aa0a3203ccb87047a028c03c80c70966128c12a828c80f32e2423d827c80e32e345c4806f00e20d4c1ab81ba80e308b45c6812716f901be5be8b8d002e08b403784b3054d01be00b8071170e18745c08b8916fa00fc5c6847b00ba025c2ed822d0136169c5ed80a50942133c0fe835906ae152422682550b3e101417c83e700de2e1c5c08099049e09740f181ef058e01e40e982bd173907f65c4847b04f902965c6822d054e005a04dc00105ca2dfc5c0822d171a2e245be847b012e07f44fb8b8311ba1aac5c28b310cbe0b2405288290e9a0bbc1ac809b0a690bbe5c4847b04f9026e36980ed084101c65c68b8116fa01c41c182e5012e00045c48b7d171a176c116809b069a15aa04dcb8316fe019426586fd059101c65be8b8d002e08b403884b3054d01c65c0836d012e005c2d38b8916fa00fc5c6847b00ba176c116812706b20d4c1ab809b1e360f0415384a11836133c23e844d05f20914041859f0bfa17e415d80f700e20f9a04dcb89171a2e041168fcb00020e545be80971fea0b945bf801706da16a476f8ecb1b5a065c05f800b1a6e06340ff821500b638342228e131c42144c0df8b851bfa381c2c181c10aba0e5c32f809b0b4a082c318812706ae0d6477584531da60cd40f68ee7103e2cc43738f5908f600fc2ed81c308c20f3430d827b054e10147cb84a10a5e146c23e841f043e11347d58fbb07ea167c234808905de0f9a038c07117390bbe1b984931f863ecc2ba82191ea23cfc79286691dea179c219897107f2094c1cf84030e620bba093cb8908f609f204dcb7f0996) (q (ReplayFast.packedGroup 6 0x9741318b7f00a602ec05b809501ca04721b7c61f04cd0db6058810306c7057c243865886c3016c1ce818c86bf0afc27d830483db07b45c0411183fe154a086c0890609010e08683f880373b2c5c4833d03861534773801b0c0e3b4c33681108063010c018418d831a016c0ca85dd03bd0b161a78dc9032a0b146d681de80af0ecc02b4007801607fc22282c9000d0d7600581ff088a154c00341c39e06070a0e2cf0303890d4678081c48403159c10042a78ace3bb2152c55d040102fe05f8e0a83ff02fc706400b817e002a0d6c60103fd064e3008192831b06340ff40c597062b3c0624025804a2e1a074c0e90359097e1dc825e852f2d941534091812602420f3c97d03cd07d641181f4837f3b2c00e40d98c8a036202bc44500ad001e06d800680af0a5c003401d854a06fc00e8dad032e02fc6fe8e0b0466180402b42a5803a36b40cb80bf001611146fe8e0a803b007405f8601032500760058dfd1c1611140df8233003a2e32025c2a5170500d601a81b306ae012a00ec601032600741628dab170a0b241c18b92869f06340c942c9970e384c1cb82c886973e5c51d8f98848b0d5c1224243856a090a122c47906a600fc122424f8c92093a03ac0751719018e1ac806317110d065c6849906d50cee0e381ee866f010401f83c685972e3c59882ca819b03344b04335970a1b4c2684331970e207c46c848c861f150433442fd97260f342c642f3942e2e1417b827f01d50bbe506831c85b70d543228584858b2e0c6df83b705dd0a5e11980da83630b145c8406989f20b6c14b401585e21682008c01500222e4c26681b0804b2e0c5c8803b04da01a4012420188a6115c3138eea831718040c54113971a044c100404d87820132177cdc900b50bae5c6854908f6086a154c2a9171d0b96430886305a90b6e46d84f88457020c1fa41cf97020a440e7822b08690b4e2eb8b8e85972e3c50881e080530fa4023802885132e4c30d84b705110b267108e36858f2df40648b8c848f058c12342a595ae0a92162c487002d0a5614a8b92849b2e4c30d81c082e7058c1484127849a2e4a022cb7d01922e32012cb8702fa0094093813d008a05ca03dc07b0ae60f1416b8290819b03344b542bd972618740e042b186622e4a157c4a10ae218ba154c3c5186e0f4a050c7bd01410a9e5a588e11596193a152c5c7170509be1378b9284bf17fc12f42a196fa03245c641f79712121401f836e83a717fc1dc861f0be903ae5c288bf03ed0376075811701ba057a043c08703a5008e773866900463bd20dec6a1037a06e214dcb7f13ee023a12fc61b04bd0a5630d829481df2dfc35580ee85272e3c506846684b72e341e684ac81a71eb43d1818501a62e0a00bc0171721081e11d825a835306a414d40559702067c02a4063971a12640314173840e05cc0ae420d972606ec0384005800a11ba0edc20d02c2076a12cc3c10c8a09620a3cb8f0eaa2ad40a3428580361532011c669004625c477941dd929e0d8a038cb9300e20be20c0c611030101ae5c08161041a01aa0e6cb7d008207320ebc1d7170106761a6819c821304245c040b183ba2e02028c0b100a107f60fe8b8481230244142418983122df2047c08f16fd041e1a7810680b3162c02c424385b62df20fac98103e9004e1538b92801f003c00941c197260a4c21840c187aa090c060808c837307045bf41239302197a073c00f0245007607380568037007400d81b8835b03ac07688a11162108a033c7a30639007e033801f03590a462398b80840f081c01283f2851b071c1f5428b971611e404183ea850b2b3415242838b1615ea0c7c1c707e100961038025031d092e1258aa484eb2ad45c0803f171109c60f481290e55099e5c983cd04e909965c384f9103e05220fbc1f71709096617884b4849f2e340648036843b022410e83c2810f099c043412b820604ac0af424b98c22a8a119ce070aa6388c289411b82362e02035c06b1701088e5c286cf09a106e66ea8dd704662e041db8b83044606e2014c43700be00a210dc21b171908fe49789f712c108b6116835d171908de5c3817d06c1079616981e4823f236408f422d971a2e4c3228b930ad62df20ebc0d103ad067624a83cd0339086e251828283ef1b3c19d41ed917e1d541e441e38da6078a0f3ca1103ed04265c78b8509a21d5459886d30212051c09741dd970a1d3c1e4812d0871075e5c78487079e182c14241cb825e0f3a0e0c1dd186206620dcc21b02b9069e40f8b86833b128c23d84708323092c33041818c322e7209ecb870c3a05f412c4127970e18742aa41118aae0df2083c58b06bd039e0ff805b0a3a0652047c8d90321013e02781b881033b7c22c84551de63bd42f38eeb12e21574288806f9c660702000c001172619245c6405985ae16640eb844c802f103c61e828a800300045c9801700b201bc4c082f30bb62e1c04082ed02d22df45c683590636128c259828c80df2e040378b8f0b322e2202cc107002e016400080e702222e3c2ed82d7089a26045c3897d011e2e345be80bd08862e22088cb81002e16645c440e79726005c5c0806f171e16645c44001820e039c5c9800105e62e345be80c90635039e2ed8059020e000400b8b8905ae11345c982f30942039c30d8431095a2df2073c1070bb6005c16b8059089a2e045c88a0d171e) (ReplayFast.packedGroup 6 0x1a9c17b81dd184e2df45c88b8d08f62cc430d83cd04f600440ce84a305d60c6c202841f08320fd4044842111060fe418c8911124a25ac20685db14fa0f7a016cb89171a2e445be847b079a00b40a88012805b005c3538b7d171200345c8807905ee2e341e6802d1dbe186c798881f072e064c0388d370d5637046e4836103fe1a8401f8f59166206fc76580531c260b2413d80110026133c21d84b305d637f40468e071c3a01bc04085f100ee01f40b588bf0eaa051c0fe416b9722186c13d8f97032637046e483611c0e387410a8dad031619ac17f8ed31dce004c7fa80a71f963eac0e48fbb02d6148428d8211033e081203bcef3085a0d9c369888300ed01e65c683cd02ce004400984cf05d501c65c6847b03f1005e5be8b89171a11ec0fc8b7e801b2e2c0068b7d1712121435081f916fd00365c58b8d078200345c0817316fa005c5c58b8d07822df45c480c90461005e5068ab5019213b41ac8acd089900365be8b8d07062e2c5be8b89090a01c45c38b8b171a05cc5c4833111b2121c56686a7002e0032038c1f916fd00365c58b8d07822df4242807100f2004412685fd0bf2133c291843b09660bac1ac8245080a003404180590576123c24b83ff173a06d41f8836502e105ce5c8817317222e2c5c48b7d171a0f04054861b027605ec5c48b8b171a2e445be8013099e10ec15a824482f72e0445f8755022a004c08180e7034d05ce12f8b8a82a32e3426684cf0005029e2d184c7014d04f61638348827712840e04139970222fc3aa8103022904060ee8100814f068c05340038006086a08acb8f17021eb455a8755028e072a073c4cf000610ea024c04901cd005e5c3881f17222b3450680a109b2005c08a84f4825f3ea45c88433065609a2095cdc906c1049611d861682430d34163820e801327d40044115972202ac1fc8149013a1b6437081b1053e2dfc07c817b0932085a088c2a905e20a32087cb8b090a020c07440239d96008a045ced30115043618f84e48047043401185150cd504367658b891dce008c33482850cd50406353819081fb000c12b40ed83ba0642045c2a7011503a65c583150bfe0faa06ec9f513e2099203bcb851662040428b80770841034e1418b88819f2e4425b82c080132b2c5a58008818b090c5be40a985e201c2053c58b05b502665c4835503ed022e19e81c300b7189c773401d835a016c0ca85dd0315006e324800380062e0400e835309460d5c12a834d06b211ec0458c45080a09240678b7f01520d4c00e808b06ae0954067847b09461014124801b1722187405182fb00062e040538098815302a456b88dd0d560e0c25240a987062e0a053cb7f11ba1aac074409987062e0a04ac8a1059e1742045c003003a022c3db8b8107062e0a045c0031702006c5c8861d01460d5c12a843109420eb41c18b8280ef0afc0b94003970a0d5c12a847b06a6128c1aa801d069a006c5c8861d014610c425083db171e0d1c202824916be0d64069804b15ae2e0c55a8ac715a60be4178854908ce051c1788b8f0eaa0f3c45f8b9102fa176c0b38077172205f430e808b0152029c00183df01f2025440f88a7116209445bf86a101ba25a204ac323010a054410483f516fe02740de40778256207c414825116fe01dc3538159121e08a45c54077825622c445380e903d2057c04e8139021a0fd200ec01b172218742a4835309460d5c12a80a30c9200745c1817d087a0e0c16681b7170a2e041ed820d08622e3c17884a1156a051c03b82bf171e13ec1e7812f01a22e1408486d304c20cbc1af407784522e2a025c3db08622e3c250831c803b192400d8b910c3a0d5c12a835501460d6456b804b012a028c1a984a30c920f2c1a68ad706ae095423d801d0b9615240b38359046a07542608b7f05a201dc355859b0b0e050418086dd033217545be82b5031102565c080fd00cd012e051864906ae095400d8b910c3a2e3c1ed401d8c92006c5c8835309460d5c12a854906aa028c1ac8229013211040678b8b01122dfc00e8649087a0e0c16682bf170204f426885e0803b2e0c56b83cb0d56025400d8b910c3a0d5c12a80a30c920314324801b17220d5c051801d09420ac200ec35704aa11ec3248353094610141ac8355069a033c5bf824901460f2c56b801b1722187417d85491bfa34dc1a780bf1eb2110404482291e362e2c71f8fab02ce3f2c76f8067154e2e046d6827515663b2c11a82b50982063400e82d1024a08cc0258301094a036c07682a50be20a647fa810f06960b5c0b18a33039e3ef4170410f860a108409d82e5022a048408782e7119903165c783da812b2a8425082b0803715240b3835309460d5c12a83551f960d3476f80a306b211ec566836f171e3e5c506825d170636fc0338b811b5a065c00d835704aa11ec1aa835904ba2e0c1a6836f171e283424f865106a6128c20282490f6e2b34051861f019e0bec5bf86ab11ba03a4252401b9c7e07543248b7f1a6e0f2c26080950b561aac16281df05a23cc470a811105aa0d7476585c30452036c5c58f1b1eb2101415285f104920a6400d80e1018a3cf416e84651ea2087c10c82031fe90976324835901460d541a9835709460dbc5c78acd016e08d45c0411d85e20be2072cb8503ba09fc0ac874d087102ee1978891113225b45cf40b781a60bba04ac3590b96))) (q (q (ReplayFast.packedGroup 6 0x2e2c1e0847b024a08740744047971a01645c5825907822e043aa88bf171211ec02f8b7f00022e442d1861d040e1eb4136803b156a087419180d103da040c07c80e90a7604b402383bf02be051454c806b0606013c240813a80d727dc4b4405f8bee2e2202ec0d1020602c40af405b814e2e4a02ccb8d00b219145c9405980022e1c5c9805b001a016202dcb8d01b22e2202cc29b01ae14cc5c44055815e078a023c111079d00f65068138807303441b6400180022e3432682a116fa14cc5c44035971a02f41a0403182a60ba40ab8154800300c400040139e62004a018cb93171a19240908b8880270cfc0098f3c80573cc4231845f1e7a027c78d808a80270d4402d81c480032e4c000861f0472004c56680310f5a00ac01a859500960d645c4861516f900d65c9861f001e2e3c1338b8c806300045c98b8116fa0e0c5c6402b879a2e32009cb93002619245c6401396fa00045c88b93047201c45c4400f941a0d1a002c7b715ae00ba000cb9300022b345c683cd00261eb43248031171a2e4c324801300020a8400282a300562e245c9864905420a8c1e68acd170e207c00780f31725003e5bf88d906d205b4124835306ae01dc07a81bb029201b404e822b16f900165c48f1b05422e345c9864900261eb445f83cd00022b345c3881f072e3b7c7fa8fcb1e622df40df831b03260bbc7cc800501e62e4a002cb7f1a6e0cc446c825b1eb20da41ed82e304920ff430d84b100ee3d142198ecb08b20a6422f821f005603d419c8dc11b920d840ff82c91bfa3d6478d8b8b0c92384c7988339087210946e0816302fe37241b08e071c3a01bc2f8812f000a06bc0074031971e0bbc5c483590c2a2df2015c7ad156e2d7c12540139702067c5c68b930c9200ac5c383cd00022b3440f8b7d01920ad4151803900562e4c5c6864916fa03241518b81056a067c0008acd170e004c5c98b8d005600d45c44013971e28342268b89006209d41178163002500e601c8b8f141a025c2268b8905ae00c413a822f048e01aa01ccb931702067c2ff803c806b19245be80c917020ad40cf815b048a05b2018c2b50ad100ae5c48b8d172619241e68b7d01920c6c5c082b5033e2e2c0008acd170e031401f80590112074408d805502c6084c0098b8f019600a60648b930c920f342568369091e060413d4013941a2cc404b854280032e1c0008b8d00522e245c88289171e2e4c1e6861b0c922df400984ad023900a65c48b87171a2e445c98001171600745c783cd0c92186c13d84ad16f900765c48b311722004e3aa8b93079a186c3248049117e207c5be80c9095a1854009827b0a92128404280c50271001632483cd0c2a03042a4400197262e341e68b811722186c5be80010b2a001415a8603009209145c4400580022e4c2ca8b7d171a0f345c8861b003a2e2c5c980010b2a2e341e68b910c362e1c40f807b115a229445c804917122df45c082b5033e03245988b93079a11ec01f80d5018a18541b481890a92011c09b8b7f049202142498005022d00765c7827b095a2e22000cb89171a2df40648b93079a2e045c8861b08f600fc0008b7d17022e345c983cd1722186c00e82b50c920124122853c80032e3c067859906160ad4161804700520a440d081610062057413d805d026a00ac099864109fa14240f882210002043a00ecb7d170200fc0df8b8d08f62e1c40f8079019236b40cb8d27003a07fc1648b93079a08545c8861b1f560e5c7098edf1fea3f2c5c58f1b166200e45be8b81171a00d45c9403996fe34dc15a81370102067c324830d005e2b5c6e0818b0cda38740378dfd092619ac17f820100a60a647ac84ad02de10c403e82af030e017c01c400582c61754002859281032df45c0803f08f62e4c1e68b910c36033c2cc830b00520a440d0850b0062017203ccb8917262e445c08b8d00f22df41e6861b0c06192415a8049048901e65c48b81034a2df45c68b931722186c0598b7d170200fc5c6847b17162e1c0d28b93079a2e4430d8b3101562dfc46c88b7113e032432482b5095a04dc03d8405008e0fa4218807900a209242508183022e243c2ea8005010102ce5c780cf056a00a2055cb7d006a2e4a031cb8d017a018a046cb8d017a05da043c0f104f9020631a81d880fb3b54773830e806b0ad40cf803502f20d4c0f2406b97162e0401f8086807b2e045c4859900d62e2c18a81f708f20ed4140828b007900a61858b8116fa11ec01f859902b6128c014407b801a2e4a029cecb011500b65c087551662034411d836c802f29242ed8551007500365c48b8d079a00342568b7c801b00340168017170222fc3d6832d0166014c5c087ad117e1d5455a80d1141a2cc440f836c80a72e1c5c088bf0eaa2ad45068b8d1662183c08a82cb0da609fc1e1401796fa005c5c383831719005e0168acd002e1a9c3508a0d16fa2e240068b8d0142014c5c680a10d4e1a8401f8a0d1662186c03c807104f60564198890f090e0ad403d40538706014a03bcb650b71014e05583f911b2207c198814903621b8427a402d801a2e245be8b91005a014c5c38071971a039c009405397021eb445f832d01662df45c6881f1662186c03c827b05ee04e2001cb8d08f60954001402d96fa00b409e8b86805b2e2400680170d4e207c016812302020bdc0b4874d055a009c0bf86a104a6) (ReplayFast.packedGroup 6 0xd1200bcff5044d003e7fa828e801b01245c9400180022e4a001c0cd0286057a000cb8900022e343248003171e0f34256827a80032e3423d800101921924004cb8d079a10742024005849e2e32001cb93171a000c1c1800500022e1c050800f0012048c1768b87103e0004373800511b2052401880a117262e340f380170ba2192400680c903562e2423d834d04e500265c98b7f003200245bf8b9301c62e22004c00f006200145c68001001219445c48b7f17262e3423d81f880330d6417a808c80132834566844d156600640f38b8716a2207c017818303ea1b9445480df0012105413280dd0219003e5c68b8b001e0d645c983c10c05003e0078b8d17262e2c3248b8d01920014000803117262e1c40f86e711b2052401b8016803328345578ac50899005e14b8a0d159a27dc2268ab301e9003e0078b8b00c62dfa007cb8d17162dfc5c9800f0c92005a007cb8d17162dfc5c98649001d005e05e80371725003e0008005125e2b345c9800d009a2582002cb89171a03245c68b93001e304c03a8004801f00145c98b8d069a15aa002c00317262e341c18b89002e000401881dd001e2e1c00c801d171a032423d8003056a00fc09b818917260014324807a800b0774091818313ee1b9c46c881f166209c400286ff0ba21cec17b874d01fe0c9421088c1155e01a200ecb8d11b2032400182b5031200044fb86e7172604a4085864900f61cac2e88169022500665c48b8d172619245c98b7f171a11ec0fc400f801e2e4c0018b8d07062e1a007cb89000200644fb8b8d0ca2003c40f807b002e0774598800308f600745c6847b0ca207e45c9401d811e001445085d10e9a00f40ee85d10e9a228437f812316ca2cc404a80e50112221443f80f70e6e1cec2a7804680332e343288b93003211ec5c4401983f22dfa00bcb8d172619245c48b8d00022e4c5c583c1001e13b45c88479080a186c20f84ad009210fc2a4400f81922e32002cb7f0dce06e2001cb8d172619245c6800317260f3406484d308f62e22001c03117021eb42e98ab50eaa22fc0008b93171a001425083470ca2000c566800d05de02e44a7827f001e2cc400b80bd0186031c5bf855913ee00f40eb40178062000c5c087ad159a0bbc5c6800509420d1c3288359171211ec13e400f86b22e245c98b8b07821852001c031170200142508347171a194455a88bf0eaa1eb4068800117262e4426684cf096e003c59881dd022a2e243698055170e000c0b2827f1091003e0188b93000a2e445c68b8109420d1c3288b8b08f20f0400781511711003e5c38b93000a12845c884b7103e04e45c6803117262e2c1e08b911702001425083470ca202a42568b88800b2e040188ab5117e1eb42e98b8d000a003c5068acd0ca20bbc05c894f002e2e4c06482a2802f2e2c00c8b87005a049a002cb93171a007401c8017000a005c01c801d170200c455a87ad0002077429f881f16622e043aa88bf01d610e405a8857062d001600286490476049a002cb81006214fc5988b910f5a174c0208ab50eaa22fc5c98b8d01d60bb4027800509b60b3411c8027050e0092013c045026e212200ccb31141a2e0455a88bf0eaa1eb4068826b00aa1b3c0288362802f00745c68651002e08ec093401780022e34018801d0072194403d801917022ad43d681ed0eaa005c0498a19004e04643f483dd0f020b645c08ab5117e1d543d680d1039a174a00bc001171a00c45c8801d00722e4c328807b00322d945af861d02fa005c5488a950a1e2e0455a87ad03da053c59885d3008222fc3aa80d1172610e4179805d01762e240278911124a25c40a58525077e2dfc24e80a30ab5005e5988b9117021eb455a8755117e2e4c075805d02720bb44888017154d00665b28b5f17021eb455a88bf0eaa034440f80190eaa2a4454a850f008610e200cc019004e216c21c4019970222fc55a87550f5a034440f80eb08721464176888500760c9c00c404f88f62e2201ccb93172200745c68b8b0c9208e415e401d970222fc01887ad170e00e429f8347142e01640278b81171a007202cc5d1023d013e5c68b930c922e4c5bf8b8d17160f0423c8130809b09240394039970200e45c3801d1719011e4fb8a19055a057c48889251492052c0358c5512c500ee40f81fd08722494021896880732e1c5c88b931716186c5c6865108f22e0445f881f01922e4c1e0840504920a8c5b28b5f156a1d543d680d1085e01341788139064601ec548804312c900c65c680310c8a2e4a018cb9300622e3426a84d7094614cc5c4403180be2dfc5c68001171211ec1aa8031166208b44fb803903460cec01f858b00b60ddc5c8807b01222b3449780ed047e258c3a681fb151e0ccc16982b503b500e65c9803900b22e3411d8126807300c401d8b81156a1d5445f8b31141a1eb401c403d96fe1b4c36e8853020a06e201dcb8d00b200ec11d8126807700c45988b810eaa2e345c48355156a01645c885a3007611ec45f87ad066e011c01e805c808f2e242c4850306e900f64888a7d077d00c65c68b8906aa11ec02f8b7f00b200045c5803d034607bc01f858b00b6041c04c81c70612034c2c28b9100f62e4c50685db125e27dc1e08259015a05344b1821b0186031c199823d006100f65c9807b171a2e2c1e0834317162e345c4805904b22e040238755007a)) (q (ReplayFast.packedGroup 5 0x2e240158b8f156a28345c6825b0c92032421e82bf056a0424111835a8007000c5c681eb1711000e00181f31711000e7e580071e3600445668edf0002005c5c383971c26002c00280271c7e2e347ac864901920f3418d8dfd017e0b2406d819b004a0a64007800d04f60b8c21e8fa90c32184415f82b5056e0acc6d5831117123b2c23d80f306d200a40048d3704920c840c68e070136004c7cc8a0d05de191c19a822306b624ac001400f84b62e22003c5ff07722e3430186491712096c1a9826f098a2e34064864906d60ee412d802d05f2020c20d83a8800b00045c583b9002a001403f8b8d0c061924064801f04f100165c58005002200c45c782df1f2e2b3476f8e13170e00542508b8b0772027c78e8001002e38fc5c68f590c06192406483590afa0dac01a8dfd00ce0bbc7e58d37017e37040c282c90256036c0038e07004a026c01c829908c2087c5c48ecb04b600cc1ab8ed31b56077c0118f25053a086400e801902ea003c1128fc30c1a3ea4017847d07fe10fa018c01517160ee426284c31712043c016cb8d0c920baa00acb8b077200440008015047203ec0168b8f04722b345c686030c9203241ac80b6805b2e2c00a823903a619245c64015802a19245c6401580022e2c5c3801107722e3426480c908f200545c5826f04b62e2200acb8f002a096c5c44015886210f400a83fd052600b415c4017832e0d3c6d583131a6d004600b8b91006e00360008b8d0c92032421e82b5057e0f3430d801105fa0034218827b05e212845c7846717122ad4487801b05d62e1c0b3835b0211005e0008b8d1bfa19240648037087a0ad46d58197017e0acc15b80311e620f347ac8fab172238fc5c58f1d013e00d4264825f1a6e123c24b8f97031a0c1c02b82331c0e036c012829908be087c234803909ee08643068fc3052a005c7e582248073000471f8b8900a6006c04d4037971a0f342568b888063000401d8b8d0c92032401b8031079a2e4430d8b890c2a0da420f8001019210f4006827b0a922e3c01c83f480772e1c00d8b88807302242ef4037971a0f342568b8880632e341e6864917222e2c264841f080200c41668239005e08da018cb8d079a19245c584c908022e445c3802f171a0f342568b88805f2e2c23c83cd00020324324861b087a097c5c7811d02760ae4233802d8112063a015cb8f142e078200bc0170059006e1668b8d0c92032400d8279005606cc12b401b8c920b3400d802b835e09041554027971203cc5bf401384163b4c0158ee7043e19a42348013004d00b60078174804f006410c817509d2003a012cecb054900762ba846a8017002c22440199fea) (ReplayFast.packedGroup 4 0x5c28b7d00022e343248b92800300045c680c900c22e22000cb8d17260f3400080d5171100060048001000e2e1c5c18003171a032418d8ad716fe0194002824906d22e22002cb7f17061edc56b800480132e3406485331711001e5c98b8d0002000c0038b8d019214cc5c440079712032418d8b830f6e2b5c23d800701aa0da407e8b7f049205a4002c0050652174409f802080072e4c5c683cd17122e340648b9300022e0c00184ad0795000e5c98b8d079a2e245c680c90636002c5c38b9300022e0c56b8003056a11ec01f813703f20da45bf8249001212e2005cb8d01922e4c00182390a8e06a407e8b8880130ca40a08009031100165c18b7f11ba0012001c001170200345c680c9001e002c0018b7f172603cc5c4400f86b2003a005cb8d170e03240058b8908f6021a005cb8d170e00045c08b8315ae1e8c5c983cd0c3e012c0058b88801f0bd413e400d972200045c18ad717021e8c5c680c9001a2e4c1e6861b0636012c2568b88801b07cc5c4400b971a1934064853280132e0c3558ad711c6038425283f90db603bc0524007971a0d5c2e44005970618cc5bf400397061dcc56d86ab11c609da000cb93171200040018b81033e2e341e6803280072e24000801b000600445c3800500022e3c3aa8b31156a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080004009000000000001000000000000000008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080004009000000000001000000000000000008000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080004009000000000001000000000000000008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 156, 204, 207, 218, 235, 242] 0x4080004009000000000001000000000000000008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
