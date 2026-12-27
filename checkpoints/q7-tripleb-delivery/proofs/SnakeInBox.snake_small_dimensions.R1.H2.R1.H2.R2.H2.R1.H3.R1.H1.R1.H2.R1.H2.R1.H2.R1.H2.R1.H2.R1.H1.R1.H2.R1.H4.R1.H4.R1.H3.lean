import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x140850))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b435865) (leaf 0x138840))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea5cd252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619430))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1662ac51883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e82c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219431845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x107131) (leaf 0x20238440861)) (.fork (leaf 0x1822844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12581a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xbc5712e0)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf1ddc256)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x115623444))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x108177) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f73ec)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11b806)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17a2ec568ab)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xda1341680d)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfcdf225c)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xd219422825) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdcdb2362)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432849) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c7250)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcf597242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150870))) (.fork (.fork (leaf 0x10615d) (leaf 0x1025fd3f8)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842c851) (leaf 0x106605262))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c54869)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd4da2246)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5563234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x110a1f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19222424809)) (.fork (leaf 0x1422744d895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef3dc)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1d432863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1962ac45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e639c728e3)) (.fork (leaf 0x108a0f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x72064)) (.fork (leaf 0x13e2744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcd593242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3945686d)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x4e01c)) (.fork (leaf 0x1b22644b889) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a625449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2844e81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134838))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15629451883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11e88c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf7de825a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61b43584b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb155b2b4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x115195) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd159b244)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e25c4781f) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0x1021842f859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a473869)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x123896)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb4561234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c5d89b)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc4d82302)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfadee25c)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca1a432863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023c4778b1)) (.fork (leaf 0x19623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x125643484))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbd5732e4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c828)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e434867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x121812)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619431843) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820c416829) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x107147) (leaf 0x124898)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f82e)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b897)) (.fork (leaf 0xda19422825) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b3364)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc157b2f4)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d8aa)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x107607262))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd5da4246)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6565234)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce19c31847) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12781e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc6d8623e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2744d895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfbdf03de)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca19431825) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434851) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a432829) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xce595242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x1be2844f897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x101dfc260)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a855)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3345686d)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba56d236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5602c)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x103153) (leaf 0xf0dda256)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1151d9)) (.fork (leaf 0xd219c32849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16626c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c718c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xca58d240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfedf63ea)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c629451883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744680d) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b724c)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f23c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac3184b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb255d2b8)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c336)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0x10c15f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x20220438841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x123816)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11a804)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeadce252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c4f89b)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ea1d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4581300)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e8ac)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3544a855)) (.fork (leaf 0xd219431825) (leaf 0x133836))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de39c5786f)) (.fork (leaf 0x13623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbcd722e2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x6604c)) (.fork (leaf 0x13e2744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d21c434867) (leaf 0x13683c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ba36c668cb)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x128820)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43b859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcbd9031e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xe61ac32863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x124818)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xda1942682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb7d68236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x85)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x340580a012223846010) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe2dbe24e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1d436865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3345688d)) (.fork (leaf 0x1c22844e821) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc0d7a2f2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a432829) (leaf 0x13783e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61ac2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x10815d) (leaf 0x102dfe260)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x10218428821) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x105145) (leaf 0xd55a3246)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746689d)) (.fork (leaf 0x1da1b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5d64234)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1dc33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe0dba372)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfbdf025c)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xca18c22825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436851) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7506a)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8d3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcdd94242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1308b0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe619431823) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb9d6c236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4f01e)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xf05d9256)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x13625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf625e)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 18 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be35c4f897)) (.fork (leaf 0x16629451883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744680d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3a472865)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf85e925a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43d83d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021842e851) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4d62234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2d4568a5)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe05b9370)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f80e)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea19431845) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x116a2b)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xbdd742e6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12c8a8)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a432849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x121892)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xd619431823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3946686d)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb8d6a236)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x87)) (.fork (leaf 0x1722644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x17e2ec5b8b3)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625449883) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120810)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12f8ae)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ca1b432825) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101a1) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12681c)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf75e725a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd0d9a244)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c32863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x20230440841)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1161e9)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x139842))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb6d66234)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeddd4254)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1c23646b899)) (.fork (leaf 0x1ce19c31827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622bc568ab)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12789e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758723e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfc5f13e0)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1a432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227448821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdcdb224a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce39471863)) (.fork (leaf 0x1021c428831) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbfd782ee)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc6d8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xced96242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1025fd260)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3746a855)) (.fork (leaf 0xd619c31823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c48821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbbd702de)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5702e)) (.fork (leaf 0x1b22844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x108153) (leaf 0xf15db256)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xd219c32829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394668c5)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c71867)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1541a815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xff5f725e)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x390360680ca18822024) (leaf 0x110619268))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14227c4e89b)) (.fork (leaf 0x16629c51883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39462865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f2fc)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe9dcc252)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd259d338)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x131832)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0456d4fc9959a3f247da8abe9fff3f2455d4ffd93261e6a7fdc9930cad3fe64c985769fef26541894ff5932205ea7f9c995014d3fc64ca80669fdf26440264fed860a1e644d44feb92ca24d27f4c5bf13061cfa7f3c99f094a3f9632e86b09fc7186c30e89b89fc31e4447b87bc9fbf04c44cd4fdd995a1e9c6574fdb991e3e546484fd983da267a7ebc9a105a60b5c4cf86670e3139964cd812d1cca04ca7eac1d30d353f4e4d183571cde0d7a7e8c99d0d3228bc34b4f0795e62bd47d8c575013a269a7d5cb791f262dea7d6cb9717323eee334899f032219ac4d04fb7970e27d45c44fb397662ed47d7c1b703862674340899e9f7b2e947cd8ba69f9b2d945b18b3713da2ce2782cb4d02262d3a7e7cfcf16be2d345a78fc31f9e3f1c7dc8b5f1e0a2c3458e8b2f1f9e3ee47e28b5f1e0a2d845a28b47166e2ce45958b1b1f9a2c2a7e1cb2113d62c8a782cb4f169a2c0c4f18b049f9f3f3c7828fb9163e3f1c5888fc316023efc5788fbd1f5e3ecc7db8fbb1f5a3eac71f8e3d15013eae7d58a8e9f5b3eb454e4fbb9f762a9a7dbcfb715693ece7d98ac49f5f3ebc56a4fbd9f7a2b8a782cfb91f8e3f147df8fc116662cd45908b23163a2c345878b03160a2bf45758add1e0a3ed47d88abd157e2ae45568f0715553c165668ac7159204747824fcf9f723f1c7e28b4916962cdc59c8fcb165e2c745878fcd95f62bcc4ee8af49f972ce459b8b2113ce2c8a7e4cfc915523e3c5554fc99f622ab2782c5f113353ee65898f9916293f1e7e28fc315fd3f167e28fc71f723ed47d88acf15a22b2455e8abf15722ab47828aaa9f8f3f0456f4fc59f7e2bb27e1cfc31f823ef45704fc39f7e2bba7e0cad71f2e2b627dfcae51f222b9a7decfaf1f722b4a7d7cfb31f5e2b0a7d9cfb71f662aca7dbcfbb1f6e2a927ddcfbb1f7a38f471d8a7e9f7b3eac5464fbb9f5a2a6a7dccfaf1f6a2b027d7cfb31f5e2ac27d9cfb71f662a8a7dbcfb71f7238ec71c8a7c9f733eac5454fb79f5a2a627dacfaf1f622aba7d7cfb31f5e2a827d9cfb31f6a38e471b8a7a9f6b3eac5444fb39f5a2a5a7d8cfaf153e3ec47d98e351c6629da7d9cfab15093ec67d68a929f5f3ebc7d88e371c6a29e27d8cfab150d3ebe54a8fad932a2a427d5c99115053ea60048a2d00153e9e0048a2b00153e960048a2900153e8e0048a2700153e860048a2100153e7e0048a0f00153e7600289c9000d3e6e00289c7000d3e6600289c5000d3e5e00289c3000d3e5600089c100053e4e00089bf00053e4600089bd00053e3e00089bb00053e364cb899313693e2e4ca899113653e264c9899713613e1e4c88995135d3e164c6800a9f0725e40054f8192ee002a7bfc97500153df6494800a9ef7249c0054f79924a002a7bbc7bb000d3dd63dc80069ee71edc0034f718f6a001a7b7c7b3000d3db63d880069ed71ebc0034f698f5a001a7b3c7ab000d3d963d480069ec71e140014f618f06000a7afc78100053d763bf80029eb71df40014f598ef6000a7abc77900053d563bb80029ea71dd40054f518ee6002a7a7c677000d3d3633a80069e9719cc0034f498ce2001a7a3c66f000d3d1633680069e8719140014f418c86000a79fc64100053cf631f80029e7718f40014f398c76000a79bc63900053cd62d080069e67167c0034f318b3a001a797c59b000d3cb62cc80069e57165c0034f298b2a001a793c593000d3c962ae80029e47156c0014f218ab2000a78fc55700053c762aa80029e3715440034f198a9e001a78bc54d000d3c562a580069e2715240034f118a52000a787c52700053c3629280029e17148c0014f098a42000a783c51f00053c1628e80029e07001c28d80049e03001c28c80049dff001c28b80049dfb001c28a80049df7001c28980049df3001c28880049def000c28780009deb000c28680009de7000c28580009de3000c28480009ddf000c28380009ddb000c28280009dd70024281800a9dd30024280800a9dcf13fc0044ee589fa0022771c4fb00113b8627c80089dbf13940044edd89c6002276dc4af00113b6625680089daf12ac0044ed588160022769c40900113b4620380089d9f10140044ecd86520012765c32700093b2619280049d8f0c8c0024ec586420012761c31f00093b0618e80049d7f0c6c0024ebd8632001275dc31700093ae617780009d6f0bb40004eb585d60002759c2e900013ac617380009d5f0b940004ead85c60002755c2df00113aa60d280049d4f068c0024ea583420012751c19f00093a860ce80049d3f066c0024e9d8332001274dc19700093a660ca80049d2f064c0024e9582c20002749c0bf00093a4605e80049d1f02ec0024e8d81720012745c0b700093a2605a80049d0f02cc0024e8581620012741c0af00093a0605680049cff02240004e7d810e000273dc085000139e604180009cef02040004e7580fa0012739c07b000939c603c80049cdf01dc0024e6d80ea0012735c073000939a603880049ccf01bc0024e6580da0012731c06b0009398601680009cbf00ac0004e5d8052000272dc027000139660028025000d395e0028023000d39560028021000d394e002801f000d3946002801d000d393e002801b000d393600080170005392e00080150005392600080130005391e000801100053916000800f0005390e000800d0005) (ReplayFast.packedGroup 6 0x205c8298f890cf6198c35888e70d1e24c482050b19346266444285a72276267485885e10c1e182c3088f591226246c85190e7137243747b588171e3e1f2c3e8893b1efe3e0485687bd2215437682990dc9eb322747ac50dda1ba3e2289dc81522753d664d18999110a169c7ac90a50bc2182c7af886d1f1a205c7b18f650cc63e227acc9a31eb244ee3df8868a21326ac4cf90cd1cde398472d8f709ed716b440b8868a1ab380470190d512ae269a857ce5d1cb639ac8669129133604c44f090aea19b00d44d18031133226ac86688a521d144be3588a350d5d43764ce867b0cc626642f090dd0c1644bc7b550cd806a26ac86680311cd6396c72e8f8f221213cc27a889f09de268c4cc89a1110a20244b4886d10e216b43df90bf20a624d2790c85510a23e327afc9a31332447c4d584f309ea22142d390b11ebe21b47908f88a1d32214874513991fa24044dc5137a17224d289ac36b1349439e45090e6a2672fbc6025131987209e461d512f8c1e1844851512d92ca203c3d2912b908628ec41e5129826a266a7afcf5f1345449e41789a6a24b3c7c79c8f889ebf3d643df886e9eb3268c7ac8f5f0fc9448e4218a3d108144864d087650b0e1bb4863511f933a1ad433d86490d2d44763308716a2371584849511988de26da88bc99f216e27ec82d4f6b91de239c7b58f8ca22b266c1698136a2271a0c888c64d0c8d439e3b790e69fcf128c7f3510f92ca414c475510d9be23e8c6f9510b8cba3e32884c99b059a04da84ecf2d2139441e6e38dc9120e24247c651058e8e0b2c85551039336440616c8136a1ff04dc4cd50fd9f1a1e3c41750fb913a417287cc7650ed23f7a87bc99b13c204c287ac93914b624fa857d081219a39bc7298e4f1cc2396c7238e43215d4206840858f133543ce6928d389fe736347d08d8ea1d7383487550afa15e3fca878c99b05a604c2877c721134142be85780ab21db12a418a4f71934a128c1b54f659eca3dc44764fa59f4a385a875cfa51c2943a627984f50b4e202443650698cf6198c83450e792fe263a851c96112ba26e27b1cf632145439687286049ee3268c7b88f750fc53d964d18f651ece1f8a872ca350c0d42a6183879713513d264ce86951e921a4a7a7cf4f133942b64748a7511d9433686690ad1359433627789aaa15b26ac8568035134600c486650c7a18e26827a5c5a30abd3d3e7a78f4b0d21438e4d284a306d942b685689ad09de26aa862c96f218942b673680331cbe00c44cc8e5b006e266c8408125006a3e5c85689a507f60ffc4d188851012267486f8f8f130a21c443687bf0b5a17347c4867b21ba438a856ce6d0066397c0188e5d1332396c01b899b210204944ce803513463e5c7c789a507f60ffc4d584ef21b6221483c8985101221b443885ad0f7e42b47c489a10cf642ac2ee90dd2151438e4b2905d20da3cc47c650e18b66260c43650dfa1b626aa86ec99d0d6a192434d50db933e128c82d50d98d6e1aec4dc50d79b8e11846e450d59c02134470150d390a626e27d2ce111f4a384a868c66711cd433e3b290c6a18343044cd50cd933213cc27a88850b4e228c404886ca1971bc43778f88a193414c49a50c792ce43163338716a173204485c50c393422024835896920da1c747a38f8ca18317fc51f8600a17f1bb43758f88a16342c44cc50bd8b5a177a85dc019015142e64078f88a16f07dc4cf50b58d52293c35550b38dda414a858c5df147e1772857d089211a3fde3d38ff6a15b20244b488710f7e3e243759053126942ae3a99062a153259482e906d214f3ccc7c650a5933a1a4c5278690a1473cec7c450a192be258c4dc509f887e2854220509d9eee3e3284dc18f093a07e283cc9990e8e41e284cc915123a41d44d450978f26253c4625049a092269a84ac78b0fc9424e40b86ed0b5a157a848c9a10dd2259c38b508f902a3e22846c9a52112285c1b5508b923e24844dc508986de2692843c6e9135942167d284e6a10705e432a89a8a10302942c889a0a0ff0b4c156507d897226b283dc7890fc941e64cc88850b66177a83bc9a10b223fca83ac40f08fd41ce197832b1f0d41c64d4843b08863a8c22e8f8aa0df267c0c7849d1fb141b641c8f69107d41ae4d089690e2d41a67c986e10c96191a833c955126d41964d0818304dd418e11182aca0c31e9441c505f94160ab282ec84114c220fa82dc1f1133d41664bd894d1236262a82bc9ad127a29bc49c5055933202641598104a0a722d445b8f88a0a325944d6504f8bc62662826c897113626e2823c849208d412e43e8875137141267b7882b208f212c7c650458bce2662821c0a304c9410633188b70c8d40fe4cf86b3149a1ab281ec13b027a3e2a81dc9a104de27f41354f6f934e209c7b7882aa0730e541c98f86a06f0e641cb8f86a06b0fec1ff90338fea21b2818c37506f63e2a817ce311c813f6e7ed8c9aa05b3f6c64c502b9fb6325a814cfdb1929409e7ed8c929f7b3ef45d850259f7a2eba811cfbd175940867de8baaa03f3ef45d44fad9f5a2e8a80ecfad1741406e7d68b9ea0333eb45ce50179f5a2e6a7d5cfab170940567d58b82a0273eac5c050119f562dfa807cfab16f940367e78b74a0173ee458e50099f722c6a803cfb9163140167dc8b16a0073f1457d4fbf9f7e2baa800cfbf15d13f067e08adc9f6b)) (q (ReplayFast.packedGroup 6 0x244c34b4fc3935224548bd9146a40b012402389a30a7e2672809d013240a2db45b78b6516c63f347e1920516da3f345b18b6516de184c4cd8b4f16a62cf48e58b2101be2c8a7e1c9990286266c5a68b53167a472c7dfcb210b862c8a902d2051f7e2d3c5a68fc31f7e2d3491192052442472c59f8b25200a46b478390011f6a47247ff8ab7139e2ae2911cfbf169a48144cc8b39167a48848e54fc3966e2cf47e191caa4432c840658b22a43f35447908d52a43b07644ce521b86720cf47c35219935a259c3749188a42f036c06b8f86a42b267c0de81891fb1484e4338a6310d948465f486bd17d5425e84b89a8a41f105c7c3509b9cea39a484d520d8266266a7f2c99f0d6a3f927a2c99f207e3d1435c8f8ca41739cc7c552099356287c23f51c9a3922b2a7dfcfbf16ad435686a8e06a40f435470252059f7e2d62783cf0715ed46b68d68b06a407080c365899ea403268c0218e7506b147fe3f389a2a34f038411591a6a3fb092c4fb824ea3f71e4c41751f982e63aa412651f79a020df468151a79f220e548d351f598721ca461d51f39aa221346a951f1814647be44e899aa3db221489d88690f823e228f5c9a306ae3b0c1ac51e9a29a0cec43451e78d92086c7c691e59f3a3e2a8f1cc751f7231ca8f0cc47189230e461d8c2d141a30928efc717134147761ad89a2a3b7266408089e501fd4766440887b13460cb41ab51d7894a26928eac9a306be27341ad51d38602269a8e8c1f5133d473e4d4895512b2269c180843aa39b26a418084cf08753f264cc8109139a0412806c93b0ff2269a782c9a10b1a41aa7e5c5330fc93ee616882d713421db44cd4fc78b1a17fa7e2c99f0cce3d627e7d0831ebd40261de884d134d402e1b689a49f573e3c295508382ee420c4ce50cfa19e26827d6c8010ffa3e227decd01071a340a7dbc86b14ce219a8e3d1c71f6e3ef47d69015172a3eac80590091f9e3f147e38fb916ea2d8c5bb8b211f963c145918b2116ca2d8c5798af501c617244cc4f0595f62c3c7828b2316422d945b18b03160a04342f5899a9e0b2c745858b1b16622d147828b5aa0134024595900d1f9a2d02805d00d1f9a402c5a28b5d1f9e2dda7dbcfb3177d471e5e98bd1238e2f047db8bc2a38f40545c8901d204a3f067d98bbca02b40547e08fbf16ba471c8058b469f832dcc7df8b57169a2d3c5b88b6513de2d8a7dfd1c716862d047e591cba00e2c9a8e3d00720122cb2803d007238e472c7df8fc123923f228e5cf0715f1471e8d68b08a39326948e491c713362b242a38ac6a393267c5648065158d471e56390b1159147166408f9f1905470e65d8f9d19794706664914d1995460e6c1889f1b0146fe8df91831352378c48b8de0a37f268c8df91831352378448c8de2a37f26746f084951bc5460e6f0910b1bc5435686a8e0322f6380286ac9a921aa380c8c18e00a1ab43544d650039c423e9c71151bd9c523ea4715500ba0122cc480591ad1f8e2c32804d009237a3c1c80151bda35a2c2a783caf31e0e266404d8af4a37709d412591b9812e024c4d3887f133146de13289a0a36b26a42079070a3672684333875d0e3d416e4cf81ff00aa416a8d8cc39051e30ea8d7c9ad217e423c49a51ad9606420458251ab96c62d948d4c62f0c523e32848c9a10cce1d7484851a78122022a8d2c9ad126a21a43e090bea34726b449e893f102a42fa8d0c99f03da3a640f8519f9f323e2a8cec9a3110a268c29c87bf0fc9466e4d689510db224f28ccc9ad0ffe45ca8cbc5350d35465632e86aea327371c2348dc8a32320142b4855ea31f371c2318dc8a31b269c8c68a691059463641289a6a31708744db4f45933e3d647a286aca31326b449a8a691279461e13789a0a30b3a047428248a30712fc8c0d17b135145fe4d290311f16015c846517d8d2a26728bdc953098626b28bcc60d1f1945de4d1827104e609dc7c5838f22be26da8bac225044e3e1a8b8c9a306be3f4c4d4844308763b2c8b85173929e22a449f51719d463e2a8b7c483091a26da8b6c5e5133145ae4ef824ca2d326740d79167933a05bc0fd81dea2cb09cc0b7824ea2c740f47c580410215458626482770495457e4d1848307220d7a8aec2270115456e139822502ca093a8acc9a90912105421d515788ba117c7c55155819a033c7c35153934a0db41b889d5114a266a8a8c7eb0fe63e328a7c9a70f2621ec3ff894f229145364d5833f13493ca64cd86031e5217fa8a5d03106b1452641389a6a28f23144d4509d9086427441c514584e609b28a1c26504d63a6c8a0c2751f1544fe04c8100a27b371c47d8dc89ecb215c42c8f8c9ec721bc52288709ebf09244ec824ca217122c4d550ad82e2427a86ec33f08fd3d66354899e9ffb268c4d38f6f104e3fb47fe505f85a606ac82f50b180c6269272fc6310c6626e2851c5690bbd398636786d3137139be4cf89a51ee2128c86d836703da3af4866ce991f15423e40b908ea15f42bc4d684ef135544263df8f88a15f26ac85791091cb643347378e611f1e2694844908d06d612943d390a30066397c72e8e5b0062266401b90af1cc239bc8668035134626748848f711f1e394c7cb84ed09de13cc27a908d134a0dac25290890f4e42c43a388850b4e44ec85587711eb2227443650a393424484333896720a6239a7accf8f1c8a) (q (ReplayFast.packedGroup 6 0x355a986d309261a350a984d309261634ba984cfdd2612347a7eecfdd23c634227eed1c11fba33ca8e0d1c12052408c8138ca4a383470466f5029a60a40a49838c6aa60b4c0c9828c54a6074c049818c40a60347249808c2aa393472497f8c14a393403c8e48c06a01f405c8078bf0a02f3ecc80b8bdc9f67407c7d98bc8a69339147218f8f00ba41cc0175099a13226aa9a3d2f50801479e361821723cd3d2e40885671f221b8c2c48f4aa2373e442be911aa2273e4c45986ef22254d16453885ca687229c2bc534192e61e8299fc9890c6d4cf616e8068a1ab12a41105003895205f28dfc4a900a1401e26f830aa03b407480351ada03a2d4c8d691bf16d5407e80e901f20062d52886d10d21a94c4e8869312a6234c44989533b9b8a375299ccdc31ba94cde6e28dd2a66b370c6e953339b4636d2998cda31b654cbe6b88fb4a65b35346b1532b9a9e3582994cd4d1ac14c9e6928d3aa64b33f4689532399fe3452990d01119d13f6e62f8fdaa63f31847ed531d986e312a98dcc3518954c6661b8c4ca02b303460f51c7a38e2ff2809d1c717f5401e5a9901ea03b40748038b28a03b2c9459f502f9c3240ba812ce191c394c5e98b8be49f834c5c5f151c7a62e471c5f35021a0422f2a98bd3171f82409480e9013202a2e4a98bd021179d4c568108bcca05f386c8174fa59c1e3e9286acdff21a94c4e6fe90d4a40f37ec903510d9bbe4432988cddd22193ffe6ed8ffea30737647ff4fb59afe3ed2800cd7d20013fce6bd8ff32306361a7f9cff31b254c3e69f930d9a564c2e68d93099a0a478e6778fdda382336a808ccab202140666549018a037329c80d51c39946408a8e0d0272382470c6508fdd1961470e8e18cbea38347046664fdb98e23f6a816cc6f205940ae636902aa38b31a48145027a60e409c8e28c6723c631da8e2d1c519094c1e6289305987a4c0e613930198224bfe60191c997da403e5ec90179f662f1280fcb6923593ece8df8fb3203e405c5c58b67201d3ece7d98bb6a37f2d44801cb251675401655c9004a37b2adc802502fa05e46f48018e26a37b46f4717502fa05e46fc8018e24a37f46f4716510da21a37bc8df8de6a21b44346fb4fff9ffe37b48df8de49fff44346fa4fb59f6a460c6c54fb59fe6365a800d00123063622800cff31b293c1e78391831b093c1e7f98d90a02340447838fdd19713c1e8e18cc6a023470466a5019a03240447ee8cb6a023470c6625019a382334a80dd01b20323f7465a5019a386330a80dd1c119a1408e811901b1fba32ca80dd1c31981408e8e08cce9fb73f6c81191e318fd408e8e28c8ca05b40b481191e318f9408e8e28c8aa05740ac81191e318f5408e8e28c88a05340a481191e318f1408e8e28c86a04340848119013171e406a810cfb3177546b68d69021203240445c651ad9f662ee2802d005235a3c1c8008fb51ffe472297ec53b240a266297dc419115e26a297ccde923ae37aa97bcd771aea4bdc6ba83e31aed4bde44089a6a5eb22944cd83ff134945de13a9176a5e739ac4d1813d1ce6052c4cc83591102178a806c4bd09a6133c8065143a28626828aecf9101464572978cf93037a06240b152ef856205d412652ed87c2269c1f587f510554bae7c885650abd46564cf86b52329474e4a889a912b225548e98442a32f267435c9196a5d33e4406180a30115473e4a891cea3233e448c8516b84e605bc8b59164a2233e4c88850ad9352117c8565173a2e626b28a2c9a103064512873cf930376062c0b150a3933216ac8514fa99f52439a973cf911e9542ae3a390aaa1273e4484952e5865a26927ebc2cd1fad4b8e15990629fc33e747f052e1935a25444588936a0833e4c82052df933639c47338136a5bb26642f08a3720894b6e4348a4310e14b664ce81db13e2077287bd0f72251427e84f89a8a0d322dc83452d79f32030296ac6ad133d4b4e38f89a0a5a31c6c4d052cf8e3a2682966c71913414b2e357899ea5931ac44cf52c78d362672962c3ab134d4b0e7ca8786a5833e8c49552bf918e26a295ec10513314aee2ef8998a57317744cc52b78bc2266295ac82d134d4ace41489a6a5633e5417852af9056269a956cf970aa54aae3f489a2a55310ec4d452a79f26058a952c3a9134d4a8e1d689a6a5430ebc4d3529f8766269a94ecfa108194a6e1d889a6a5333e6c33c529781fe266294ac10913314a4e0808998a523040c4cc528f820e2662946c35713454a2e7c7802ea51307cc4cf528786aa268a942c44313514a0e21c89a8a50310fc4d4527f887a26a293ec441135149ee7cd81a6a4f33e8c258527783de267a93ac1e1133949ce0ed899ca4e33e5c03f526f83ae2672936c1dd133949ae0ef899ca4d311fc4d552679f26191a932c2691341498e13589a0a4c3099c4d04f9f9f3e0b8292fc26d134149761b489a4a4b70d7c4d1525986ba268a92bc3591345495646489a8a4a7232c4d452518d2e2672927c6911339493634c899ca4971f8c4d152498d262672923c8cd135149163f289a2a4873e9c4c5524186e2269291fc367134948f649c89aca47724f44d652399f52263a91bc935135948d646189a8a46724fc4d65231927626b2917c937135948b6097899aa45704b44cd52298c0a266a913cf910abd48962ff899aa443181c4cd52238c06266a8e5c99d0d76) (ReplayFast.packedGroup 6 0x40027dad4471ae63ed2a4dd1bd1b3d52668de8da0a15316ac2d78f889fdb3fb485489a6a92f06349535495859a4b8aa49c5b9102e219aa48c9a91f16455c17f927ea91f4874736926aa91b06ec0df8f86a8fb269c7c4947d0f124522a41c52f0a6226742449482a917280c9345489a262311a85bc99d232e14d435c90b6a90f1cc43978f8ca53b516c94e89b6a90b267415b9483836a4872a40d28f13964af2a3fd2b314ba4abaa3ec803100a3e22a0dc94f283551ee7628f8aa8f3267496390b7949245f293bd277140242da9b7c99d008a0aec9b7547780764a4aa13c87f284d51d661c828d187551ce4d1837b00824962a38c9a70132133c952546f935a1ba44b49236a8db26844b3866725a551ae5b2861316c551a68418653049d519e454938124a5519627984f510d9518e9e59005202e44cc807921117ad518643f85b110d1517e15b81b50559517615d9292a8b70ddc1bc89b6a8b31f04a2bc87b10d151564cc929113b24a3aa29c9ab091e06bc9345451812609d4127544f92ca137289fc999008a0f8489f53ef899e4fbaa26c6d90dbe268411a944b85960ab2a24d1f719ea4f8666b8ce0a38f2fa49fe86cf1339510e6858d0d23ee335c9a5533ba5f23704a07933b2626460ca22cfa5240e43aca224f7da59a294c8ef4f799ef23df447752f78e8e02644cc5013a00a404c97b8bd527c6510c8e352f79f82471a9f1d3fd178146f64d58d9925f6366a802cb8721062e2297cd2f913554f2e9e5900525fa46f29e5c99d27964014a0489990a7a46f29e5c9a3237a012c80253dfa7be269c9e593e31345511e6bb8d75288e4bdc9f089a2a88f50844cc54459c3e40baa21d021262d4ede9db89a6a88316e42c39226a87f031c0d9942ca87b16f42a2938aa87748445e15439933a00e42448175243950ae0d9942aa15f014c857928aa86f0f6c1f289b6a86b4d7c1ea92daa0bf031c82f543396ca050c5b1543180be2692a17c5b90b7a3e22a16c05d285700e49454f13a4523c4c91254298c1e18444dc54278ae64522973c58725cd509648b910ba21626a2a11c2f925613db68ff8f6d24894ac618892b0a843508444a83e31345508644989a6a183266c2c690c0a16b42d44cf541f8c2e18544dc541d9d4e3e2aa0dc8a924794fee4b293faa8330e0c7c55417890226daa0ac6b51f194b5635b92d4a82725a4a08c58d1071503e6e78dd121ae36dc6dd53ef81324fbaa06cbe904222faa8d6cc390e5630ea7e6d21117ae4c3a80ed01d1f9a46b2a05d2050a724a4aa04d1bd240a4012a03cd0b280b338467a540397d21b345f554019b8e242c6e453ffa57a39ac94953fd97d2080c5f553dda7ba26829fdd047225641743d185831f194fe66d58dbaa7ef269c7f6899106113c564cf8fc50cce3c529facbe90d922faa9f9cc2d27e3303c60b4f4d933e268432d92d31e9a4b229f7c175048d4fb661c872d18753d966a88f651aa54fae0ba927c9e8f4b3c7a391dea24f449c7989148a7d308a41158f86a7cf028496b53e597d21b0c5f553e3993a42a464f53e19aea4d8c6bb53df993a3fb464f53dd8b0a20fc79a92cea787116c9e153db90863cb441c4f159e2a4b229d1c9a10e4a4e8a9eccb6516c64f5e0aa815b1f154f569338f88a7a34f444cd53d3841e49e29e8c2d324554f3e6a48d5ca79b35746b653cb993a4e9c64f53c9948e45f29e3cdaf1b7e373a9e2d0091f154f0e22c89b6a0bf0adc82f53c18e4e3e329dfc67b0cfe3e229decc171859429e4cd858d107e41b48539228a77714cc7c453b98ace489a78bd2451e2e4aaa87ec9a72092411c2b890fca76f411c7c6878f25694ed64cd860b0b0648a29d9c9a30a72245492253b18b12489a9d7c9990ae61d3495d53ad9342199c2c6896f23bd4eae3a3939ea303134c8c0517b92b645ec4d353a98e864e3439f53a79fda0c0c4d353a59346123c022928ca4c749944fc92629f573e249c88faaa747197c96953a18e864e7e33e873ea6f312ec9bc539d933a49cc4f99274a73726748f5936d24e54e66378938d2716432a9cbc15f02ba26da9cac5810c1618229c9c99d091e05d49c981b924394e4e4ce848f02ea0bdc9c7921ca7231a243438f88a71f06c47c3538d8d0a1a0c7c4538b8a663eaa888c68322214e2645588ad1f114e1e3c592c2a70b45ec25d9230a7073e1c8ba92f0a70323dc47c8f8ca6ff12cc9bc4fb19f6226629bec99d03fe010c96c537b89824de68bd922ea6ef0ccc0689364a41f1054907513f93320aec89f537585920b6c4db5373934600f49b4537183124a9a9b7c99d092605d493789ff24394db60fd81ff1f154dae04c92c4a6d3268c1808493251945ee8bd84d113514d9e4ce804303fe49b29b2c03b038a4a2a9b1c3e71122269a9b0c8b111663e229afd35f11020f8c4d3535f910e268a7b0cf5b1ec2239a7f6cfed0f2a268a9aec9a710f6452282cc28d04893e9e4418fa70e9e416294ac999252a276c948535b890e0cb49345359812a4af29abcda91b794d566d48db89e0f36746bc8f06a6a735546b353519a5a351a9a7cd2d1a814d366838d1ca3834704678534b99ba33c28e1ccdd19ed47168e291c2a5ff30fc6295307987e3162813d1c91851408e6098c28a053304c617500fa01e30127d9cfb317c1478e5e38be0a6173ecc5ed530f978e2f6a986d30d261e)))) (q (q (ReplayFast.packedGroup 6 0x4cf699e8402abb716ccaecc75d0dd24eaaaebc793134557564d687f912ca506aae9c96520ad4ac620e92b0aba335b480055cf89b648caae6c05f2515572e15a82af136d572606e80c701be40cc4cc55c78a724bf494655c591ee1e8c475503b859a40eaae1c05d225156fe4aa95beab830acc12555bf8db25462adec99b00b64452819c87f206556ee06a80d91f0d56e63c993b2ab6f266c90689d3225156d6a239330ab675644ac789b6ab63405c988913327fa2f52acbd59723e6269aa54d4a90a8e267aad7c89d10d956b643f886cab57266c90689d521fd3a067408e85049556a64cc80931f91569e6ac95a5a93635a47f952639cae393c4d091410142498aad1c32d2ae247a2ad0cbe904262faaacfc1470c26266aacec99b00c243c2747ce8d1d26092a744ce891d1e092a8a1ce571c9e26841669142a2db26648278a2f22d9505635c9414ab371d7c39f5431a5ea50c444e90f0ab33395c727914125ae02848f753e79cae3954727914127cd565e6a883c31aa5565672b8e5516ca2d8c9ec8147133251ac4cd55859d125612ac9cd49279b4f34800558f9a02563c68155919a0634041c389a4ab1f0e2c4d25353a6a646f2ac6d4e322131f04884558b9b4e36aaac4c0612459561e030899eab0b3a3c1245583933e0704a975275933a49d44e8926aab03050c3148998aaff4b3c52592d0aac716b42b386d72ac55206a408998aafb267429c8753249155ee7648f8a9d17091c745824caaf3268461191f52aef30b46215575899e0264128532f93322ce499753c7a30652649e355739b9e460aa70c5b529c155c643d89a2aadf00fcab6c1ff03c555ae4388a4110cd509e4aa9426a7cf40f49f3514184e64502ab4c999008a0aec94b55679332031c82a4f4793423c4c7a390a6a18b43144d0506b9342162c376906aaacb201c4058f88aac7202c2c59226aa9b0724721833700765532ab0c03b251946d64d484cf05fe46d2aafc5bf2ab1505e2429416a3c331248f08c231859557643d87ff28b244ec7c4555ba70223baaacc809113a484aaabc22322c14396872899aaaab25948b95553a5ea2024909555181b24a2aa2bc7ff28ad553e17a8360aa9b3e1c8aa928aaa9746b49f68f8caa9311944db55479332221429c92b6aa8b1ffc43f8868aa8705a40f151199b8e37248c99118a90f30e4a438c3aaa83267415b9272aa7f268c8ee8a1124ad54f64d18487229554ee06180c51f0d53de2388f8b120e53daa9cc3dd136d48068f59200aa6f39d47c55201a4023e2aa9ad35f10d954cea4c8daeaa6326740d894fcaa5f128c7ec552da27621a43e090caaa5702648a7552994224a82a93c4a326b554962388f8aaa47171c2e28f88aa2f269c17f9516aa4302647d8935caa3f48ac4f2922caa3b420441c551ba10648d2a8cc96912813fb619689a4a74f4e9c7f689a2a19b49aca4790ccaa2f269c94f89db254553ee36f86e929f5545617f8f8aaa271d7c8ef551180c23dc2a87d35f10d1491e92389a8aa1b23c452688eaa9bf267ca6f950b934a267c02c84a3226a39d486d550989124aa2a83c05721ed54164d4894f1152491aa7dd4fb13413ec604d8fb0a9fb267424794fcaa0744d484491d70f4e239aa80d15310d9491e95f8a49248d53fe3748967128153f6022921ca297268c196914aa9f705941398f5ea9f305b412354f79f2e3e32a7ac9a313520c048b854f38f4a4b0aa78c951128153be4589386a9db268492f89e124c953ae8768ff6a9d301844cd54e782d2539615d8246a9c716cca70c88510d1537e0308e6ea9bb268c1f093a4a70f1efc9c354db93460104a6cc3e12971535e7d79268a9ab0e244db54d38082495a944d205214939b67368e6325113b5e7698ed7136d53460208f8aa99f4d7c43d92c4a99b3e2482987a50f7e4b0aa65c13f1f3d532603090e2a98f0b647ec54c5934a402c920915313aa484c2df899aa0f3266429c9078a98722a44b289409ee73f7c741922a9e2f171c84752aba5563c5c7b98f8ca76316e49d854c1935a25944049230a97f259c91b54bda5263a2494852d5933e1d6c96a54bb97d22fac10b821b1f1545e63059178a973268c1808487251952de90e8e9f24e5488e4cd922314724882a5ac2471d42092aa59c9a305f6496aa58c13f028226daa57c16503024a9aa56cecd1f1552ae3b093a0a95301944d254a789ea13bc91754a59352121c8e654a39d1e3a241224f07933a05d401e81b3243943264d6896721914cbe80e901f28662d32807c9a3250e286c92c530ba6be4bd41e28870a81340145ea899928122ce4985899f226650ec8075021a00a2f5c4cf899d17864ff48108bdf17e5511ea23932ea37b46f4a238f069fe7511c7f95315a00a4c528e2d3df2389406e9ef901aa60740149e5930318b140669ef9018a6434f7c9904fc1a00a3f02a50d00520413ece9e590051f654c5e8029316a6134f2c9ef9005261235028e0d3cb200a4f7c8e05027a00a4f2c8135301a00a4f2c9804fdda79640149ef8fdd1a39527e9e5900526154c1680293cb260952769e590052606314a988d0052796403a80bd0052796405a80fd0052796407a80ed005279640728e4d005279647246175015a026405297cd2f92621443697c910ca6274be49894fffa5f23ffa8c1d2f923054cce8de9332a66346f49985001a88e) (q (ReplayFast.packedGroup 6 0x2024b739232adff16c444287c110d55bf6180925aadf701041b056f9a2823e2c04b824e9eeb3d9c7ba950cadef3efc908899d29765654ad856f5987209f461d545182ea51427bbc413097a4faa7b4cf691eee5432a28c2bb28a15bce5b28b630c4618844dc56f19f7e266c5a79433202d5bbe41e8a6b10754b0e7c4956525854bc60b692f0addb3efc4cd8b4d28d6405a997d141230d407e7df901f265d3efe5908b231f7e037c4cd56eb983230b4b4d56e9a93633e2b73c4ef13554f1eae893c6a7d726a424493eaadcb05d4b1f56e3a0620a0ca2d56e189de26aab6fc1730491407e80f901d28d62d3ab6ed20f29155b6e27789aaa87b1f04a1e56d99352133c24481752d66483c93e56d791da298447756d5a10605d48a353ad93421d949d656d3a74e0c04a1356d19cd639cc8ee507193523e2c17f9070ad7f266409e96bead9f40ac6218c56ad9b3ee4a3650638562418ab64d6c9246d509ea1389a6a53f05ac9544e8da58a3a3494f502ba62e40aa8e2d317238940b698b902ca63f4c5c98f4fdba62e3f6a8e0d31723813f7698b8fdcad9725a436c9236a293269c4aa9148ad9329549195429928650a2b63c5a7110a21cab62d18124655b0e4cd80c702864832b60c0db00b64a2ab5fc999007e4a52a8cc8092a315af64d5840f2d77122493456b984c209747ec56b78a722672b5ac999111e14e495d5067935a1ffc83353d1933601849e856b382ea0ac49f48091048d5ac64d689832d5f202491b56ad933a0114a4256ab8b4a1d1439f56a9935205cc22f927ca7e3311c8f091f527e15a9e2678246ad4b46044a88246a5f74bec4d556a3a6be0f5c1f088692d431ffc4d3569f92de162cb16569d97d21b445f5569ba262310ab4cc491284a268a793c84b1e4e20fab46c89d2d195a5e3b286670e455a566e58dcd227a369c9aa5693a85e5562b25cdc71b922424b2556919a02340c7de9418ad1f54b43779522ad1b50bc7c487c110dd5a2e7dc906aad134b1c926ca3324994ede77e8f01276d5a1e3a0874913715a16b368fcead074d7c43d93a4ad031adc35d904cacff3e747c654ab93061b7ca55567d9d1256a2b3dc093021559e6823961d0b0a4172b3bc273049959d612682492c0a3ec495d56739d464a129f3c09327cd59c62a29618a7ab3bbc779867b0c9a19849ea51438142450ab37c9a52062438aa7fc98329fd557e4c1955eacdb09dc13889b6acd73e6c8185669814256aa975c57f25d553b64d08273030e53b2b33c9a52482275480556658dc21b8c7c456639a02454468156618c9e1c94b2fc6b5253159764d284a700c248fab2dc999027656a2a9cc3e92a71596674591f91f15595e3329266acab45047e75653935a204c91b5651933e0b2c0e0906eac9f18943159106a62f3194b028c62a6674ccc98b964d17bd4c5e98b8bf6ac9b2fa45f58bd7140e2f52b25cdc729ee37229ead36127a948d691a8a71228d59268c0894f2541591e30c861f1f193aae1238eab0491591617f9282ac873c9479f8f88ac83089420f9496ac7f026415d82472c7b2824122563ba3ae126c477563987aa543ab1bc9ad11525262b1ac9a3090e0bdc946542d837250b2929c9a9257e297c92956338b6e16ec7c45631934a01841fd923eac5f08040fe89b6ac5b20e4532883aac573e2c8a080972c533a247478e8125ad589e5e191e3133a2fcc5fa93fd17aa4c3ab12c9a711024abab11c7891f5a4b0a9d1c9a112ce1b649d193c125a558867dc82cb259d587e4079060a16347cc6ac50d3909e434aa54d4a92162266ab0ed0471f1a1e8c42153b393461e2c9d9561b82e64a0ab0cc99f0eca3f12b0bc24d13be093ab08c7ff2c215856404889d10cd45a64ce82b122d1584e61c828918754a6e4d3929b13be4a7ab08c94f29314c6627989aaa63b4c7498c8c39187630c46128a0d1845583e418883310cd583643d87ff10e5406e95b8f2f257552664d6922f14b248caa56c4f51355512e0e0944aa1cf05b487351d39a02340c8fb87f1134545ee4aa895122f6473c8e989a91d4610c49528e912959511ea2394989f6b3ed4a4c53319f6a4cc2815d02b20353f067e08bf6a6674c5c5fc5499a9324cca808d4991b613fce7f98d551ad5406680c93df202233aab05d01919cd526e80c8ce49fe73fcca4d50019ade40027ead2fd1fa9582606f85a91335581e06f85c31335581615e899d05821d4c4cc560381be17044cd5503a11a540a737c9a511de23ac49187a706cd542ea858e6eaa5b296ca965601935a08bca5f5467a8ce26a29d8c7f50ad64ec2adfc7f92b7d549ea9389aaa6d7269c267936aa983135ca60543d8cfe50f2a16c0c52859506ea0d89acabff26b44a788a9126d4d6e9ad89aaa6cb0cdc9b252b186724ac2aa4c80b276153be40a94eea31f371c6e4918f2a9153de23994f6a8ff51fc4d35277a4ee267aa15c0cf2855522ea4589aaabfb1b6c325868324cd3fe67d88ff8abf74e9c4c9879ca38f471c5f551e3a62a478aafcc5692127162c84955f790fe169c4365359a6b22662afad4a7135557ce91895f189ea26aaaf7c99b0142483281dd03b13413df67be89a0abdb3eec3339187059a2682af5c965246557a64cd912913d248b2ac4c99b05a65622af3c98329c557964aa9230abc725a491855e1883a107c7c355df8dbe48baaeec94f1359) (ReplayFast.packedGroup 6 0x39de73b8248b05b1d74c15c6d50e7d60a68db8e8524bd5e0e4b59782b04f310c98353cd9a964f32c0cd8192dd560966ac902b9a7a3512981d3032055608e7b99030b04316b42d88f88b03f26948188f8b061a4222c0ec84b2569606e8999028af173bfcbc552ffa04e44c497f4f7d934225bc2c687650cce3df2936d26b139649b2810d0212ead589eb139756aeb73434bad5819b012310ac0bcb4f20395eee8188360a80f501cbdd581596ca052c5b1550f96ca2d8ca8793d8b02740c48ea581193524a144f9927eae9f0364ba7537183524dc2c07cb632f570534bd5580d89ee13c4917895513593cde79b8f88b0173e6cb485809a3ea3092b8bd7172389467e6e38dc9220e11cc238919eac8f3e74b235807a3564702bccc1a92f31601616c922aad375a6c4d0580388e24a12c00d0111b7d5ffe97e92baae2f5f1c97f57e9966e2f0cbf491331f3a5c5abfeccd91346269467691f72f1d53de48494f6aff72f0c4ce97f9933e2f5c9fe97deafef33d4bf05063859a418abfac9a9098e116c93f57f3aaf244c46215733933a0114b9957f19f363e2abf7cc5b20595f0eb3697c2aaf739d4abd57ed97e65d5abf5d3f52a955fa659b8999178626748998fbf27ca46aabf3c37529655f969f49760afc7479c5f557d38ad65f4abf0cd0b2eb555060229540aa1f3e6cb235789af12543c94657dfa61e44cabeec23104663e1abedc2c91f3d5f6697a83cd1ec55f5e43d92daafab34c46a257d38dae5102a4ac0c729295f4642c964aa4c3282493057cfaf423722be6c24913e2092abe5d13318315f2611192eeaf8f44cc81151d39a02340c8e987ed13715c16b82934caf8b338c67a57c39f6247f2be0d0232e055efe6a297bd9a165eeebad8d30af7334041c18d02a887510cbad5275933a0ac40d59274af6f5d9c7ce954aaed72fa45f594bb1f325daaabccc192af13c1e4ce82b11e0d5cf67ce91aaaaf3308cabc8c2d2e795ed66a295a6af67315c81557b19d0a0942bd7d133183230b2bd6cb371332266c5a6946b204d5eae0a789b6af533a2cbd057a78446131c13b92eeaf4b3b4c4db57a3a80e5d6a982d30523895e8623884731f155e7e3c9894f224d5e766e388fb1b915e6e35a865124a14d9602d80c526c95e6611b9370af2f160c82e534980764d22bcad4b522c547068e08fdd269a5e4e8fb8cd6ae8f5d1c4d45791ab665e3e9a5934caf1b1e24a79578b9df2411c2c190faaf13268c1eb928ca6774cec4d4551faa3e266aaefc9ad12aa577abc3d0d9207d5e1681e90f6ae3730e4b8d8c3aaf071d8c91c57818c9a4292bbfc0a11f155df64ae9232aef708b4111960113414a9e0b692a6aef30b2c4d052678cc2499a940d28113515dde7f2899f1f1a150c7a2576584ea5d92bbac7a322555dce4ce86b50c9e4b1abb6cbd52eda267aa03cced134a268c66c91f7280d5dc643f92baaedb527cbb64f1f9e3e3e22a22cfff28895dbe2c4962caedb44cca1d8fbea88733b44d28ce319ea510a973c56925cd5dae36186c91f1959060b49640a61b4c34b8e89a2aed358143a39740aecf30e4b8c8c3aaecb02848c3576383a62f0abb0c169254d5d7e7cc8f8caebb061c93d533b82ea5bda986d2dd25fa5d2eb8e974b209d51f6447947ca00b1b84371947ca79723fc48289b8a7bf34cc6a251bd8dae4b9a875c2c7136d5b465b195952da23e2ab4acdb71b765a52903d20721d54c5e2d3889d10dd56c63fa889d2bed5bde8c0894f25513fc6a548ff0ae2f5c5cb7b4fbfae2e3efcad85721ae423efcb8b9317237a4f7c9e59005261a359ab91d723267550267df97172811518eb8b8fbf28c54d36b90934ca6073efcb8b9302a64f5c8499350f3ae4243ca7d9cfbf1f654c26b908fbf2e2e4c5c98451c19f7e5c5c8e050279f7e5c5c81353019f7e5c5c980549f9f7e527a982cfbf2e2e4c12a4ecfbf2e2e5272988cfbf2e2e4c4280bcfbf202d40767df901ca2675c5c89951c9ae2e3efc8e45015ae2e4052809d717202630346104fa5ae463e92875d72321d55d6eb908d20aeb35c5c6055757ae2e3022baad7211a455d4e8c084bd245d5d4632e88f92dad4f0639293c0ae9f00f49a4574d814248b2ba5d42125195d260b592a6ad8300f4b60574782ea12f4954574582fe4a9a7eed7172e423efc6768fdca88b5c8c9899444ae8744c46115741933a05bc93a8ea50499451e79c8f43228d5cfe7ce9414ae7b31146079022ae775a94b9cc94f0132269ab9bc285136d4c1e983902aae6b26b44a895dea50f2864943573389264872b98c16d2d4d5cbe7668ea91f153a467488e732af55c96b949724ae5b3a94127572b9346124c9435729935a1ffcaf2572782ea5a9ab92c9ad0ffe4624918918114e6091c0ba89a8ae4738244b88e0aae43345c4068d18a3c330cc8f05511aa222692b8fd3910ec21cfa9bcc4bb135a46049bc8a7524615c768278a3120895c6e394827f13415c6614682891f154dc60b59370ae2f2ffc1178c00a91326846128c3129114a0694289f725015c568a091fca6c74d8c4d157139ce23e2ab88c09323f95c3e021837b2a7d5c36021914aa78f35749e356e7aa6636fab80d7012dce26b2b85d2fd251955861f09560ae130f84b7d538f83724e3ab83d16b2df15c169a59703a5fe4712a9ec9a31f160104a9e52fda5fa012c4ce5701930a))) (q (ReplayFast.packedGroup 6 0xb644b2887b1dc2266c16c80610ff2128c1fd951f1d5a48fc84098350f4e633441e884b31793b86c5297d92a3e3ab491f95112102028cc5187a71dc26334934883d086a212c9c180c5251643dc07a80f301de502abecc87b130e26b4aa997d90b8e17143df905321964622af2c9ad0dbe5792a9bc987134613bc4d687f909e6633ac54c205136d5efead297bf1ab13b460d796bcb157261c27789a92aab26b43fc9554a48725f44a592429f97268c3e08fcaa1e326dcb3682b90495630e7518244a1bf13bc4d687f909462684374896913065ac491892fb129e26a486f81c126b5437e27798d5133601844d6898313421fe425189a310f6437c15584ef135a1fe44d089690dd25ac425198d513360184c6189832462253c4d49181312a4bec16990f1054e13b4a4598ab027e050421a8ed1282d437e4cc85b32bb2070415582d32aa6519486f91a11ee662a4a9b94e89da30a1c7af4ee19dc23b42c61c9a309de63544cd89ad13421ba43fc89832aa6171c2e290c89da30e9476898c327ed62f64cd8061274e268c43d98bd01920b4c91598ab21023e6cb77962d10c64aaac6ac9ad134225a437496b10ff22274a8988e12825634ec6582449d5b3ab491f58d184f6516ab35d59f2cd55aee0d796bab19f22742df9212b1470714c5158cdad3249a2c65c28b050e3e2ac64cfcd27c65fb2c35cdd72305444688885c5221261aac63c18503f1631696692d114ae2682c35c7f522226182a05c9a313324af4a05903d30d6492ac61c3ef200e0fc29c4c5c70b8a4e22c60c9a90ca223e492a534da952488ac20d84126993aee75d8ec3201558a60499628b17f081493d58bd8f4e48fac5dc589107162e6a548061244962de1188233243562d63d3900ab1671e9cb3758b1831e46dac57c1731f1555de60b95772f653f368f197ed1f9a5d5ac56d05329e560de4cd91a1306d62ae4cd98a9306d5e164cd978531533aec7618372acd3266c09d9668b14f3aec761925cab7f414cadf8fcf2cad628613998a0b14b3aec7619666ae9b5d346e35835933607140de8f87242e60d2c51c1bd1f0d62860b98f5ea6ef017c9bb589fa46229d4917589d935a22a490c589b988640b2b8cc72b2cfe5c62c18cb6516c6052caca9831301d615ea4d9856b133052c7c55889a03e6222967c58d259d625e7478f8ab12b26b44c19728a3af475c4d5589393322ce4b785891aba2511ac47cd0f2ea95eb659b899913362d34bd6946b311b5c0c8fa983eb11760fc81391f52e0562268f197ecb10726741589882aa8355044ce5671ace2267ac43c4ef0ffe26b2aebd5d72489605ec0b930eb10b267415d94fcb10705d49355881a7da61fea3a97e2b0fb5a447cc9662a90b26742448175290961ee2c6883eafef269467691f72fed61e644d896d0ece48e299dc94f26755fa64cd8b4f2fd161de2448175099e1112c3ad3612931552eaa5902f9f2e5d9a7d2cfa5205d4d763c4935cb0e722dc45a9522b01f603c5b25809a60e60249815871a05a4c7ab0ccf0d1e225862c37cd59200146b68d691aab0db582c67c53879e664392c05d80b2cc54ba611c92e8adab267415d87d72daa53f279bc7c10f7e3cda877ca3d21dd5d860d89760a7134e249c38f88b0d73e6c8a8581d8ade6072a7fc94f29fd5fa661189a1181e2f545e18b37203e4c3c4cc97e9133d40665b28e5f16c559060d89640afd35fa48119018b0d34544925586799da2694671984319ea335c8fb97e0b0cb33d4b818ce2b0c752dc7c558618b8e1714a9193890f1a53cac2fd6070b7e596c4cd585dac0656bac2dc6bf0d8226e280cd703235a51d480c8b6516c646ac0a58f9d2ecd616680e930eb0af33e4c2acd0f2eb1614e69e934eb0a323e484e584f89820264125539796ca4e5c5b1584d99ae610ac25c5692b1953fe45494feb093015c93857f3981e305c81497f2b08f352c6ae584597d208645f55843a3865d6cc20cced269560fe60793012e065d0ca4e56e3adc60a04a2d5327987230ec8d89736a0332f0c4ce9703293a4fb4bf1d7e317d15ace7258e432d65588e3df8ef72c454f5677b86eb27a9439e208822921cd55367238e452a994c7e98f90189fb73f6c80c5321a63e4c82812cfdb26413e967d29024aeab5d5499351c5aeaa34dabacd7551a693f067e09758a6674cccbac502d98ba40b2babcbf52ead4c369868998a00b2954802579baf362672bcfd79f134d5c3eb8789a2aac355844d154e9934a4bd444e94e9226952ae2df94aaac2358444d6555387f6554a8dace571ca646d2a7dc22f29f5513ea2789aca6ff4bec9bf5579a29a1f0abe9c8012fa55e6620d9798a37b159c8de5349818a4d22b8ed71d13313dde7bb89a89fab420c7ea51118dca22b433291109feb420c7fa4ffba1063feac0cd8192af15cbe749972eadd75bacabc56439e1e590aba7c1b32e9d4bfe97f91c4a78f35249e3583d88d611b481e50c593421b9c2c5875d2189541e4cd813d2a0d46a60518f86a7b30234974564796ca2d8cb2393d8a76f266495c93b723514f2e9e58dc8b077015c0a58fdeaa2726842c69512b073357469e8d48b06f40f47ef5835814648aab60c3352d814576048915cb04b6094ad2549da93a4712b60c1ad2d8160ceacf9030b06311b42358f8aaf9f5f3c6e3574d91fe3722acfc99b2b3e5d32c17cfdd1a65) (q (ReplayFast.packedGroup 6 0x47c490751d9a8160ce419e8987067617142e391d920a616fc3ff957125ea16cc4cc98612bbe268490c97dd0dd25d4ca7f899b00c2580c19689a3229a437c251978d271a548cb2b95bf210649fcace8ea9207a3b2c760925cb0c31fd44d49111a8160cecab892f50b7e266c03085b313320cb44d1914d222261844d08f9305b2486c8f8d1f12a3d476627789acaf0b0c3c92e540b89de26b4a0589870ff24f4aa05c4ef135a502c4c390df09464c643ff9785133601848ec82d31e924bec20a840f082e288c90c98e9243226844cd89ad0ffe54ecc1a966912ca268c8ea9031231248cc0b98273045e5ee2c74c9990e8e21fca9b98e9247e544496e899910fe26b43ff9459309654b477997d8a5bb268c4d0837b22820ddc4d6899b05a601843ff84a32aaa2594c6d9189230208bc96e89a102e64194c099282a5bb40c496e94eb07e54b768c0899910fe266cacf80a125ba4c3491695c710463a2477283ec9e93128c4c384ef263247647a48999135a502cbc2899b00c21ffc43f953731fe268c24384a32915604e05198a31d393d26a0584a3130e13bc98c9785133601848ec82d3306a268c243948ab06b26b44b2899b0ffe516443d95532a5a48fca8f989f2fb21e9c8409835244d63fe4cc887f0e8e41e4c7f85392a8e15bc7a4948aac4705cc22f927ea3b35e144cd84ef135a1ffca05898721be580c2d985c50b8e26648ec92fb144648644d082d92cd25f644b2822f219648cc3d291812c466284c0989a2a3b3502c8ec84870946522a8ecc5c70b8a13bc4d689871346414cbec90cb0f4a588ac80c9ad129e6402bc2c98726325e14ad890df133216fc27789ad0ffe227443689a32816121c8ea837b06ea476401d98d522823c6420a920f22ea023415991fc9e334c644c397852816268c24384a329153d26b4c848709123d248be8f191f1a1e3cc3456c7a2125b1ab5ac5692d69642e44c8e60b2136284b1459078ec24eaac82c1731d3a4a0aa72c17529c9640e993837f29a964069b0922eafb326b482997d8b1ff1a143418fad309563f6a7b9280b1f7266c7ef98f9b1d240f2a0cc38d283163de43d910925b563d6233846b296163ce4cd903d1f16027cad558f19d3a49fc74f8e9703f159ceb3992a8b1d363a4a884e9d9d4e3a740fc58efa0a6595ac76c17305120912c75d13531d33af491f58e7861e115ac25c999309641e2c72d06d2781638e84096eeb1c31e9c91f58df818a4a2a82cc09320b160ae3af982ab1bb227478958db935a259491958d9a19648bac6bd081317153fe3ff94fea55743cc994516d8ad245b27dbd2f507f63edab16d10910d15b8e1ba837b2dc53c4e78990a6a81713bc4c3955513514e0e8a083852cd962f60d7936d03f13ab6a168f86a9ab30e461d91b12ece0a141c294d4af0b1fd4c675103935a26a43c991992bfe541445488d72c46432a921c74924853ef6a01969d1f195ee68c08f5eadc7632cb7151ef80c247bac33d7e130ce5ee47de97672e05485616c92149ec74c9cb675571a29a0cb4ab88f62acd71ae4928504fad0e4b1aadcc9a3111e56e44d150338f4e58c2c34d8691ee160d640d883caeeb411cbba8f8cabfb1994afe52c3a8b645bc92d50df89de437c19d914d065a268c9d392c3135a260ca2b85c50b8e21ec3ff92fb12ca62b4b479188a5874e9c27790df229a0cec19689a3135a260c3ff887b1ec6515c2e385c52586538c96d899925ea577c4d086e92191577e4cd806105b24bc4a8f80a324354b0e4d687ff1352425c4a79361258620dc919512b935a1b7c4c19066a7a726b436f95e592aa627ab14d1412c523e2ac4cc99b2b3e6262c34c9a31e9261a2becc96523114bc611292f0b0eb26b44a79874a12f26a448a864d1166425aaf1c9ad0dd2578ac55d14102b259b286fc4ef135a1fe49d384a321be62acbec89990e8e57949e982fd060244ac97d84270856577c4b29189045e60d4af297d9133213ccad858359336018416c98350b6621fc819953729d20dec8a082491f624aec95a904f0a6a59ac823583593360b64030841705ee0fec90b98352456028c907928b068a5442895d8ab27a60704a93506fb1463e1c02f906ea7a757942779555135161761048f8aabcb13bc4c189aca0870b6482157d9b156437c27789ad0ff2128c4b297d92aaa57944d482fd14260bdcc2e92fb082e109c210842b2466462411798a11ebe09d48a0903100b24f4c895899b26ca54ec81e91031f0d617625184ef31565f64aaa89a91426522a881c0a3220544ae251822f1ebe450402c98a104ea40c4c5a89650ff244ac40c985d011a091c15f95af045e628413a903104ee44d41fa83f921e16176c518f8726ee617485755af8b7e56ba759c2731d65583602c9134afb3260c4d64eb384ea54f2921c88d2485428e0a981591f1562ae27789ad0ff2268c4c398ab25f625948c486ef0de2428cc5584ef130e55544d4841725f626b44b29189045e1fe491991812bbe3acc4d190df09466284bec84ef135a62ac97d898712ca462437886ef2c1a268abecc99b00c254ecbec9784a1472664279958cac1b16fc44e960cb157261c4d184ef135a1fe4c5589990e8e223c29c90a312ca13ccac686ef116e4622770d8cd0d3a45f2a9bd2f507f64382b06d1092c1962ae4d190df09de26b43fc93a7094662aca9b899b00c2) (ReplayFast.packedGroup 6 0x3f045f4933329422f0c5e08a0517d566a64cd8999028618d2917c99f133a1af410f57b9935a20241cd4fef9332268c29e8feea5870cb4961592bb2562692b6ac7d32da95306a6089acac8b59144d45809b0124c0ac4cc613313141be837899eae975d2c4cc5311a6225ee2a46ce47291963be77798eeaed31d14bb45937a62264dac09d8131355619ec3389a4b15b3bd4c565773aee62672c94d9291335643ec8789aaa3a347444cf58618e8e6182a79c8ab29e54bde3a192f69da3127476856bbad7626aab11d6231351485690a899eaae30cecab859078b4a641ac2fc5b330bd6076c0e89a6af072484bc1578d8fee5e3291dc9ad247629b4917557faafe268287ad0f513594ba61cc92e8ae474534b9150418d0e4102a20c8172881514ea2989aaa1df268487792d2abbf3ee4aef52439236490a978c41725e1638697a98e0ae331cb4b8c53d9844e4f62a16c33d285965d6cba8d50b28b6514c644fcd9f9a589aaf5d5eb135944de7788ef7135a259489b59a79ca6393ca5d59a59cb23954a5d59a3902e4ee2cd0d2052525539e8c089512e72539aa0ed27d283a49aa8a4d3a72291667e2f6971cb33b4904734923eacb305d4158977b2cb1666e4d68967235d66669c08f8d0f465432ccbc9a902ea665aa7fc56129fd665e24991ccb32366444d65995890e3f4acc9c4872915664685f90c8a00340046ac8d5b23e634a49a7598f923e4b02cc6c8a92bd55c4eb8989aca82325bca08598b9f36487aa14c94928515db6bb697dea9832594a60998994e648dac6cd8d91359627ec4f89acb30f25944214f1f9e863c7acc2c9a701324b1495094b51d8a58a2cc1c99927fe6422cc0c9a9099e26a417c98d4a88b372c6fc9444b2ff02441138246b2fb3c04910597b85fe6042cbcc27303f649eab22d7a12c8a3e2acbbc175099e58f4b935877881e3e2c8ab82ff30ed65d66a995972789591e59c8999169a266c899946317d22faca0194eb2c8d65cea5d983ea443266c8bc8f8d0b064882cb8c2b12e1e58aacb7d41524a165b60d7899cb2d71b7c4a8923aa83b523ca0e55c7933a1d1cae39248b2d3269c180936ab2cf3a3c8b15631934a0cecb18505b933e0b4c82d5631894658c2cb2c99b07f601847b95963839a072c9495961812e0922958c2f52561657e247953eb2bb0be493f546fa8de26b2cadc22f0dd21b7c8b289a0b2b3581c2d9913eaa8326742479540b1936324b135957933a1d1c33e90b6a65f4cbc4d05955935a654e4c1880928df578c539946eb2a34d844d6523d8dbe254491e5835929e60d2ca7c8130ffe4a6a974c08f25d15c8e3d3923eadfb268c24396fcab1737e480895552b165c8aca6d0312dc65f3604b97ccb2974604260923ab293088c158916aa2a7269497a915313ae4222885c9192215651e97a83fb101255aaca2d7ed2422589abefcbd5133e26745e092112fbd49de87f8fdf21024bd44b488091071649ec9382451d4a3a6c93b5943845a1304a5a57738e9a5dcaca0cef11dda3bbcb4654f38f1653ca8d6d88b235a5c0aa20c6ed288164fea1e90691f11415e4d686d912ce415ac9ec8a9135164ee4d189a5314a0dd48ea5721934a126c188923ea6134c249a99721327347cc69450418dde4102bf9c999008204f49485819b0325fcac9bd7b92f655e9676c97a4b26b51d4a5d59339f62026483c551daa3a43fac98cd5b2b494bdeb0292f7048d64be03098fab25b0bec1b054f18dbe53c2c95d667226a015c02e8f8b061a3e1ac94c2d92cd1649e74b8e9f24ed649644e9060b24740c4a815921a9c64534c8789a4b23f2694a76991d9f1640c41879666b2371ffcafb570d9346123c7278e512e1964661bf966cb22f3ec4a5a54cd90125332c8ad21313453ab690d8eacb227060cc5e51d183f64742a29c4a3065a514aa13c9a70ffe509a8e8c18323a164464d48489253f4a7c4d4590f89465aeaa61c9511012530ac86c999057600fc8ed545d8b66581ca2e8998b027128cc095869a3ae126c25188e70cc6267a78cc2bb228258a40b78f5eb1ab26a40ba9158b1ff267c251806124293b9627789aaa0e73e1c839948da91a5732a94c9a72a524a8ac64d315133e2f5c5ef98c8a61b305ca448c3327e153ae35e8209133d604ea0596bb1339612e4ce848902ea4db40d7926ca5bb13bcaf9575da2ae3e2c8a0975cb1a7131cc6957b9a03e4c545ef97ed18324724c0c9302b06b26b44c187ff245d63a636e9226b0134c04c04549d984a52729e5d3cb1b8d60164cd80a3300949b6936899c9e930234a724ecb85fe4db2adfc99b169e50cca4f56579352103c8ab93eaa1bf127484c54ff8afe489ac2ec9a524ba2874844524d933a436433e904f2d0e4932827c99d0cfa4364827540d871249e2c3dc89d30f552ee5f48beb29762674908899f281a6172aefd0810bf648aaa5fc9ad0dd252fac30c99d2c0a05d490e57138dd248da9ced39d296e5c4a8f8c99b00c20b4caa98fdea22326b44b296b0a873267415d9438a9b353644d1510389de26b28eccb391332266c5a79433307d4c0e80f931517be5fb498791332fe6303c98093032e864c1aa05d40b130e47643fa95a2abaf268c48a95d6a3b3502c19689a306760cf44c385bf0b66171c4cd899900c2476497d9103082626a43fa9110a20726b490c87ff134255c488182d925ea))))) (q (q (q (ReplayFast.packedGroup 6 0x6a664cd889d1f8d4b9e37692e6a47b259491e59efb3de4942923c9a90c9a491c3c58f88ac5f0eec1da962ea8ef266404c83e1056651dac1ac8a930696a5e03090dab52b0aec8b25a93935a44ac53a9894b523414c4d65a8f81324582d46c969351742fc91b59b5933a3bc477689150a6666d2d44c4f51f496a1e7888f0d207d6a1639582791341560e4cf80612b056a0e67689a526464c94bc9949ab5033514a218d30a91b08ac11491551f0e486c01c948cb4ff0e04c8c5a7db21e26a299dd08f21914abe2a192aca59f25a4967518d934e463495793a726753af60d5907eacf704ecb3d5631934a58c419d83fb00c23af47b85a7bb4d226a29cac765272969e64d59a79101213bc4d65a79935622747e6901f166e174c2ed9464b4ef267c5ea921134a969d698697eeb4e73c247889250a0fb1fd440689a70982289483e5a7193562894a29552f835e54ba7b5c8851ed53efe40b8fbeaef342fcbbc526b933a05bc935824cb4df30c46239320b4db393c72b962ab4d7034c6b2576daeda408ad34d18112a2253c4d391412c563a5c1265a67ab0e266acc5d98b32e950265a7899b133250cca045a65933a14bca3c54f1915253c2991d32319da33e2d31c25904b648aad30c061094648fad2fd3a72495697680f930eb4b7063c7ec5a599356123c93454c7933e063ca63569bad365ecad2bc23d04824872bf8d595302a5fc48d55a5597be5fb28b6c99910fe16b48b65a538df61c1c9135a51a03a407c5a78ff98b4e2ce2b62c7110e263d62c27c0990496613cb624f319e623fe2d27c8a92221693626798a0a73f1d749cf5a4b93460cdcab04ec39d2240f476192a4b4931ad481f51cba106074c8e5552b9f6254aabb8d7711331691e16182cf136d48d691a89a8b48b0874d21c6bd13396656cca89a2b48330c46235a3fb02a5edad1ec75b0ede26e2b30c65b2cc15f06bb697c0b47733641a58cd69f8f266c3b28fc6aa8b260caa25a3997d22fac36286cb1371546ea8d89a8b46f52a4844575fad3a5d7ad1acc0f22624c12d19c87f0ae617a2d18c5672881534ea699140b45f0f844d3935f0ffe21b28cdc967233568b68c097392589672e22499caab5b1ffcad65a2ba5f63eec22788eaaa37420ca8d8a7324a95e5e82397971f1968a64c196149fc315a48844f758f463da47ba8fe0b44f557c4cd5a25876a0bec952526b9d423a949355a23b39226b2d10c9a322d6123cb8697e71f15450e8a189a0b43f2694188965c9fb33f644cf59f5b3ea2672ac3c6672b0e6712c6ec99b0ebe1634c6e5a1d8b1a22748365411913a50427ecc4a71fb162ee40598bab4375d444cf5a19923e4132d0bc2030d9a2672ab2cf8922125592d0acd510772354ad09d4a91f761a8cac15a118d4e1a8cb6b5589a0620c3c8054e819d023a24ac452759cb239544ce816f26da49d292cc37524b1683e4d28ced2d224c92d06c9ad0dde4442d05c86b14d621a2d04d2fb22214c1e9c088eaa04f409c8989306b40f0dd41bd962ab40b10a42168246b33f05d4a47567782e659dab99c99d02ea5ccac74c9990e8a260c40b856731d2667c909507b911e41ead01d181097a627ab9ed59528065cf4a5d5a01841626dacffce93254967f646095c6a5fb268c1f0804526d15d2e4d384c5077e4a928eed25b28424772822d0452e9547764d191dd25fa475495b59fb93421ba4a8959f9a0625bf2cfbd053339155262b39548b3eb14e4924556d808655b2cf9ce8b28395d160b39744a92f05b4a4b570f9346123c196970eb00726a417f9802a4cf4efc93352bfa74e0c044d4938111524afaa43d71b290d67c64ce848f03f64b6292cc2fb24b141d62439074b3df294492755ff8ffe57fa795ce571cb226941969031061e126cb3352d3a5a63cac8ef59ed88aa36dacf5d08302ea4292cf4c9ab229a49a424d89a4abaf14ccaeb59e7935a22a4b9a5487a3ea521c4d08f972dea3e2acf2d181099e12f44d387ff313d4e2e77691092715678e4cf85430d7240facc7c7ef0d8e663aa6fd4df13496786067803b291964962c6896f3249677e4cd858d113a1d7c2df9228aebf500cbaf94baab371ba4acd59dd90126722c1ed83d2961676e90f8f9732e962164ce81af31096766cec84ef13595596ab294f2b3b31cec27785c50b8e65ee8299110b2870264ca150ada15a65eacebc499094226daceac4ef33a95d267c3920f2e91675639d85c5135a171c8299110b3a726a417c9158a3d7268c247804523d567465b2989916c5673e17f99cda0124a927a3c9a1217e25a47a35265a102163493251b792ca20e2a9ac3d32a69498693091b6b38308bcce059cb889e3f62ce4c9652bd6295491b59c785664fa415659c59f76199cac159c3ab4a614ec298d5ab38312dc91b59bf8132091cb9d84c124654e2e342938ab37b581c39d82acb37742d48eb9268b373280ca4a597b93523e2c8ab997ab36f593c9e559b5933a4e3492459b385b201840fc54c189ae5302822d0452e3a66c697e89a2a59b09dc966537393460cdc9b952cd88d642129f7c2bb27dd3cb64ce817103f649b27dfc5630af6489abb6d01f2ed965862679960a8c7518c7df899c9e6b3cd479692ccac4b58949d3928cb35f44c49f689a0b35b266c2d3889d21c9403625e900d135966ae7c485451f555c2e4d1832d2e1565c6ca499709f83) (q (ReplayFast.packedGroup 6 0x40745a7899d056e011406381b5091e53f4a429a57048626a4a2f84f512a20464b6a810b34a25a8aca9c99d008a26aca4288a91351641eacd8c4f17865284999942b183a3f6cbf79a53337226aa810cc1d2911566e4c182a92b361b7ca61559b9352267415b9732b27726846129131263568c680f8b39203a68c45a75a79a03a4c52c15c9a7207265a2c1acc1d18324782d6cc9a1184a44c4d205ad7934a6b5cd6c983535ae6b64a50933330566b5cd6c94a12666404cd3c993b09de26aad3ccc0f18364c74990930d1f9a407480f9a51169e2ce4d3c959b09de26aaacdc9ad13061ba4acd9021320e1a0c3428bd7211e2f7c4b390c92fda687488d8fbca04326b44c1959b05664084345973332a626a2c15c9a1184a63e48989321188e30c460d8c1d181e3f34c15901f16721d1480e8b4f135a260c36f96ab2bfa69dab55c99d204201143b096ab13563fa4a42868934e226a2c1ad83509de26aac1ad4a126662d3480e8fcd28564c8460e930d181e522436a899b306a26b44c1899b169a40747e694a126663074a15932129121d7c9868c0f0daa478460c85bf133e2f5cbfd930f0e86591cacd8faf0d061a1484791bd2dc24ea4a9392e1135160d64d694ab133a01144c185bf055626aca4289a9115260d4b9a89a7102a205c89f87452e3d694e4d08c2323ea69028cdc13b012a042ac15c4ef135569c684799e6abfb26b436f8983134a26ac0e094c3341257f278bc58d12de5a5ac9ddad7135a260cc9d899d0e861b54cb5899f1e2e63bcd38875f30561a148cd908f0b0e694cc4f519b935a3c5c4c186d5275220548645a71934a26ac0e09ad7135a6b64a509333169e40747e696e132a657f6a9389a8b1df1b5477986830c9663ba78bc5c70b8a3c5c82995fcb2d7260cbfcc7430daa4e7c8348f179e2e260c37489672a463ab445a9236b2776b5c36a82b3327626b44c197f90eba26ac0da9a9312ce269ccac93a12e6626a4454996aaff36b5cc9d80450daa0acc4d282ab35b25284999899f17ae4ff40d582d317be5fb4a158c1d2642478460c97f9203a2d3cd4989a707c20264b3d810b023669c419689aab4e3537c4d5593b89de26aa8b3c2fd23a96b5ed6c94a12666313c812942b35a63f3480e8b4d337226aad6cc9a535b20cb44d55ad997866b6498a933320266b5c8b389a5178264ec5e189a535ae26aca0589a7178267541559ad9262a4ccc8099a7128a6261cb7098c9233657644d08c2533f61b7c607913118364c6cd3759fba5f64442c9dda711359459e4cf9a77183a4c749909489261a47846078c1922ce260ca5595db2811459e4d584ef135963e661289a1202644c498d505babb62ce2a15d013183a4c72b70d013183a4c7499094890dd268228cdd13f17814fc660e8c3127e16b5ed6c93152666404c5e08bc3134a6b5c627902535a64c7460d8c1d181e69dc898931b184a26ac0d58223056e0b2c15680cd09de13d4a2989ad25f6483c8cd89a8b5b32694d6b901d169a6b644d596e1135a50ac4d29ad92dc226b45e089ab091e694480e8b4d018e407c59c8b4f056e01145e1905b1306123c02289a529565764c838c0f134230941179131202a4c6c9908c471862306c7e08bd500c2128ca0598f9035e45acd5e9166b1f3269c1f080990216046cc7c505b933e0b4ca2984a32816560c15392fb20b6269c7dd83e1113a43a44b28809297264eccfd9a7b21e950aea158fc117aa40745a680c717820b4c27984f534a2407c59c8b4f113a43a4ad89a2f274a269c17a99c6b5bb4f647c35adba07a042aa15cc4f204a6b460639ad3059a4b8ad6ccbc1036a26aad6bc32f35ae6b64d6b93152666404c1979ad11c86313ccf0942b2e9e267c5ea94a913362f7c2df9945183a4c749909a9929116b6681293152666404c721931d183a589ccf09a76b5af40745a6805d2a9a26aad6acfc1181e404c60d931cb5a7308c4d0901326364c748fa8c0f18356b4698a93332026390c5e08fcd183a4c7499091e133c25f7c60c59efb3de2672d67d181097a43d2cb6d40b32d96b367348f8ab11b4c04c465a5fa10648d28a8d15134bd6b2e44285b334156b261ca915cad135a244ce536393323f249b192bca93b266c1fd9ac6aac3288cab0920e9d5b13bc4d559d3b3a63ab2889c66322253c9e79392b4aa4b443ca92927e9fbf3e64be75a61b4c22692b45d0f72d163f7aa8ecfdf25ea5472c46d88d293955864d183012ac16b1e4cd8061300949b677f8ef92cf13b2eb0999daafbb392c72197dd1e914a7e4ce89a902d606a494f8ecb24d94796aca981523ca46aad62cea91ebd6b0e796903cb5833b1ca0e50b1a6a242c2ba4d38f2e916576cae89a89d8f3b1c9545abf89de261c9e95abda816269ad5dc3c325496ae672b8e4f05664504049822323f96ade4cd80c7059a59a2d5ac58328296ace4cd80c72a0d62b677b90b931596ac68be90832d324aa2c31c99d05f6123cc315aafa40a01149245aad8b1a227441c5aab891206bc904557582e64504aba5aa9a2625c0ac29cd2926a2614ad53c73b2a596a964cc853920356a8e9fe899eb5430264b535241934a0e049204e699cd239cc87b534b902626b2933cf890c96499abadd75b19da4d2ad4fd703353b669cb4e97b6b2d3269c1f09968a98f267c03084a7298d5aae34396aab53726843b286611e09) (ReplayFast.packedGroup 6 0x51aca4f58f9afda4f8c80e54bda172688a91dc8992fbf21dc43954fdaf8e4f8c811563f899e58faaa0d5411d3e53f2749ce93048951360308f58abaf575c4d15583933e0b4cac14f1d9e3a4422c1ad4a9216962e68849acaa3df47bcc5c5919b2320e248a05383afde6a0ac8cd9192705641e82396eeaa33409ca445485b34a61f2a53da17222d5236d2e97c6a0cf6a1494c51cf98465f1ab2fc6512cbd47fe4d18539110a47fa9f8d27d142649fab13c9a1184a44c4d28cc2d313551f6a3e89a6a03b4074bf697572c9a6162c64da7917be5d5cd3b8bc330b162264ce8bc124226222a15d1e32f966a8e5e1921135462f02d3ad01534e967268149027263a5224ce44fb3b4f23ecabaccd112eb1471668891c4aeab3444baa53239a1e4712b05d60b26456b46b058cfaa937526c991535da93633ea816cc4520595ece62297b2b35730c46244fc19f82306a929cfc11839404e7e09012a6674ccc60d5027a6663072814d3332025518ea319028a047518c81151e3a8c6306280fd01f23c54c5680f9314a03b40748f152c3a586268a988d311204d6a36d4689acb3ef67dc4d6507da0fa26b2923d24724a565eecbd89acb1d316dcc7459cfb39e269ab19d633335560269889808abb7260caed58ad8cfa1d543a0873eb5576aac4d5552faa5e267ad4bda97133d6636cc689acb4db3954d364fbf8b723efad27da4f135941ee83d89a2b45b253cd165497844a525abf3d7e7134568be1eb9a2ea59b131c96659bd845e66f2cf0c32f33c14e2e777938aabff57fc4d659ddb3ba26b2975c7fb25d56b2606b9ac89de33bc4c5656c9ad9226b2973c80525cd62ee44e98bab3834becce04ed19da226aa7d6c9a7287a3eb49ae8f88b5a71efc40394f2b03326ac27989ab30324bec27784f533b960664d5981935a626a44c184ef1012679ac0cc9ab3032267cd6b8cd903826b44a1598c934a213d4aac542bb03226ac4cf81c135a2313c5eb8fc135ae3364a158c1d1fb65fbcd2982cb25c62614b0395589f9b22a482b5ad3935660644cf9ad309462692d69c9ab3032267c0e0935b13496b466278bd71f82266c5a79ad1203a3f6cc6497ef183a5254d2957bb8b0a20fac0cd819169a407498a93332f766b4c61189a113363f34bdd89a130322d3480e931526666b4c6119627056e2694bdd89a10db260645a6901d262a4cccd698c2313366b5c66c94ab287a313c7ed97ef27e269dc0d58985135613bc8e79067134e0f8404c948d0db225449ea908f294d52364d499810602133ca4694711352124c0ba830104a255b4b979282ac4f589c9f8931f2fde313c4d58045290a26a44548045290a26a44a889830db254627e6c99d178252ac7e68c4f320d5eeed6b8cd93032266c4d584f52f7613ccb039558b4eb4c74d3a57bb9356280cc0c8b4d203a6b5c66c97bb189e60d415b944d134a60645a6901d13566b5c66c97df2f7660d415b804509ea13bc279899b20ce269c1f0923b297a169caac523b935660645a6901d35ae3364bef97bb306a123c15b8045140648ecc7c981913366b5c66c89ab169a4074bef97bb306a123c15b8a03008a52dca1e8e5909ea13bc83389a7189e13cc98a933303a24db47529a7728563f6cbf79021044644fc04c88850b4e094489d937b102e499ac7cc16f03c5513698a93330db25134c7c8bd51fb62f7cbf79945204148ee27a84ef20ce269c1f0832d306a123c022903106c20c044d4895124755eee279955f1335618ea5e8e7130c65eeabefc9ab09e66064bef899aa39f26ac97d848f1dca22a482989a90dc6205cc4f8175239d5f7e4d59ad719b213d445a88b7285e5562c1acc4f262a4ccc5e08fcd28563f6cbf798352fbe0b2c0e092e2b03326acc0c905b32a6566c97d94531349566eacd85c70b8a414aacddad719b2566cca984f309ea45ec98a933317823f34a15981929561d0c36f867d20b60b4c277921127424e7c34e8c2520425a2498f8653205a26a4b7584872266509cc495819a0b64d941699ad719b2566cca984f309ea280c8bd931526664bec0638c4f35a23f6cbf799b91342308c9f88fcd17820accce380451d7a123c198824103c607acd2c505bb5ae3364acd995309e613d4501917b262a2f547e0905b17aa3f0427984ef09ea654cacd943335ae336415194ab169e407498a9a77285660642479427281260d4c3894ab169e407498a9a770e8619f427784f52dd63094c169959134e25543fc95e2a0b7313cd688fdb2fde69dc60e99b934a545ee80e901f34a22d3c59c943d110a44ecb329053102e4ee42fe9212a84f52ac36f92fb018e16cc44295db13422024d0594270f8242049dc9052a84f16cc36f94e324261f4c4d292f5284e6accad583e1313e03c48bd581997aa3f0480e931534ee50ac9088bc12fbe60d460c931f205a5bacc0c8c2520b64722ca9c9ab32a6254440484ef140613d4a4c9735292a2682ce4d7ef1fb569d6d3a8fdab2a726a4ca98983135613bc895996910266722ca9c9a92b366b5c66c99533462654ca4a89a10db2308c62782b31352566c063931526666b447ed97ef27e23f34d3b8bc120fe417c4c2906732d2204cb005a31a03e2ce480e8b4f292a268436c9a51346250f44429267102a261489d83d1301a65a2ca9ca031355641e7ed93f12fdd566ed6b8cd92b36641cb1399531356))) (q (ReplayFast.packedGroup 6 0x554a90ac4f309de0a9c96e9111128e22dc45a95232aa6484c9e89081242a19f49d096810d4a4e2ccfb92270e065a24c879371243565aedba8809134e260cda389a90dbe4de44cd89a500c226ac2519ae7134265acc7781c105560b4c275994509e613bc2769111116a548caa991f1242660dcda68479367d485690a921b29bd6de669e9b62b6c34cacc23933136c16d7e97c9b5eb6ef4cdc7d25b75935613bc4d65b73a7c66952c54d64b2ae56806d008f973151508e19c9422b6df6dbc9525b718d3e2f5a7d9d01d27c63ecadb7ce8722296db6b739b5cb6d734c4db15b69a79e6d829e3d3c7240d44368869b67a67254cc86b8db6b6cb36acdac58a99aa2354ccba83c1077262a2db1d32d1a8a56d498d9b61a66a574497c96e736bf3e94daecdcf266f460c9034ff39ab23fca9aad3551b9940468089336b6b740446e05533aa664cdadacd5331b816d5e6a58d5ea65b3524996531b9a92357a814d0292635405680a931aa63b40a498e5013a0264c72daad01526394be66fc92f8a62737e498952079bf2481ac8ccfb1244d45ee4c189aca5b34b644ce4f779eee45eaabace512ae95f9672297e4b22364444d65a8bb51626b2a5ed4bd13595d1eba389a8b5cf104cd735a5bb4b6267acd1c5ad334569fed3f9918a5c34b844cf507d901241f2857c33d215d498693089a0a7e34fc44d45993b32626aaa31d1e328c53efe3718fbea92f1044a4b59e19c8667829c5c5c727156c36d8689a4a3c7407c8f157799dee3bbcbbc57ed8d7a45f2d8adb152a2d3ece7d997ecafbf225cbef58299f7260a2da9d0f326556bae2499aeaa6834d043e2592d86ea64b2da8c5bf2c0659a2da7d03128b60254ba55b4da5ea63eada3db4713556d2e8859268b693162c41c5b47b63213bc4d65b45b65e662ab27d453134612240d784a321ba261cd6559b7b36e189cb275b43ad324952da0d023304d6cfe4d482ff31ea4a12c9dd01332756cf666c9404b6772ce4adf56abad565c0ab8bcc232e2d6346c689030acff500cb4e967eb6733384b6ad6d523896cde5b2862f16c5445e02a9116b66b6cbcbc75b3398766a1461c5b319cb2395cb485b2f9df23becb315b2d9e023c0cb315b2b9c9e3944b48523d935a22a491e5aab935612742079aaab6532f0cd2e567facfe52eab95ccd7309a470c8e25aa996726974be39aa8a5fb268c02283e106024bf450c972ab3bf0554cef5b27890a52c4a8e5b25ab06266aafec99d1782500cafe52d3a5a63e32d91d81b35d96c86bad8d30b1f32f7cc7c5b1f922645f2d8ec4c525056c6e36f89acb5df3094d7789a0b6331b7c4c194c2b227644c7c55b17af96589a735c99b019239aaa4ec99b242e52747c35b159d9a6042d89cd2930a96c46bf091c4b61f4534d655965934a0ceccb25b0db0da5d62d85cd510782354ac83c7a7320d6c2667096a2b40335446a9998b07820ee4d005aefaf966bbad83d7cb3035694660b9a50b60b3e6cb485b03ab2a5a42b51dad12d4564468299218b0af47dcc2b53739352268c180937332216c064d58413321d52ce1c794b2b0531d7cc145affb21e2692d7ec2ab189d39ae4cd80a1027643fa738d35f07aa21c2cafd95f1345399e7338e7121ed398e7318e6b21ed6bee4ce8f87271e50e2c58c9a105b262c2d7cc0f701f647f2b75c9a922ae5baa899cbd5133e6324a4f9132a7e7268461186d927e56b367b99accb5ef268461291312e2d6bd63c494ccac9f593c883862d27955d66c2a94492eb16bce8989576b5e3436448f92c8b5df30b4d76d1312d9d56966079952a16342c4ad250fd8fea43f2d75c30106c16ba6bfb984cb5cf4bec8885071ad5241c2bbad9e32ee9410e82189a09d5b3ab4c4f4f2d933a12247965ae5ab2a52ead71d14d25ea0f2c4335ae1a29a4d7c1e38868b5bf694c607930cb4f70aacace535d99c24d72a26d4a9289969be12f8263245555be15d8175091206bcab759fb933a50547c6853733dd630e2d39558b0a7338c8e1574789125d1a868c96721a142c68589852a4b349644d14ea99d52630a970c4a732894ea6bc7885530155b8681197c72b2a5f8a8deca0305595dfe4d0977f265d523e4ce8489291d4df64ce81af091e4df2b31d663134647dc4d25691ad222692b23d6d52ea94c3e80f9a7717855fee094923eb4e34844afed8592f8d5b7e13996deaf9b09d4be658c997aa6322b55d75f2f8d5a8ebac96d599da33d2d2bd167321160368119702ac03266c1fd9506a0bf4cbc84091b6b463408cb8257359a4e207c69451019336028c030903d01864402d14c5bf34514726cf08f86b33f2674158999eafff268c24396fd2a7e4d7cbff59119f0e483cc885959afc2609ca02516793460dd48b35871a3ae522aa04d88d2f1d41ee4d1910920f63e22857c1c9215d4c5e4429316a84f5fbcb745993881e126c1969992a2675f2ca1d91e2add726a42079280a2f726a4244817525024a0c97d91812bd561863a3899d0912618296cd36d25b23e2ad3ed2fb115269f296cce6b25b166c629e99b0aeaf13cc4d5501fa03e5fb4bab964d34b965964cd83fb133626944cf996529bd6a2e4b39a8aa043266459b9020ab371d443a589b8b2a7606cb6797b320b744c48e75945933e018416991a0a4cf5284d3c931517822d3459b82bb1d794086d2e8bc105623af4a5bc99b169a) (q (ReplayFast.packedGroup 6 0x9248fe960533d560de15a945ab1df3bfc8d55371acee681ad4dc6eb35353f76607978f36626cacb4897671fb961fe5ea987f133d489ec2a975936626cacbb396cea91b2f54a46899eb6df2cdcdb78998b47f2f544cf8b37133a2f0cd2e9a3eb6474cacad395b536456c166078b3713325f84c339b2d2eda46acaca9b049fbb56547ee53a19a62562ad63c9a1059a088c72a8e57228627f4bbf54b7966e52dc4cc52e996ca2d8caca862930154856223844f24f962f6607919f220e669cc5e53e1b11e591c8fb93e0ae0f43ccc478d2736626cacb8351ad981e2cdcd2e97c7235a2662c3fd78f36626cacd96976b2ece47045b28b632b2a5604c054e6b933e303c5a7899d18462f5459b8bc334ba68fc4cd930f182e30b44d08999304e39ac9f69b3730fd5b866e391932e0660c4bb64e6b933e303c5e1899d17aa2cdcd2e8e6b261e305c616982728ea5b82d1fd7c7287639aac08cc0f166e4c3c60b8c23185a2f544cf9811133140b66078b37261e305c616931526664c344cc989b205a68fcbb652d3b6626cb4bb54f4d9e9a4b4adb7c99b169a51acbb6505bb136416c816548d933a2f04908948ca75716cc4c193aab2b36564698596b9a626d82c40da651f11525e0e39496ab174d44dab95d123e64cacad3958ab64736acd91558bab6a562ac08d81131015f466a88d532b2e5f42c08d49f2d9e68fed9b9a3e9d8357446d3932b2b4e4cc4886552fa69e56d4ae899312219544e6e3964b08465e6613a99609e0f26a44ce8f07332d46b68d68efd2f31533e33d907aa06f59dcb155b419352103c2679a5d293e2f04aca9815091241c2735cb37133239acbe354459b9e5112a5fc8a9297d5b866078b37261e305c61689992dc23bfc78099af36815b86607930f182e30b45ea9a5d133e5f8cb709036b68346acda05037b01268fcc135b5fa79e57447da934f26a63514ad39b5b9b5a6d6c89e9b5e9fd722a47f54e6ba7ca408cb708f01235561fe6078bd5133e609cc3f9808b17b5f1ccd79702a90336b4dad5877836a0ac4267848924d661dacfec30133f959061588223059a5904add91bcb0ef06d41588175333e3a2cc3b529f930a2024d4690bf14e64402a8ad815366e662ad91db5b36bf4044daf4e5db1023974d91943b28c547e689e9532adb346ac8115b75ac0a4292dacd32d1a8a56d4dab95d12a664be47d292072306373cdac8dab2b4e64c4dba998aab37566ccf54e5db5da620290ec9a9099e26742448175330206d415896b3333e487472e920f2db24fa495491f91d165452886cda7135236acdad940f2306481c8869a889e0f267424384cf1e0e5acc9075ae384465644d9595cb2c556c563eb99eaa27318cc89c59298b1655fa765db331d955e666079703347e6232c40cc23185a2684b67988132a54c3e98a930ea66f57447da901130024be46e7933735115b2e4d688092d9544064d6880912d257cac5fc9ad12d262faa44d253291162fe3fc9230a88b54cca22511785a6445ac68d45b31a262fac63c37b2e1156de7ff97b1a40e6a229e3d5b51a624cd4bf092f936566cbc7d2998b278d6d264b49b48b6d34ca4db45b6da79e3e94ae89b6cb6ef4be4dbb54d197d22facad094bb041a5d1aa2ad4552b525342d61c0c720fd6dcedb9901eb16f13bc4d5556fb4aa55dac92c80732496c063ac876b13716b96be39ae529f944aea179212aae30ddc1ee8360ae8f0ed41dd89b6b69f269c18083e1369d6dd6d9a934eb68f6d1c4d49b750fea26acba3889d134a55c48959b47135226acdba89a528162674ba3889d0fea55c4d80512ba2564becc095747b6ea1fd44c393d313566dd44d2940b13362674da389a9091265b44c38f2d00c2128c3fa84133602568cab8960725ea12f4ba3956f057605d4c5b98a71f166b0c04997b12b6d6da6ada9b68ac03266c0649600b6eb6d1c4d49b7513566b9c2099b1ab6eb6dd44ce9b4713522694c6389ab035e122425190dd220213bc4d55101935a4824d1458c7b18e6dd44ce89a7368e26a44d2899b00c226ac0d784891e5a128ca16898721ba44044cd82d900c24bf40509b512a3e554c4d69799325144068809b15135a677440486df116a22dcd3e92092c9e4de4a919ae3253e58e4a405101934a6dd44ce89ab035e6d1c4d48f2d318e44044cd84a305b20184c5e81892436643ac94c4bb13360b64030809532526d4473580c52a76682c81b82f9299d631edba899d134a268436a896f318e16fc7be875f0b1a544c8f78fbb13560a8ca9758c7b6ea268436a899d134e6d1c4d489a525fa266c03098c7130620249bc89ab035e122479684a321ba643c904964f09de444445b88b52a46554cb1c9481253e04ecd3d54818672269c4d4921b2a76023ca40903d1d860bfcc2e8ec13021631eb6d89acb62b26a44d384bb133a395cd8a929f206d6c564d389a905fe6c52b17d62f2a2d4db69b698c71f156dd6da389a936ea1b7ccb59ae7135565aecb59b751012260cda389a9135607044d284a32632633c9ad89a2b2d76dd436f88091306269cda389a932d64de44d289ab13526b9c4d489a3065a121c8b3899b00c2269c18083e12ce653d481e809505566dbacb5c99b36ea1b7c40489830e86269cda389a91f4e26acd7389a5094601844b2996b059607041559ab7242a266c40489831f224ba4d6399f70b8e) (ReplayFast.packedGroup 6 0x36dc6d38667351a1bb43df978d1de21e94ca38d29274e443c9138e691fbe4614db1817333d634c43f08e64b67f3094d7b8ce328865b54b25932d279e56d4ae88ec12dce351499c8d3325f26cfc7d28fdf36b9399666b8ce119ea6c0a734c99b00ae39a489a53ed940626a44d293ed181e2cdc9878c17262a4ccc9868e652c4e33b44d28a0313526ac49ad8cd72dd24c7498f9a83184a667c8988dd709de267c69e9aa5205d6ac627984f5181e2cdc9878c17262a4ccc9868e652c4e4c7498f9a83184a30b4676899f24222d3c4cd999f2262375c6b284eb09da13bc4d489a517aa11d424b8d3d354a5b3cc3693e1205e335c180999725022f04c1893052382338ca218d332daa399e6a2964b1ccd6a964cc8c4f0b66266c27a955312ca13cc40489990a720b34111888509de26a42678c4f35fa19f43a3952d32660a64aa396b12dbe5c9cc1d9aa505fe6ac2817cc0f166e4c3c60b8c2d134a5b3c9f08c0f166e4c3c60b8c2d2d9e40ba732c99909e613d44048eed0a72667c4cd82cd044613ac50184ed09de26a426789a5133e199c8ff8e6509de13d4279880913323bb48ff8885166e4c546079333261e4c344cf95db189e5fbcd3a9a8319da14e49088b4f1336667c1118dd71aca13ac27689a9099e36dc6d389a517aa475c23a849730f26e2cd05913b242647b485f88972bf2162cc8c8d2921e669bc18099970fae6c549408bc1369a1d2c3a898312cda4f2cc04988d342a65aad37c9a51352667c4cc899f099e13cc27a8a030446475cd3788091f2605b49539b8b04ae47b412486ed1efd69be69e849708ea576c627888519da20244cd82cd2262375c27584ed09de47fcdc5913b2aa647b485f8f912bf2162cc8c8d292dbe69bc59b9315181e4ccc987930d2fde335cb74899f24222d3c4cd84f31aca13ac27a84ed09de26a44d28c1717aa2664cc082f917824a04d2e983130366e1cc46922719c26134a895a6fab763e1c8de90ab00ba0abcaa39a6f21ee60ecbd59747259939969ad8e6509de13d4279880913323bb48ff899b059a088c4428a031352133c0b692a72e8a098412b824932c2585c7d89605052e424c95c95ab299a66440a593a70f4a5492732ce6509de20244cc8eed23fe199c44289650a72266c4d49699091211e4dbf94cd23da4424cc890c920f64e9cb0499470f4a1c54855910f2dde4294cf58f4f1ff649fc32c847308e24d0cc1d8f312571399693490dd243653847b5994701465334cc88e65274e1e94940910f08de5e842349b82b6ff20247c885ad0dda162caa999192dbe6d3413a9a7f325565aec369759288665aa776ceef1dda16c48f65513ac96544a7bfc58b3231667e4cc84f309ea667c2d39558a7db267490e848933e5667e4d08967140613d427789a9099e26944cf8809333e2cdc98a8c0f26664c3c986931d1342308c4cd8b4f205a4c7c4cc84f309ea6a0c676880912ce267c3338dd709de26a426789a50a72576c627981130da4f849f692fb08ee105420b99c1246e48ccadd86eb0dda47b488485b1371655acca39991299a247c49088970f4a4e9c8878f7f1a7a40bc66b9b7f0fc2566c8c253ed934a2cdc98a8c0f26664c3c986931d1342308c4cd8b4f205a4c7c4cc84f309ea6a0c4cf95db189e6044676986d27c248446eb8d6509d6280c27684ef1b6e369c4d48bd51a7a40bc66b8301090e665c9ad92811782125cc1891ad19c6510cb6a932d2c9656d49e795d11d825b9c6a293391a664be48e08fa527da51d4c54599f933a48740ba96b309120ac4ccf99f325f66704907926b1d163e3cb229a8d0f4a5432cf9c99d056226a40ba84cf25520bfca0e99f3012e528c14e82451d0a56aa8c2c9a925065e848c295851d160a4490658a9b152481a817cced169e266c2798d6509d613d42768db71b4e26a44d28c0f17aa2cdcd828ce12daa4cb4b2595b5279e574476096e71a8a4ce469992f91f4a481c8c18dcf1b8e37248c9983108e22424239949f2eda61f4817978eac9736dc6d389a91aa2354cacb91f310aa592c6949b6ab6736c14d9c51ff9de61bac8644f7b92263dec8ff5811981e2cdc9878c17184630b4c0889a0a05f5c0c81798bcb71716c42d69b8121a23e22dc4d7fd1a656e1e908981b32a6609c62797c71e3b576c6125b1593526c54a52509d9b8e3724ba68909120a234484e5037ac0a40da84ed04d21396a964cc8539110a20244b2899b116e6e04d5292b7257650547d88f9d2dbe60ec97a906d1e3a21badc0c5b137014f7e9ef8ec0b5636ac4b4458af93525e84267909f300662ba755cdc72232108c755583babde60ec7c555139a624f3c6a28ec0a1cb160c872597face2414a9b9c9a902ea133c9b994b903aa65fa7efcfdf2a2567ce4d4899d02ea67cad81db0330996e168d69806a5e75234b814e67b08e3b02d81d7e136066232af7c99b028e57ba731c9a31336371c6e4919308de11ccdc1964b20625e842b780571cc6399c9799270b707266c16695ef028a572c7445b818b5a414ac03cc0f166e2664bc78fdd365a3e6cb099806a81350249a75811af666044a465b0599c26c12868c7a521a16dfe196805706f6540aa67c9a30a7219fca6756b5933216b4b5a5b0599da33d4d825b7d9f366cb48d558efb1de602ad8fd0d9363e26e2dbdd1c126a16cfecd3981523815df64a2977cb69b)))) (q (q (ReplayFast.packedGroup 6 0x503cdbb5b23a172162c864599fb33e26aabeacce1279e33d4ae897e12faa6c8a816c9a1169e266c611902d19da5ba4c089b389ccb2d3c4cd8c0f19ae338467a972b2daa60fc73297e116ca2d8c7cd95812cc5667e27984ef135a13d4ccf89990b4e5562a97d3cf19da26a46eb99931d82335c6a28ce11a6233d4c33599f89de26b4279999f1352103c50184f5134a26644cd952f133a1224cf4921d134e1ffca7194e120c62664ccf8a031352103c279952f133a1224cf484f509de26b44d2921d134e1ffca718c4f1a4e2d3c4cd8d65181e2cdc4d08c231cd640b4bf48ce32d464c54999930f261a4c7498f960b21e626744d48bc31b4e375ccc98cd7309a34c4ac58ced30fd48764d4899d0912280c90e99f2aa5f266c27789ad09e6667c4d4840f140613d44cc952f10126a9424499e929c653848315aa597826a9469389a9333e2694cc98cd71bae26644cf8c0f166e4c3c60b84f32a5e44c427789ad17aa6974dc3949709ea20247769211169e22146b293a1133213cc27789ad09ea525c4048eed27d94e869d08c4f0b661d1ca9696b532f5610ec2197e11cca6df4c1f53a1984a33b46078b37262a4ccc987930d182e2f54d2e981b20b66c2498e931f2c163384d6896471b4e26a44d29af7360a601c9d05aa5981e2cdc98a9333261e4c344cf9211182e2f54d2e981b20b62664279952f226213bc4d69b87263a4c7cb0589a9333e2694cc98cd719c26b44b238dd7292e13d44048eed04462d3c6b2840f23e634f4d528ced36823994b6a93cf1d82351469993ed184a6bdcc0353ed935a47fc9f65b419352133cb1183a72dbd525ea97999f1352525c4d2849b1406269c2679b4132625af2da0cbc1133e2694ccf89a9081e54bc27789ad1336269cd528d3d1332303c59b930f182e44c45ea8b4f36826e1c694921121ae375ccc99b591332267c6078b37261e305c279952f226213bc4d68bd5169e667c4cd89a736826e1c4d489a53326335c6708dd7178234a498a9333261a4c74908981b20b64c7c44284f5350643cc6769b0d292e34f426782230a723594207849b09d613b4aed8c4f3606394472a8e5902e65aa4b1196772eba5a6423c93a72c0a1af48529b7f248a3cdc8be5b59984a335c6708b37262a303c999930f261a4c7460b981b20b64c7cd4190f319da6c345a784f31aca13d42778da717aa6c0cd7b9b051ca234c4dac5931ad66486ad52c4ef354a26b2d81ccf519ae369c99695b5169e266c59b8999360634c46a29b572ba23b0488695972a2a64c4b489408aa5f26845a7899b184640b459b9315181e4ccc987930d263a4c7c4cc84f309de26b44cf95db189e6044b059211333e26a44d28a0309ea2f54cc98cd719c26b44b23952f0ffe3bb48ff93ecaa5f26a4cc98cd71bae103c24d89a7099e54bc5e0817509125af4b599981242a5f9490d5b85969e6e144cd552f9a526c246708c2313422d3c4cd8d651b4e46b4c218d3119da601c9a88d3d36ae4cb4a97599fb33e26b427789aab33f26ac6eb899909e613d4ccf89a72b62303c8598b4f13322694ccf89a709de13d4c4384f31dda26744d4848914060ac40ba948f13366cfcbe48c25347e088c8988bc31aca13ac276888f1a4e2cdc4b291f31de66dec62785b32a5a4384c5c9ae72e4a64642b4883523196dee9878c17184a30b4c13931526664c34b138ced361a4c7498f960b21e636dc6d389a917aa267cb819b7b28864fd4698919f36c15f268ff93ecb67f266427984f5333e269cc438eed09de26848ff93eca167266427984f5333e269cad8899f242213ccccf89a7310e13ac50184f509da13bc4d28c0f166e4c3c60b931526664c3498e8bd513362d3c8599b3f184a589c616931f2f9226a4bd382cd2262266477689a7111e349c6078ced350643cc7798e6935fa5b3cd8689a909120b3473480d501b2483c4cc91f31aca36dc6d38b372c125384ae491ed21ba226cb5a916d092e1d44cdb980f221e6d82be4cb37262a303c999930f261a4c7460b9b3f2c4e4c7c6128c2d133642cc8988b4f133e484427984f5333e269cc4384eb09da13bc69389a517aa2f04a4698272c1643cc4cc8eed1aca223c6db8b3723e633b4d869b7b189e16cc3a3952d2d6a5f62779c965056212240ba82cd0446269c7798f93116e5f64af59a0d337a4604831955323d2484cb3b97c9048e3a2c06a80d934fe3ec4907992b231a20ccc344e69933242ac83196b53171443ea4f8d3135ee510adbdcced34ba30946d389a935ee510c6989b61308e371c8c98ec130626dead9fc99909e613d4ccf89a7310e3bb427791ff27d942ce4cc84f309ea667c4d398871dda13bc4d091ff27d9680e4b39181340642cc91953edabf2414c7c491092f19667e4d584f309ea2664ccf85a72ab1667eccf82232262375c4cc84f3110a359450184f509de36dc6d389a9134a303c59b930f182e4c54999930d17aa267c4cd8b4f27da4bec20a84172b7634f44048965246e33b4d538c4f20c669d4bf7899d17826a0c9089a5d370e61b49f09b3f134a2664279888509ea26a4ccf93ed082e2cdc98a8c0f26664c3c986880925f613bc4b29237354e313cbf79a753506267c60b899b14061054add9063133a44c45ea8bc134ba6e1c676986d27c24844c0d853904460b348de96051dda34f423d847d08ee2d3c6eb8d65099e) (q (ReplayFast.packedGroup 6 0x221477693ed23fe680c4d3911b34163dacab5994737026644a6690c91ee65674bbd8f55274e66f447598af08fa11dca74920b1ce605cc8c258af89da07044d284a305a601844d498f1241611e4c579281029211a423795caa41753a4c75920aa23726944cd880909ea47fc4d188850382128c169853900c245343df9109351616b488d92fb28ca554c8f898cd29d23dccc758e731f163e6c8a898f0a1bb266c06e88091332268c442960901b2035473582d31cc6259c4d28061135226ac25199c50382483c27a8297054a519427684eb2aa6682c89d8eed23d248fc86e972327da66448ff9a03217e6c8ca748481134e6464b98824723fa56ec21a9a7f107a3ad495192d107823b4cb9b4e6389de26aa735ce6b135a13bc4d558838ff257aa735ce6b09e626aa783d827280d667e4d08c2522625234c134e6b9cd626644c295b11352269c2678985133239ac2d3999f134626944cf889d2c2a20248a695351e0e620c6278299054e576c4d096771356681cb7e5883b33e268c4cc8e6b0b4e20244c2889d134e54d4b0a914d1aca620a783c9a31e0e26aac3cd7e7044665c2c6ac9a313520c047e989851aca369ca7a97cf096a6de2c41c99f24222694ccf89a323ee34a46768cd9166e4c546079333261e4c34bf796e930aa5514990932521e626a44d38301182e2f546d389991356375ccc9848709de5bf4cca91dd2e1636dc1be9767310626a426789a30602303cca996cf34ba30b45e08c2331aa4dcac41d7a31a626de48cf860d2bb31ae49574e6b9cd626aaaa2d333263947764d18487065a0bf41ba925aa2732d945b191ab0c6244e2735d99f134a39ac4d19993135139ae6db89991cd613cc2d98d65054e0a8c14c89a5055613ac50184ed130e667c4d189a9090e0cb4277899b166e4c546079333261e4c3498e8cd9264247dc6d38c17133e20244b291dd134e349c43f95452b5a40d48f98ced264a43ccaec8d3d265256d4c4185b32a8a56b4aec86e930f26b9cc385883984a589cb749855279e5744b7393391bae620c97c92fb35ce3e94d678733240e398cab95883981e4c3c60b8c2d22624c54999930d263a336499089a323ee33b499290f31352121c1968b4f1336375c93497d1092e34c4bd19827291a5db4bd3980eabb316cc4cf89a1218a1ba43ae95d92bc66444a369883128a252cd438f530d9641328eec9990b660aac4d189a9090e0cb44cd84cf1e0e0c0433e87472bb62684d36967720625bf4a9f97ff23ba50847d88f2f2a6e091cc1d973f1fa95f466db8da713523514db19b572fa23b02735d99f134626a44d299931a7a39ac8f99887166e4c546079333261e4c3498e999f19b24c8462797ef293613cc6b28a0309ea13bc5a7899b134a268c8fb89a9182e2f544cf8965305e4bec20a841724665df46eb95bb129640b4831899d17824844d2e995319c26b44b2391c3166e4c546079333261e4c3498e999f19b24c84bf7949b182e267c9088bd534ba654c6709ad12c8e34f48f9988709e6359450184f5134626a424384ef133261e448f89212f464064b6a988d279e5ff49ef51c3b5ee470cbf096d5279e3b046a297fd1a6540b6735988709de259427a982f25f648cc8c08dd7338236dc69e91f309e62cdc98a8c0f26664c3c986931d333e33649908c4f2fde526c6b28b4f1336268c6d389a9134a2f544cf89a1184660446709ad12c8e33b48169b0526524f3cb7095b52ba23514b738d311a664ce469392f91e0e0c047d29211240e6e148c18bc11b9e05d4158970f1eee5ea46e4582fb05e349c4cc89a909de667c4d1848709e613d45018e6b310e269419698712fee61e4612899b226236dc69e91f31aca13ac2768c4f169e303c59b8dd7281d60be2798d651cd647cc69e8b37262a303c999930f261a4c74ccf8cd92642313cbf7949b2fee44c460b8999135213bc4d1848709ea280cc43899f134a0cb4c389879184a30b4b678ce135a2591c27584ed23ee2f547838301332e48449408bc1291a5c0c8e197e12daa4f3c5a7899b1352375c93496e1092e3514c18982eb0f3267cafc866730f243442d894612b5a3c3478888971eb25b149658757313e25144a590d9209a26749019882afef267cccf89a3134a34f473591f309e62cdc98a8c0f26664c3c986931d19b24c8462797ef2936359427a84ef169e266c5ea89a1184660446709ad12c8e5fdc676902d279e375cb708d45371234c469997e91a4e4844ccb8bc13709434682990d1332139ae4d48e6b081e266c20b84152b76267cccf89a3134e3c1c9088b37262a303c999930f261a4c7466c9321189e5fbca4d8d2921e613cc50184f509de305c5ea96a320c62f04d2e99533612510ab51d99f1cd626a420784f509de266c59b9315181e4ccc987930d263a33649908c4f2fde526c69490f309e62d3cc089b09288539aeccf89a313522694cc989a7333e268c59b9315181e4ccc987930d189e5fbc6948cd9182e267c783921117aa665c5e09a5d32a66c2498e9321293643cc27984f509de510e69e8d652f4634c46a29b571bae5b86b258ec0a81f369c98a9333261e4c34bf79a75182e30b4b67960b21e633b4d86932d2b6a26a49e795d12dce4ce4a0792f91b563e94ad392071a8a460c6988dcf2dc2510a7a2d4a91e896ce66d389a9308e4d44dbbd5d12b4e5b9c6d5940fa672) (ReplayFast.packedGroup 6 0x266461696cf2f666cccb6c562789de26aab50d6a113554eaec5a8838ad4339acb5089a113524bc44d284a327560cb44cd9627035e696420a96c1135239acb1381af134a128c9d5832d34b210544cc8b37262a303caa296a1134230949999ad93672260c0ba848713360b6403085b31dc24d9c8b492f52b5a269cb2788090602133c1179535320a5e64cfc5169935239acb5089a12756266459b9315181e5514612933335b26ce4b1381af134a128c1969a59082a3b842439168ad835b04a4e536782ea121c0d79367133216cc4d2898309460cb44cd82d900c22214aa98f7131d60d241a3834d32266184cf880a12b3e48b495b8e910fb2653ca714ee19cd606bc4d284a31352121c196899b05b201844cc940b1dc2269c9b98301099e5084c829217101254da90bc9a509460cb44cd82d900c23dc4c7582ab3599589e73581c1135226947358999166e4c5460795452d422684612933335b24eacd9c899d2816269c267830125e2128c243832d13360b640309527082a6414b1383fb2c62485cd668f70ac4f39ac4d2899b00c25a844d082d9275626a424384a313322cdc98a8c0f2a8a30949999ad936722674a0589a70602133cc82898709de549c6948b4f1782407460b9627263e6a0c8798c2d0e8e375c19691f7226236dc6768da71aca16ccce889a5065a266c16c80611332554caa398331ee1674666c96e930aa674497a8d3d12ca2024ce0953523ba6654b688fdf202e53f47839b62b3a333645a7901d182e30b44d284a3065a266c16c806119da2cdc4cc8f7131d60dec81899d1359a565c80b94fd35fa609cb8197a336c16416c8289a8b673375c4d492f1134a128c243832d13360b648988b4f1b6e33b46d38c0f189e6ce4b0d84f304460704a4597ef133a2f046b292fb082a4c7cd41901d130a13b427595bb182e41fc8558c2d1a7a0abcb678965101261b49f095eb246e460483992f507ee651c88c9b6924261f5c3df85ad2c86442479c99f4b6d33364bd18ce136d14eae73593ab2e5606bc4d5572ba75626a44d58489134a39acb9589831346266cb5089a1133216ccaa98ee122d16d866989b60a2d34bc44d284a313360b6403082ab300a69ec8b48f7331d64b62770c9a91cd6502c83c89a71f620ac4cbb53aba75639ac0e089aaa7575a84b9589a31cd626844d489ab2eae26944ce84a313321d1c29c899b05b201844c185b3110a554caa3959f359620248a6952d2a164eacd73867d1dc15caeb5089a1133639ac111972b0562398c75e572b9cd65cac0e089aaae5733b466b8c4f2d4226848988c25181e2d3c5e0901d182e30b4b678ce119ea269459b931526666b64aa293212fde526cb7493e1133a088cd9c89a31cd6266c16c8db71b4e26a44cc89ab1bae5d5c6b2898509da13acb959607370216b4855907f1a7a0abc4b28809246e48cc91583f7328e44643df91092c863ce4cfa87cb1a065f84db4522ba302269473596071332266c16c90ab134622144d492f1094614e41118061300a43dc9158f7334c244d4c758ed52102537c3d39acd107220f4a868f9b1d3a060cb6f8861112e3da47c08f7b121a66cc7d8890f1db64ae49db9345136e3ccc40e83c110b55cae4d589a91cd626944cd96a113424bc427584ed2eae26144cc89a3110a35942518dd719da335c6279131184a303c5a78bc1203a305c61696cf19c233d459b931526666b64aa293212fde526cb7493e1133a14e41119b3905b20184aa99805226a63acd3f89652e5626944cd80612aa626ac4d489992eae221489d8d651bae0b646769181099e67944d38d270ffe5164913923320a63c7c8b6947f2b3e3cccc0597e11a7a34c4be8572bacea05ccd6699d1052e405ca7e8e812e06619c69e96912f1e5cac6998e66b6d35b54b259b68b00b266c0308339243656ecc025b3989de26aad01c34d22695a86b508e6b34061ba44cc89a513525d5cb27c9ab35ce593a92ecebf24b96d866d3932b2b6a36dc4d49b6136726cd48cf532389de26aad01d6a11336269473589a93406586eba782b11356514c20b84152b764fa475e5a039cd65a84158899b1cc63af44c28229045626944d5921b34fa2024bbd4e63934a43764cd80d901aa2664b0489a3110a39ac4d489ab0946122490784f5291620248f456a1ad421ba486e8e63134a39ac4d4911125f626ac0e09526ad43269486e91f719da2cdc98a8c0f26662d3c5e0901d189e69d4992930d2fde39ac4cd82d31cc6259c6db8da7135226644d58dd72eae0cb424384a31aca522c27a84ed09d64bec20b84152d4256ec83992f5328e0fdc69e8809246e5dec37686eb237a44241578cd922325ba4c479a032c36565caca94752652518cada96cf266a5e8c97c932336d9586e4d4911912ce48dc37686eb221257acb508db719da26946d3961b2a6a16c48d78f5b20c2661c38a8709103a4fcc61d8d29244e39dad01c967246e1bac6b28db7134e349cad691f330aa16c4db091af1a624184bd187150e124fcc61d96ce9cef5b3ca039b78ac3726a41808487065a5bf4961903108da586a839c99b2b7607044d284a31352121c19682d300c24f447b98f7120625b8c0b98e9d25060c041a289a70ff241ccbbd8e76ad43460426796a1293143767358e63133a266486e899b05a6268c4b389a500c226a44d59757094667140e0880909ea))) (q (ReplayFast.packedGroup 6 0x268caf38c4f0ffe335c6768c0f1356375c7f795f11dda34f49e78ec11a8a34ccbc793ed35ed5096a1289ad1fdf13bc4d55425aeae5092c77cc0f166e407c60b8c2d19ae268c4d289992b6e5f848119b2d31dd50964d195512d42269473589a91332579ca1281c1135550964cc89a31dc226644d195510ffe57c477696a1135226ac2078dd7284a349c59b9315181e551466b8c4f204a359473590e7111e435c67689a51b4e4ccc4cd806105a613bc69e91f31fde3e4411580d51d7a41fc4ce8bc12c0a14e480f930d2fde6a0c879909920f6442c86f99e9328e60147b98c232dd65b049d397d5303a602a83dcb37262a303caa28cd7204a4ccc5e0901f261a5fbcd4190f3134626644ce85391cd6266c16989a500c25544b5084a720f63bdc0c794cf34b542664ce899b05a6269403087ff094e554c89d92132b4647c47b9909925c2482a7f7c9ab135239ac4d296a121ce266c27584ed09de0b4c0308999134655443ff95f11dda103ca128d27166e4c54607954519ae313c8128d65094e4ccc90d8ed1291626745e09699090214e480f930d2fde6a0c8798fef2c0e16b483d8ef7031e696c88294ce9fdf26a487389a52436266c1698061081e268c253955322365c84a8898eb23e23dcc7c38ed51f164a2c0c281731fde07e40278205200e26dc9fb97f4abcf1ffcaf3914d1356103cc0954cf83f2533cbf64ef79dee2cdc98a8c0f26662f0480f930d2fde55444cc96a1135647cc69e8b4f19da26944d08c23351a5b047a08f3b361a54bccfa90230b962d92a12d5510ffe26644d195f11dda3b84b5089a91356103caa887ff1cd626644d1888f134a129c4cd806105a613bca1284ed09d6487497a994707ee554c29c914d0f7e67a4b0385ad1da242647c48481237e08bc11189a1317e25a4d468821103a3d0479d924b224620fc7e88f670b0a505478d94a71f1955464d496a1134a664caa897571332268c9e196ff1dc226ac4cc85b3130639ac4d2899b2aa6269402c9a7b1ce66c3c7b853c3934626647708c4f166e4c5460793331cd65bfc4cd9815169e3ecc98697ef1a526cac676954519ae409499290f313525a846b289a3134a016472889a7094e435c6d389991356375c20781c109de57c490e84ed09d614e49e18f950622508c19c9981333a402c40690df32a634f4aa98e751dda5f542d691171f12447cced53c3934a266c2778c4f262a303c9999815169e3ecc98697ef05a66cac6769545204a4c9487990e7099e129c86b95bb215e3e1c9f48d3d2d6646f4ca982af2faa35446a99a1507824f0c4db9417041e5032b7fc9a92dfe5a84cc989a4ab132694ac48f8a9d0320244b4987aafab6c34bea56ffadfe55464d684ef1355639e04b828b077e4b5ab7fd7572dfd6a6ed4d89a0adff2664b7f8ee113455bfe4d296ff2d42664c4d4591db23a2692b7fd6ff31ce26b44d389a3130626944cd89990b66554ca12511b934a0354add921b343d5bfe4d496a11cd6268cc7389ad1336269c26789a5133226acbab840f038257c427684eb243a509497a994707ee554cb7f914d0f7e67a443296070b5a3b442409109237e088c88d89a0a37f070486f85391352103c16989a500c2133c25391bd2c0a0abcae593c3237e58144d6908333ea2594b218f41246d46fe93f8ebb25c2632ccb09490a5c30b4c03084a7030a4b840fc93bf2fd9509673589a5135226ac0e0899b05a65a848738061284a088c11582a524364f447b98ed1343e41dc9f480ab237e5542a12ce6b13360b4c4d280611352133ca128e81052e3dcaa12c9a313322694b5089a9081e487429c88851cd607044cd82d321ce018426784a720e2509423c9a1f31d66984add8f8b0f4e20249e8818502e6588c84081f9274e3a94922967510c246da8dfd1bf1fdd639e27789aaa2af455cc738f8aad435d5caf889992d4256c473589a9284205d49848493134a589c4d696a11332269c18084cf332e4a0c97d84cf02ea0ac424981ab2ada57c42d38ee12c2a202444e914d2cb254d4bf35421aeae5a84af889992b6239ac98489a9134a26ac19694211342088c4d384cf2c4e26b4af889992d42169c5e0946b1b6e2cdc4b28ee110122274a9a98d52dfa0a649b85421aeae5082ca9cc0f1782407c60b899d28c6405cca9564b9b4e4cb4ada8db71352592c69893cf1a8a6ddaa10cbc1135239ac4d293092c4e26b4af889992d42169c4b3946b1b6e2cdc404889d1dc256b4b0a886d229a50844d598d5090e128c3749ae7291563564d291f71a5233b466c9315181e4ccc80f930d189e5fbcb7498552a8a4c8499290f31352269c2678301135a57c44d58dd7090e128c0e091dd2dfa6654a45976706f20ddc27684eb25f6105c20a99c1246e635469897a32d9e6ce49f98b4d05960184add91bd320a572c81880972e9563564d484cf1aca26b46d39b7931aa025c7554ee18b4e57c4aac5953ad9e51d460799532d9e66becd7967eb68b6cacda25309a61226b427789aaa6135d5caf889a32d42630c4cc4ecb99ae268c67689a5181e4d4c6a88d532b2e0ef442a94bb30163b2c98455b799da5ecca029866ad2b4c4cb4a95b6ad83303c5a7901d182e30b44cd8b372d825b3cbd98f9d2ece60548114ebd85623af2d9ccc0f203a305c80b946332a65b3cad09326ad435a844d684ef13555b0680e8c17166e) (q (ReplayFast.packedGroup 6 0x4534dbc910d1b4a670c45f88c11176492c852950d2c0a1e9cd369677337a5a44a0c94652f1e454c97956959782619c698899b22622d3c5eb8d3d2d4236dc89e8cd7166e4c5460793331782407c98697ef19da5ba44d28c17185a489c8159545204a526c87995b92ba23ed499a89991a8a5a54a8a95a71bae44329d9ceed3519446e4d28c4f19ae2cdc98a9099181e5514812933320f62f0480f930d2fde526c67696e9133a446c9088c1727662f54d2e95a527c22664dab89ad2d42453cbcf84f31aca20248ce89a32be2630c7768b4f1cca4a7cc2195b9184a6bdcc038d331bae34f481595d11f6a5a8459b89992aaa34a4daf99c3269e54547659b5aa9c33bb44ce89150a7253847b590ab2f023e229d9d79f09e66d5c4d6880913324264b50907b133a46744d193b32a8d446ebcf84f336ae26b4404899921325a8483d899d233a268c4cf93b32a8f2684af88eed253d46764d189150f1646729d9c2d3038213cc4d2849b36ae26b440489991346221483d899d21325a840c794c733661af4af898c31dda4ecc8a687bf253e57c40e089a5298e267424d818f33661af403082d31012266444289150a72551caf8818f134a018416981c109362024442960901aa0364a3295532bc253a488d98eb213652baaa3d0ab214a51e49df85ad2aa6551c95d98eb30764494a609144a767268c4ce8539276653847b590ab277e51e2a57d4af2efd5e7edab89ad1332268c4cd889d21d1453e40489a3110a267448a8539134e453cbcf91fb0c9a19ec424996ea7db29cc91856959b6e303c5e090232e0633b44d2940333864d3cc008ecb2d2947ee4d3894f23f55a566e78dad2d2941ee4d295f136ae26b4404907b1aca26ac0da89991346221484c82b1189e335c59b9315181e551481293332d42630c4cd8b4f19da13ac27693ed1b4a44f40ba848920c626b44d188091dda6b4c94f506393423094d6c913120c65e9cbf7960901aa0364a4d96e923d2483c6eb99e92e0e22a4c8792691b6e4c3c24b95eb2aaa305cc079181134e34a4616976d35c6489cadb97032b7234c4bc7902b33864cda9f6db57135a268c4cc888520f633b4c618b4f133620246b289ab036a42641588c4f19ae2cdc98a8c0f2a8a409499996a127da42644cc9b57135a41ec4d188091dda5a84d69929ea7db26846129ad92262418cbf7960929365ba443691e92aa6375c9f681b51342418c27684eb0936590418897212a020474d3f903aa7db36dc89e88a92bd655548c089a71a525f348b590f32d226154dbc8d312fc233d467096cf185a305c9878fb3094601849058b62a0f713cc4d558cbb662632a84cc9a536ae26644d18885213226743a68539135642f4af889ad101213cc9695099a13241ec9f69b57135a20244cc89a3110a57d462789651356375ccf4910b0dc63d2cab18ec1169e57c427999dd23d2530c6b28ced34fa34f4ce490dd1785442edab8999134657c488559c99a522cdc98a930f3392335c5ea94892fde526c87996e91b4e30946db89a334ba4ba4899964b185a5a6c67093c719ea371c6e489092909442e4d589ad101213cc9695099abe26d5c4cc85b10b5a26b440499f6a0f76d5c4d688091332268c442907b2132267c4d68809110a26acaf899dd23d269f283dc99d0e9a14e485e97572be24b4a84cc9ad101216c42d695f133ed67a64d58489036a103c27999e92be2682a9f6db5713422664ab189ad1012268cbab95f125a726b477699f6a5d3335c4d18b37133261549749315203e409c8f191e12fde6c24c2a92d3326d4436ae88fb5266e44f48865005910a26b44d385730ffe2554a2c9005313d4e8e4d08667365e474c3ab93a2a6774cec4d64ec1935a1ffc4aa95f2b5d3478c61653c79a523384d848cf52b724f1cdbc55f593526d5c4d688a936ae26644d189a9135626b4404895109e657c4afa8eed2d921b843719665221253bc41b956a9f9b26b44a88fcca90b5f84a429ae8b273569cc9c99c2ae3f1b7c3a285a51e965c7a7f7c9a10b0a1c9cabf56d5b5ea5992899cb37261e266489997cb16ca2d8caca86292fc563a636f89990e8a221489d98e92e3d433e2fe90cea1bb1d3429c90bcabcf558cc5c5551a0565742735c4970902522a85ec9990ace42f2d74cb3713325f84d7492e925fd6d5e27789aab3874d44ce1502ba0566d5aadccd3d265965e60b79978b087335c6708cf5181e2cdcc2189989fc3268437493aca76b266c44e93b4b437475c2519a1ab35f51d4cd754039782267466b89a323825e3ccd2940330f96a7e6078bc11846408c4d0899d353e60fad71d5912b1e6b8cae59676b5c7563cd989ae2a29f268c4d3914f1fc256e2770cb37169a52dca7e58ef89e626aac65db2b319656cab6cc6f1102248da967d2cf134157f65e08b37133257f4b6c5425a1965f62b50d6a1284a2694cc989a8a6db395472c936cb06f0abcc1b586799da335cb608ce119ea2d3c6078b3730ce63bcaca9022a84b50944d684ef13555096bab942513463b844cc5425aeae50944cc89a91cd62694b5095511346579c4cd90e713563b4486e921b04563af2a12d425365639447278cd7166e4c546079545266639ac5a7899b302a3ecc9869321341e33b44cc89a9134a5a84aa889a32bce313cbf796e9311e669c5e09953202e338467a97e12daa35948f989a9134a) (ReplayFast.packedGroup 6 0x57964d687ff2bc93daec108f6b23d9574e4a895d2a83326acda399b928314b4e4d688092ac64b4ac8ad527322950664d298b7135a25944d086d91f9a26a440480c705a626ac0e09b4728326774c4f938525f6549c4d182b3237a62dc4d689a10db226ac11586ff0e021c14120822928da674c34e86a12d11506627a89aaa67726844d6943d22424ceabc8ce5f20563514ae88fb526aa569cc9c9b0b2f21520ec2a8ced2dd163964b4870d31c95dc61038f8aabd326ac4d387f52bd226b44b289552ee226749d784f52be61b8ccfb5771935a25544b287f5133215cc4d582b109ea57ccaaa98830dee1b8c4d4905337025dc40ba9482abd313bc4d55899b13257a2b38c48730e259c2886cdc71b92441c239910ca65b61bc996524baeaa56d4bde95512f614436dab89ab065a26647cc856d20625ffaba2d20f271e5d12af0c32d09365782dbcd3bf225d538697d948aa65b4cc4bd8d6e72a665ec29abdb6526ae4cb2a7fcdb7332636928e7cb3713325b3c8e7961329fd5a564cc85a7135621fc3ff9464ad576cc4d96939d2d5556e6bde8fffa73a5c0a9d7c99910fe4eba989d0112f63471472e97b0a65b4cb499c93131ffe3e929aad80126724be49aa8fa4b0cf25847d45355a40e446e8e2986b22364fe27ffd2071ffe372c88d9354b53b5b3cd4e8fd8a53f57447f5d6e72389446e89e8da6a0275adc8095b1f9f82404a95dd25320255adedb99252a26b63e49295823b04644d27ecdb07239f6bb48e797b2acbb267c030965d08aa3f629cedb3136565d9acb9d9732739401669e9000b07f4f3c81591f3307d4006bf0902b1a8a4002bc1c89b2f0565f677c997ca50f0c04249928726d1511661289a1226240a2b9ecb3717ae6dcc4cc981b2e7a6c1a9d7c5b1275d57f65eb8b3717826974afe899e9f8f3f1c4cd53579b6e4d5c86b9444a25f44bc4cf51e79336182c8724e5fb0a66c82995d1f326554e766a995a6a7c7435c6db93f8a0bb17d482e5b6fa32a28d47f2505d8be24172c1fcd292f7965cead399c31aa2565cbfe900932e54f069e08f8d0cb61c8abaacd3d2ea9409e98a8fb3204e478cbf79b09279e40ac6a88d532b2e5ef442a967f307e614ab12db0720b53ace5e08cd919da2f5c4cf9953280a5ef4ce18d452ffa569cc1f8d512b2e53428ffcc0f2856654ac68ce5503066342905d2f524153bbe4d68eef23fd6dce98a9b73261d63e6c649a7931f14c4e6e89312b0d73744c354fff9ba23ffa72ecdcf262547166e7986aa65b36b46dd53579b564d5ad68cce335a14be66eb92f8b11f623c9965755aeaa4cb2879d0f326594ca6c479328a3c35d54994532baeaa4caa8f1d1e323c15f2ebe591e0aeb75d6c8e257adaeb634cabf0d7e11a656686cd08998a3d347a44cf51c1a38226928d6d1ad2f5950aea158e5ca84b50944d651dda3ba3acaad2d42b2b4951fea3f9624a6db39449b655759cb255d2a9ed1dd2a793b867709b6eb437126cd0d56d9adb226b2c41d88313595df6bbe89aca9fb53f4bb659a38dc6668aa15cfb32855606e7d98bd7293e50ac4cf981b27c6518aaf7d4e92a696536b71994d02de0932b8ed5bb1d794ebe9d78998a9ff4794a4f518b97d22facc22918aa97b26b44a1895f24655d1eba392a4a3d3268411182cb031e43867ce932f12ca579e840906ca56745341999a28b58f393cd6354b7981e267c59b931517ae6dcc60b8b4d296e56927e3c5451f8d696e1659a5ab17f26b44aa86d9317d5896b1292b2b23f420409381232e4620e28a1d143323d61dec3b899cb4b30164b37576baed6622a9d7c52f275d3ece7d9930eabc35784d2c58e999da6c3285ec9990e9a14e444290bca1335454ad35ae5a1024982afed5fd1f3a6b9282bc9ad3702415adabdb57045a4262dabdb5704464262dabd75736ae26644d09563135a20244d195f125a5574e4d688a92ba542e659b899913362d34a359022ab4b56949fe9952b24334f46a997b4b6af4264116822f2d42088ccc489a0a7db26b49f69236b31326b440489692be26624880509993564264dab89ad134626644c185b3324242e4b50874509e663a4c1686872bcd63a64d089a5134642e4b509b57135a42644c189990b66648427998e913361b7c16689a905561d14442955310126b2cd0490e123d2226ca5e8489036a522c14c91d712ca4b4cc4f99a3217a53fc2b3894d128e4204cd885390f9a1f54b8e95ab24e657bc9ce8e5f23ce4b048029385300552f64cc84f321326d5c4d689a3110a2024870889b13063bb485c96a1297a648285cc9a336ae426427989990b66221485c54bfa97e26b2ccdc9ad1152666ac90db57135a42644c18999134622144cf84f33242268c4cc888536ae42642d984f3217164864d496a10e8a1b7c4049a0925a66484b5b90bca17326b4404952d349d52f64d686df13321d144ce85390cfa41a4a5e90b9116a414cc4f90a90ace25344a398ad2576222cd8f5545b3164f3acbcc18332f141ee4d689651152253c3fc90f4a13326ac66b8c4f166e4c5484c8c0f266641ec5e0901f261a5fbc67696e9134a6d5c4d6880913325a844ce919d13462214aa290252936305c48a8539223636dc89e88a912ca57c42798a0331863bb47f595552bd635944cd929f134e34a48c089a1184a43cc89882cd185a619c9138d312b7240acb4a94e11bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc996899f2bca1b8c33f99f6ae935d24bd789a7341226a4af2932d133e50544d58487065a1ffc327865d36de475ca7086f52d92235494c57499f1a150ccf18fb9237a66f406680cf241e42b48978fbb2e923e5417b96352cca4754d17852d06fa17bc95653cd9a4e61549e689a69f534d7c8ea93a7224d5f4e627932d17825284d3b8bd52f5e269ccd19a09134a664c4cf89ab090e4bec85697d329125fbcc5b8a751f5241a46db91f730324c9419687ff1aca5ddc77c85711f7e3eb482994870a8a371c6e4974d233e4b54482837b209645248ea5777b3464cb44cf9a091356121c4d2999325f642b4db78bc1294269dc6db91f72f5e6064992832d189e35945ea8f8d2eee50543b2912f291262dc46997ef1b924f24a4357d3afa665fa87ed7af134e255469389ab189e35949968bd5291262dcbf796cf361243f2a43cd27134e33648b396e9290e6154b679405279b4cacbde9b4723e64f329e4c7d7279143f6da992e3134e3c0c77e8f65365a349cc2397bd21fa6cf2cc7c9a1134e5ebc36c87ff12aa26ac4b392dca51b5a6494659a39356266ccdc89a72f5e25944d587ff12aa268436c92dca8bf57c4a2f551985fa0d82a2fc0c71356517c4d597af0db213bcaf2545f934213bc16695e5045e517ad49c05d2a9969c64ce8bc134e142b67f69870af5f5ebc4d55ae985f65d1a756cc25134243bcd7650fda1fa269ac24c13d30915ebe27789acb09301041bd9848b16f3094c5b89a0ad1344f48e258b7b16e43bab56d0832d596826d0496890dbe5ebc4d389552be21ffc7565689935613bc4d65a09af5e269caf889a3341213bc4d55a09ad7e62fc4d5899b337226829e4c99d0a6e1ae49e4966ab27f61647ec57afabe2268c996899f2f5e2024c9f955f0dbe5b6c4b29b1913564444c4f9a09116e22d48c09523134a5a2415b81b535d26adcd6097af327e1b7cb6d932d133e268c4d59a092d126c644d484892be22024c4f9181222222dc45a952324262694aaf92f512ca6ba4d599ab7215a36dcbe78d3d0546251c4a69783112e68e46769a931a52369c5ea8b4f31924aecd3c899b2866335c6b297f9315a546482691d32642244c99299a3135235446a99975331621540b8998f29ee427acd1d2ab368e57449e798552dd26c5ca4f8b393346538ad60c9a9091205d4d6093eab5d3268486291b30eba4e4437e873ead135ebcc9f86df2db657c4404989f128e2534996899f1346444445b88b52a46484c4ce867d0e865a043829688a0ab0acc11190552aea40f2c9fc9a32be264fcb5f89ab133666e4d7459a3916e4424531899b0e9a14e4dc099a30ace17a4aa990812d856ba64d289a32be264fcb5f899b13424b4c063932d133e2f54bd78c4f2866335c5a798c92576409489a9adf2fde526c8fa8c2316726ba4b67935d317e34a4d848fef1356677445481b512ca202436c9231285a268436c99810dfe5b34ce34fef92ca20244d086d9246225344d192d3167262fc6948fef184667744548da713525afc5a78cd71aca26745e092113116614c72f9755205656d4ae890d73386269437f946d0ece598cc20593f89de26aad7ad607276355644cd566bacd62672895c89d22556ba69878bd5133e527cd7457af935a13bc4d5543b969e63245ea899f2b7e6ba6d74943b2f5d4b5e04a83b725ad4f067818eff1df61d949e05551b0a6397cbaa9550adab25a4d0e566b8a6e59aa87ec87b21f95546aa89b46b28341a43fa887b32825b5483487f510f665049d89af5327d5b5637196d4a5af054c96b4fad92aa15c47df8facb1e766e44cd5419a61e4e8cc645661b42a6c2cd2358e5a62e3d2c8844f17933e199c36c87651e2e227485a854331c94e8e59c9317169d598e4d09b2d2cc64e8c4819660a1df63245ea899f133a2f0490898592f5d4cb64d584f3265a43bc4d458b7b3722d32996c9a5265a26acc5b89ad2832269c4aa81c12be2549c97d9882a5c75744da3c9ab2b6a5ec298dcd4526354cb64d1932d134226ac0e098b7135a6d1ccdc92e3133558beaf286e11d294cb6c5b89ad0db250644d389550ffe259caf9531b93564c6c99652e385964b8c4c296072ab141d683a89aaa833506487789a89cff614cbad5419934a50644d189ab090e62dc251832d2be25384cee57d78ffe5f5aa0cc9ab2832266cc5b975709ea5afa74ac9ad2bca1b8cc7b56bf935a55642de96beb21f1efca1756bf935a2024aac85b933ed5b2e8a68866abbf26843b2946ca1df62dc4d68951101226ac27a998ca83326acda399b92831574eae989aca83362dc4d689ab0382268436c99891352506487789a4a83350644d09b47134626acaef98b7135a1b64cc489a909ea62fc88091812d9620244b480c705a6517cce084f309d613b415b8eef116a4b4cb4996bf134a031c16989ab0382128cca29583352e643c74a921b1cfe58bcc7955dfb16e26b44d086d92bbe2684c5b89ab03824e1487789a4a70b4e144d255dfb31226a2877c9ab09464d6caf892fb2d9555be5e094a1133a4f3cc1f8d511aa6565ca0288552cfe55ba9c2d8b7135a20244d093852d964bec36c8969246226aca0c95831f76018425189a3133a031c16981c1368e0acc37f87010e0a46f487792d1045208ac2c595df243667dcaa998cd0a663c3c924538589ea26aa86bc9ab26aa6d946db90d72625) (q (ReplayFast.packedGroup 6 0x266477f997cb12b6254dab83011356121c4d686df13321d144b2832d055620242678983247a688c91892fb116e22d477e94e10e0e1bfcccb96732152267c8d9899d2e3e0b3483c97ff06ea0d941b19acc9dfb26acdab92fb0382549ac4ac9ad0dbe2594c4a89a6b0d726ac2519b57065a57c424394e134455a5644e9694a727267415d804527254f8e8e293e330d55e4ebe29792a33f541c6e4919f2f9e233c77e51e199da6c32bc9db112f265d6aa24d32928924782d38cbd534e2267a77ecefd1df2266c09d966921ee3ee47a25b2198462684bde9b2136626cb4bb5578393025e0a7d2d5f11f49532e16394caa1875f147bece5f2f265ef2c6ec99b0b7e6372938c21b24e144be7dd912e9e2f267c78b8f7ca7bb4f74861528f8b0a3f5abbac99f0cfa1d84bba4e6b9cd626aabd7d7af09e626aa767cecf136d5ebebd7928f0dbe260c77289ab34124cb44cf97af251e260cd8c97f9133a123c83481b5056e55040228967134a0aac1f099d924e61d14c168689211e53c44d4932325a64bf2772c9a71dca5792d8cc9ab251e5ebcd8c87ff357d6c664d0928f2f5e6c644d39a0913562694196928f05565ebc36f8983090e13aca619ae72916127c9bc82b7036a3a9a9bcda091356121cbd7928f13061b7c4d294c3134e0c04d73880926f20cb4b399285265a267cc6383e1133a52acd5b8f8b1d9a51c2d8cdb19135141a694797af34124cb44cf90692d5a4102947c9ab09de68244d2928f1f9a26a4cc98db7334626ac19684870602631c996899f2f5e1b648fa945f133a41a48fb8bd5178252849089a5524a60f8462798191aca4f04a198ced264a694cbd7932d133e4a3ca2f899d20d24f04cdc89aab4a7308cd2993ad2fde2d3ca4490ef2d9e62fcbaa97c531162ce4af892d2aeab34f44048db71f9a369c4d489670db226ac9489b112f9e5d54c1f95972b6a5744b739b6725f26a24903986b27f2569c6a297bd1a52255496e58bf99da34f47e68da7135226ac66c970b280a3ab4d8897cf2eaa60fcacb95b52ba25b9cdb392f93512481cc3593f92b4e3514bf097bd2ffa34a4c458955317e2ce482b897b12fe1d34cdb9a329d5b5ba4a029290a91347d487796cf19da61b29e0d7af1012259c36c932d133e266c3b2889d0b1a4f04c92942f1e254a3ecd189a513424a3c4d48c4f28be369ca4499b913555226bd788093412664c6db89ab065a121c18098c7265a2f545e094a1133e26749089a5529125fbc61289a120d247dcc0c8d6513362d34756960b25123e9cb5f98e5328250f44bf8b391a5234f4676986d2eb2623cd758fe3368e543cae88efd2a89543e69e988f368e4a44ae897c5279e4bfc6a88d53077a543a944da092f5e60649968bd5178252844cf899d24226954a4497ef169a3ab4b05899b12ca664c6db89ab065a121c18098c723ee0f846b28cd92dfa5c2c9ae837d25124bec45a90ad19da50149488dc9233e234c46886b931766de2944d32d17aa2f04a50899f133a4844d2a94892fde2d34756935d34125ebcc0c960b133636dc6b299dd12f625fc94492911b8e3724ba6919f120a57627f1cdc71b925d348cf89051fc61ae429b92aeb5d7227440487db0f9e1f74a6685b910dd57667f195d8a5132d347568ced28094a3ebd788a92be267729acc09526b24a3cb029288a52334f4d88983f2eaa4b8ac31c5d121494da64ce89110d764942a2fd9a313565ebcaf884ef134a517c063960713364da445499dca8bf68244d589a5065a13ac27697af09de57c4a2f81b5091e0adccd18ea711526772af0d5e113554da6d04832d008a0f84bd789a92ab24da2939d273065a618c9484ea7808a0f844d48ea735d6395404a9b4f02a2042a753c9a906026bac818817103c608547539b1d28b5517ea2f8e952be25552a2fd7af0ffe682402299a307c226a4a2f89a52db64a1caf8962ea8bf517c4cd59a3abe2668c4d395551d2b13bc4d559a3b412668c4ce89a9056e26ac0da9732b347668c4d584ef2be255544d359a393565ebc27795f13412269419699a3134e1ffc4aa932d133e26a424390691d2a663c77c8f991e024a644d3998f0ae25ebc3ff89ab341226944d48487065a2554022884b28fd4a6694c8dc71b92467c239837b1f5254f2cc7d7af134e1ffc4d584ef265a267cd0489a51352664c83495f133463a5466c95e50db236dc6d3998f12aa313cc0c8bd52e923c0c77e8f65220e5bd4d0489a513525d2477e89a71e065ebc3ff89ab09de57c4af28487065a255402290470df251fab7acbc1294269dca4497ef29365bd467690fcadeb30ecb7a971b0de654f49af8f6eae935ebc4d387ff135613bc996899f341226944d4999320d257c4cd18e9519b2579436c8db7090e369c19691f7189e60646b28bd5282a5d245e094a134ee5224c5b97ef2936412cbd789a7135613bcaf895e5265a1ffc4cf86e30cfe67da825d04b1df6441c6769486a0973e34cf1876f0eb64a646e38dc92e9a241482592db19da5f4cb6488d511b244ba94ccc4f2f5e269c4d584ef2be268244d289a93326579436c932d17aa2f04a509a7729125fbc3ff899f20d2668c74a8cd9065a121cc5b9819293636dc6d391f71aca33b4a435749a65a267ca0a89a713565ebc27795f1341226944d495e5045e1ffc83499a31d2a121c501832d056e0114ba497af134e) (ReplayFast.packedGroup 6 0xb2cb148e57325e266caa8921310da4d7c4d2953d2aaa26a2c97c1c13586502c4d2590ba75e07049fe899d113a266cd61940b13495b1e4b496c6a75f1ffc9fe899d334a08bc1118229045626844b49231129625144d284a324360a9414e93af25ea642cc97899aa75f2fa45f593fd133a1ffc11189a112d25a74d0b9678b2172fac5f488a1321542868c090a1045e08b411189ad13421ffc9d750a1934a46040e08be917d64ff44ce86d32d3a685c8e384a3281613cc3fa904721420acc0e09607289641fc4d084ef2202266ca4c858d135a1bac5218969285e3d7442250a1b586266c44e886d242621d443e89a309de26b4850923325f64d6caaa89a89d1b1ba49d7c96924616b0e1599ac2ad8f42fc91851cd92de4ff44ce899b113a68749da8fbcb3ef269490898eb2cba5714baf54c7865a128c0e093fd133a48440309583298e3eecae28fbd2ebe0dd4a7498b527b5688e4cc809905664754bf382f528ed3d2e4cd95512ab14ece4d6899911526b4c40493b2b22f303cc8b58dd913a150c2c68608b3bb5ba491351e7b62236dc89e924ab2fb2684404858d27b951ee95093ff1d1e51eab19db0930aa4e74c1353bba77658cac8bd7bd2d56430abb7d05311ba5dba833d381282a3e3432e9066b4b369647c55127934e602cb48884b224e4ad48c09916a23b3d0c88e4ea393523a8c0b993f0a76b26acdab89991f324ed4cbe91e727b63ee4a5499dcae2726b44b49712ae8326b4a73998c9fd326b440b86f1246d698e4d1832d091e61e2c93d43d2ac955de8988c0f189e66e4bf78b4d2aee6c3274bd01d277a5b3cc138c4f2046260cac68b38b4a326848988c25181e69e49999ad934a15546b0385bf237939fe73f9550aed35da44d6593d935a1ba44b487ff13064fb2bb4c9a70ff2253c27795f133195cb674f972ca59f5ebc159809902e6133cd508245045e088c967594b9306652c4cf86e912d20a9cbb482a7327a22a474b593d93525a84bd793eeaed32674aed899901325ebc1599943296a460440492309d2f26ac374896909de5ac274dce9b1d2e0912ca5d275329626aa93ad7af30d5652e251994b133649d427782ab2ed202644c1994b133601843748969327a4444caa92fb135205cca5282d31346554ca8f9081324e4244d319a4ca4eb2664dab81c124ea576cca259278566649abb4c6e90b8a171ccbd5577b1f255daca5d94b2d4261ac2c69b571356128c4cc85a50ebe1ba47cd896913060704d27880923de64f411697691fd25d04158899d0cfa0a4c8d05741ae8219f4ca298dcb2971ba4bd7809913060acc4b4993d054e52d2c9ec4cf327a652a967c289259d3a9674f8ea4a9ab268c66c91f735ae4c92a7cd3e929f23e1ac81d90307025352c9fd01d133e2f54908993ea6c722149b155d3818e59eac9ad333261a6904c9a9a54b4a34074d28567daf5e4fbc17c93e8a8ef51dc9ff93e92cfa3e2aaf4d56b1ce24a4a752cea50489512e111944aae6308a4b9859af981e626ccd7905aac4b303cd3c933331924c345ea899f133a2f0490898592c4947d680f93bd2f5e303a814d029263a47d46079332ada7502c5ea526f933a123c022926eb103024c09d92bcb3332694d84832d19ad6b167dc875d23795f7625e97dc9d473a8cd6256a1b0d65a82767c099057e13341255771841e5dc276ecedd1dce3b3a9c8d86b2d424e04a8687a5272226644ce8747333161aec3589a4b7036e044d6586b935613bcc3552219332266c44e9220a03721e480d5999933a2664ccc950d0d6a1e94c4059dda34262cac35c9ad30d626a445495f133b961aedab89ab090e26b41968999101261acb69899f2bd2133cae9899b169a51ac7a585a7113a57c4d1199f72a6a4bec45488b71f1e4734ccb96c702da26748b893af0cfe3a3481c9936aba726b4404986b2bd2133c4cf899936ae5b4c4d58487065a57c4d1192fb115222d4a709b81332e59cc4ce874d2ba619fc9df96652ac655242b393b9217a268482297ff21020b341ba836506c66262ae9c9ab36ae121c19689ad2ba62024af89a2329c2127c97d8e6b13325b4c454928109d660c42798d65166e61ac5ea96b72bd2665c5e09a5d261e267c4ce92112f96404c62797ef263e1d348e690831b4e42b4dc088b7332636dc8fb9197326e2d3cc728f1719b24434d778ced35063ab2c9bd5d3135a2024c3595e936ae26ac2439a2311524bec8e690831332665c4ce874d133e465c6b28b3717aa5adc5e09a5d261e4844be59013189e5fbc98f8da7370222dccc98db723ee64dcb0592ff166e574c4d6880930d62f54b5b95e936ae688c45492fb332e2f04d2e930f133e267490897cb2026313cbf7931f2c1635944cc874d1b4e6e04cc98db723ee4b4c96352ff9342309497f97290dc647b49635729966e574c4d6880930d62f54b5b95e936ae688c45492fb332e2f04d2e930f133e267490897cb2026313cbf7931f2c1626ac24391cd2106369c4cc96d3099e59cc4b29729246234a44a69772a58f33b466c910d1d595dce4cc899d0e9a26b4404986b133e465cdc095e936ae664c6db8d3d23ee6b44c2a90f32ee614e466c910d2aa15dce4cc899d0e9a465c4d688091a7a2594bb992c733b61adc9e7909d25c5574e4d686df2ba662544cd89ad0dbe25944cc89832d6222d477e971f133d574eae989a8b2fb))) (q (ReplayFast.packedGroup 6 0x5e7485382b30da6471c4cd957b2c0e16fca2589a112d23a04b6a94131f7a214c42784f310e2220cd8090d31e6a239491c557b901213cc90950a789de6694b9e89a3214e4ebc4d383e12f3a49d404c82b3135a2024abd979d2e7a4ff44ce969d17d62fa4d0b9778aaf726a4b9884cf090e0c04abd98ef250251c4198956b1d9a4554a3b50a7a5ea22744cd89a505a6031c03084a3065a608abbcc9ad101222a44b2923722063ee416582d32ef226844cd90a7324a50ba881c2b3038266f42798866af3b13bcbce93af2e7a4534881957b1352268c4d38beb17d20834ad099a7135a202479992fb13460f8493a809905662684111916109d613b423b89b7269a52cc4d1534da2824d32bced79d09462692bced3af2e7a4534881957b1352268c93a89a701320acca4584ef09d613b44d699d71e6626848b0979d13462fac5f4820d22de268440483e101324ff44ce99a7071e0d0c76a91771dae52ecbaf896525ae5664af3579da206268c27684eb17d62fa410692752e7a0acc9d789a701324534abd89a909de675c79989a122c256cca45916f135a20242798d652f3a3694cd399a532ea34f469493fd178253a4b6e89ad275e269cb9e83e101324ff44ce921117d62fa410695a1334e36dc8f488a92bd65d7c8c09ae8adbb336493a89a519da53549559b472ba24f3cc2a96e934a22d341fb9510a69b2594c274f3389de675c4d68809229a07049fe899d12d26624caa86eb3586266c4d29a1d113a3a04d568fbd2ebe3ccc3d38f5b06ea438ca17934cb3af08bc1119989134155ee4d389a307c249d41598beb17d20834cd294d9099e13ac24383012dfa00eca38957b1da63a3c1df822b33ae5b72881d14d334e6694cba8d3d24ea4ebc4d3973d01320acc69493fd133a4844b268c0f1f826c7c5f58be9342e0834ad087c10f7e2694676987d22065d5c26784eb1aca13bc27689ad10124dec06380d32c0e266caf89558a6f74dec6d398d9276a121c95e8cd707b60e84a1b93272232555c4d08c23217e69049909325255642144d692752e7a0acc9d789a70132555c4d089692eae4ff44ce828b051e59fc2c28eef25a258848959a66a10b570412282a7085e313c84297ef290655bcae89b471b6e3bbc229912b36494af6b9e93af134e13ac93a84cf01320acc95e89a717d62fa410683a329a25d2c1db9416a57b4a9417f8eb1086a52ec12394a3048a3a149f492bd318656f29dac1c1094613bc4d684ed09d65d5c93a80990566522c97d93b533ee3ba4d1390a0b1b356845f58be9041a4ff44ce9211275e269cb9e89a526f6070425184ef135a202427684eb24ea133cbab9a17334a61f4cd3997501320accb2698d909de26b44049275134e026415992fb26fe0f6ccfb58d9a9166364950996919ae369c4d68d6519da269469e89a701320acc6948c0f1f826c7c1ed9437264e4464aab89a1184625a4d209321264a4aac76f829d054e313cbf794832ade5744da38db71dde414c471912b0b1620e44cd92f52cb94a8696292a1086a3a4ca6858d989de26b44049275134e026415981c1276a67dc1ed98d8a20726943df87c12e7a4ebc4d38beb17d20834ad089a922064a8c4068f4aa54713bc4d6510393521efc3e0973d275e269c0e08beb17d20834ad099a72206202495189a9101222a41ed83e50f7e1f0493a8099056667da951d31909de22a49da98d89dbf269c2678099354247f421a8edf25454dee27789ad10123d2e93a80990566070498c84ef09d613b445493b533ee6a344d082cb1e963ba67749ac329620fdcaaf9a7ab1b3202493a82b3134e6a344d082cb330a4604c6c937aa6ff49d440492fb276a0acc4d381c1351a268427982cb330a46049bf98d9b1b266f4d6193b0a76b08b41119a8d134167de27784ed351a26dcaab89a09cc32024cc6573dae7a202427789acae7b13ccb9e889d1332169c436990b2d424ebc27784eb09da26b4cc688a912865dec4cc887911124ff44ce8beb17d23984b5088a912ca22742d389a703825a74d0b99a7134a128ccfb93b51f76684c4cc85a72399684e4d082cb3426438491053b5ad4222a44b2899927fa2674908969d17d62fa4d0b99a7276a52a491088f70f46571447991e91f0a43029dac9a509465a840e093fd133a48448e693b513423ef4b2895c4b3ef269425196a136ae07045f48beb27fa26743699211041a568416980612b063eeccfb812702360fdca6389b71342639cd80987b1e6a59fab9ed90b1aca49d4607964d1f822cdcdb9930d2d425e74cd399a532ea4ff45e09a5d36ae26649d78d29134e07045f48beb133a4844d8f9a172b42266c5a782d323ca5cf4cd7931f09de13ac27689ad12ca22a44d29a83094647dc03095831f7667dc1fb8d3d298e4c9c95589a118464ecca5f95fd19b2313cc138eb3204e57447da907583824d549898db736ca127483a8da4b2176d5c19689a4b1673e64c5993daa75f4ebcb5084ef2aa94ebe9d784ef32154ebe27789acb2171ffc15993fd133a5a745f58be9342e642c9d7894f13522694a059915289626844b49678b22b5d5c0e080cf019a581c9079914a143512c8de89a103ce5384d4553af934a1ffc0e093af21423a34279896924621bacd61899b0dda63dc4d1949925f6549cb1b89a8a143642c9d787ff214249d415993fd133a6694cd389a109e6) (q (ReplayFast.packedGroup 6 0x51ea9d5c0612102028481894e927553ac64d183e105763ac28ddc8091306557c44e82b3134621b4d1791bb2a794e1e9c3883eb5835a844ce82bb35814e46b5088a91332655c37893909e3b2f0480e8c0f17aa6164d83899f133a609c9819a711e3a2ce2980cbc117aa2cdc9808999133e2674b8193051e3a313a9acd3e7027609d41d08fcf26b141be4cf98ff05b241bad11d7af30d5638e8a687a72ccd43964cd889d21c9411e82398e2a7f722749fd5477934e51dcd1182fb09065d1a829c9ad20a657aa7a1d0cb135963ce2e285b931e53d962d985a731e53fe64ce899f24222f04a509a7717aa64fc7ec8b4f1ff26972b26d405322d4c6e69e91f326353ac6be69a20a06708bc37494ecb48b69148194e8b935a260c730ce6113594f967278e551cae58a2a1cc9a9091205d476393ea9e4f411c7938f8cabbf266c5a794331f653a164d1832d28e5528e7dc875f338d691625189a4a40357c4900573d9342088c9975201a4025cf44d596a109de5552c22d1fd048a46041179230ae7b26ac4d2973d133e48444ce81b52f5e480415893f5334e6114d22822f045a088cad089ad13424bec3fc9103246226a48c081753582024ca5182452e323a1411689ad044608bcaef82a5053a56aad22c4ef348a5cf44cf9211133a06d4bd782b109e650e49009845233150e64d4817528724f948c08f491d163ac29f2d2012e7a267c908899d036a0ac44d49733134621ec9f299a530fa335c8d18d271b4e35944d698452c9a5ebc6078fc1363e4fd47b299a7246248ccd538f43189e4094792887b0f7e1f0478f90489e4b515cbeb8f2513362d3ca1999b931f22684611930d27e65edcbf796cf2936520cda995b5308e5c0cbb68b391dda173ca3e58479aca397cc2395d11d12569c9a88ced2f1d3a266d390d7135169163fa9200b08b259427789ac9d63483cd605437b51e50dabced79d135948064d592011d6226acc35973d134a6d5c19696a1133e48444ce82b1134e2fa44b288a9308a08bcd228e89134e3ac4c22822f2d4222a44b2973d133e48444ce89ab036a61ac4d29b57065a123c1588beb17d21b1436599a5334e592416684f3101266f491994bd23022524b159a07209a0beca9a921324b5592675896a111522594c35973d134a26acdab8999134e267c908899d133613ccc618809113a169c91995352302698ad22c9a1348a5924b9e899f24222674c3589a5308a08bc4d09a452d4222a44b289ab036a6d5c196848f13320ac45f58be90d8a1b2ccd28f990b0a52ec818917909e620249d99233297a13ac27697e732be25241ec81cd209a462cb0b9535051e3f5ccde5649afc6025c27993b3101213ac276923323025a94ca681cd32bd480627789aca2f326842c28f0127ca266c8bc99acb48b13bc4d55845ad4226ac4b2880909de4fb2744c4ef13553ac6b9e899f1d623a244d69211308a20248815845934e468c4d54eb19d1226b475889a701325ebcb9e899f24222674158984517d62fa43629a450d964fbc4d489ab24024604b2489ad07aa0f844d1880935ea6762b24d6491d8a41f2900c9ad10126632762d6491d8a68b2c33c92130cd3a2627789aa9d6326ac27789a717d25cf44cf8beb0d9669143629211133a611415880991356468c40691031d6226b445497af334a6634ba094bd23022524b9d9155039a073c27999d9209a268caf483e1229a042c7449200b3b326b488182b1331a5cec0e68949115252f427581b501325ebc8269ad32bd2484c3e099d935162684cfb949507b6266cc6199629d6326b445489ab09d606d440697af1f2a0e4c7588eb91d6e5374cc68965297a6bd44a4973b2ca641340e681cf2bd2484cc3887c1337a67dc7dc8fa1247226e2881c22d220626b28d1c0992f5e267415889a93302133cb9896b335f54d869b091a2b5eb031cd7a53fda4b2450283ece8f2975440e11782232f3a4fb2b9ed73d13554f464a189acab4326b4117822323125e764b489a0ae7b5cf4cd2979d2b424bec9e89103133641f49fe822f045a5abc4d653fdae7a5e74cd293fd133a56849e88be92206266c8e389a120fa4bec9d789a701320accb4e8beb342e555c7389a1d30f66ab4baf84f31e42583caa881e503ce13bc23e949923023aec9525557901213bc4d651c784463a0c277920b901226b283ec97112de2684111907d1d070acc27982cb2aa2219a881c4ef05a626b4404896525f6440c91b53d1a5ea22744cd89a5018e128c9e8959d00c23a0c23e920aab4349d49d789a72e7a026415981c127fa2674908969d17d62fa410695a1334a669c27789ad238e4bd444e899b134a0b4c06384a327a25674ac1806121023a0c0a08fbb12ca482c19c833d27d2671c27584ed136e1324aab824b318a26828e3c4ef135a259493a973d0566471c9d789a709de26b4404979d1ce20264ad084eb22c24ff44ce969d275e269cb9e84ef056607048e382d332fa66f44d68809246246049f689a92f3a429cabd80c71ce20264cd2988127fa26749089964b10355acab39881207a59fcce797baa2c32684279822322c255ac27694b12acd6316b8c98c4b2fb4ff44ce969d24225cf485384ef135a471cabd80c705a620240e09965242555ee169880903822594abd82b30b7e17dccde99b932f955ee2799212a38f2fac5f493fd133a5cf427789ad1012) (ReplayFast.packedGroup 6 0x3a8cb5059d79416675aae9c2b32ba56bd60699af513595126a2489a4afaf5f5c4d655a5ab4a47fac08d86b302161debd79876b3cb12f4cf289acab9f135cae751a3a3465a827f4d17b1fd1532e15994caae635ebcb9854b7b0d652dab60d86b2d81683699d9a0ca26f656489b56b3af5e5acaae0d7af2b814bbebd792ee9efb3df44d2590bb21626aabc9d7931349430e86189a4b5735ebcd5c5949af5e6522bd3d7af2f4d40a681494449f4b2d3c08c8b4ca4cf5ebc60793331f82499c5ea5383a61a69d49c15aafac0a6abac9fcbc1327d47fe5ea899f293e47fa903d2071f496b565eb927535a948665eb9275181e3f02bd7d7af30d5411ebd7986aabdb61ac6078b37262a4cca7acd13d2d41481ed909206a12342444d653dda7ba26b278ecf1d135940ce81989ac9fcb1fe44d6594bb29626b2b63d6c713593c9e4b489acad2b5a544d65867b0ce26b27f3c98513594ace95989aca1c343844d658fd901226b2740ce811359417e82f89acb187630c4d65a9bb53626b2da4db4913594fce9f989acb45368a44d65113a22626b2aedd5db135951f6a3e89ac9de33bc44d652e7a5ce26b28c6d18d135954aea9589acaa37546c4d652c1901226b295fd2bf135968b6d1689acb45f68bc4d655adab5a26b2c8dd91b13596706ce089aca85350a44d654e7a9ce26b293bd2771359656ecad89acb30f661c4d65441a88226b2a66d4cd135947c68f889aca12f425c4d656f7adee26b2b9cd73913595ceeb9d89acad1f5a3c4d6555faabe26b29ead3d51359587eb0f89acac2b58544d655f9abf226b2aa9d55313595416a8289aca8af515c4d6555daaba26b2a77d4ef13595566aac89aca0d741ac4d654fba9f626b2a33d4671359524ea4989aca827504c4d65399a73226b2782cf05135946468c889aca25b44b44d65121a24226b289dd13b1359431e86389aca17f42fc4d653f192be26b2c38c8151359490e53a89aca19722c44d65959916a26b2746c945135966be4a589acb26724cc4d65055925e26b2b24c92d13593b1e37589aca0f71bb44d657f38de226b27f0c7ff13594c7645489acb0e725244d65035916626b2d53ca7313594cee45b89aca7f71bbc4d65a49af7a611ab15c9ad0de22014c4f509193561fe484889a52816267cbc5867d0ec258ac4b29a48a12342444d1887b13364fec3fc898336425dd44b289a526765804d599aa7206a61ccb58533bb6425dd4bd78c0f169e69e4999933b31924c3498e909119ae4c844d18fe127f66ae411197f323026284d079691134a33b483d8da7133650cc8988ec705664804be799092c92589478e9055326613ac8fe9a7f1b6e3ab42798d64a0ab6c848488ced19ae4fec8988b4f2eea266ca1997af24024cec7638fe120f62694bf9918104460accc8496491e3a5014b129ab9181e69e499998c9261a4c7499098a1341e5a4469e8da723e6260c69392ab361a4f3cbde93311a8a61bc86b95a709e63592d3fc9a5093613b41879a7f2ccd5926b24943f241e50e2bf9db212122268c43d87f91306627c2799aa6a1236c84bba97af181e2d3cd3c9333267663249868bd5133650cc7f093fb357244c41118ec70ff20aac4c182b32402121c4d28ced23ee34f48f9907b1b4e4244440887b10fe54f466c916729aa2ce4bf990552cee56fcbe78d2723026c1ccd792ab1d1a5ba4cc98c2530aa36dcbb6995926354246d908fe127f6269483d89652eea266cd49848721225ebcd5c8ec70ff20aac4c184f32196490cd5399e5313e5ac4d738945116a22dcc3895232aba21a481a886d315a3e4497587cf0fae541cb40904d27e24b0417b98fca1973f849fd89a512ca121c848867d13360b34d9097752f5e6ae41118ec70ff20aac4c182b322ce432c8c098a1321254f481e90311f2e6acc02b984907c2475497a90352a3a1af49d387370f4662d47f38f26a19713cc7f093fb134a2594243933b212219f44cd82231d8e1fe4155898336425dd4c41989f25f622d439d873530e2432c43490351fca3c34d4395071eb21ae48a095ed11c2411a99dd40b134942464cf940b13494fee9fd909128162692848d0c5212242044d095db2676260cd909219116a3b1c7f087f91dde548c97d86e933ca62744b4977532222694db789a10cce1d7433e899b05565ebc15984872cb661c47e28f1525923d34a268f0d0d7a3e747db9670b6df268c279955ca7f7267ca0589a4ace361247c5951f053e3a8a99dc9833642268490c92fb1d8e3f843fc8eef0dd24ceca0589a4a677267c33e933b2242268cb3899109fc36c8483d89a89d8f260cd9087ff134a568c39d85c70b8a5f629f8d3e9090e5ebc7c3920f02da4fc47518ec71f155dd683d96a0b4931514d249774ac5758ac7f09b2127f616dc39e873b2fb14fee3fc87610cfa502ccf193fb113a502c33e9b6f1f366c8483d96a12f5e1fe44b282232ede6b3c27991baac576c8483d89a8ac935a84bd789a904563d22a48c4cf29216c8627789aaa857303ca15940518466c84c8b8bc2b08f34f48f997b4b12f52d4c4b5967a96a659ad6dd53b35b564768bf991ca9074bd41fd886ca2ff393c729917ea7bb20244d0896927b941c64d4848120e15a364049a9b2d193c7e7858fc49e4b481429c9294ae8f2274c92942f10d93d1e4d0899b0eca22742c69925285e3f1c7a3547ba96a)))) (q (q (ReplayFast.packedGroup 6 0x56049c0977b2c9a26647d99b372d422d94ad6899b16c656049c08631241661ac607931d20a22cdcb2f964d20a25a848368fb32b5a266cbf189a52c9a0b644d58999366e5a845b28b632b024e04c0a9595263a4144dab832d09460184c898375316a3caca8657e3ac9a3ecc5b295ad13362d8cac095952fc62664d9b96a1270261ac6078bd531924ef4d838c2530b2199c5e19949331257bc8f2506d934e57c48cc565f933a62249de8c250cce57c4cc48e61297a1c5438598732cbe46ac3d1906d343223cabbdc9a1184665549de98c931123f9cb2689ab05a606d433396a1263a4144dab990b2ef63af40878111134a4db4737581b933e2f5cc0d9b7316c656549de8c251846655416c920104460704d839021021e0444c85950aabdf1c2cb2f4fb3ac9a482cad6899b30d6303cb50931d13566d5c59b94631f662f045e193bd091e13cc9088c2518466c1ca4f8bd5044606d415882d32be26624730961132164ecccde9181134e6524be689a52062128caf79878ab5b5934c358c0f2d4226ac59b899928d6606ca318fb317822f0c9de92111846088c1589b07293e2f5427982cb2aa257c4905889d2ab256b4a328e61134e4d7c8c09a631349473eb679b33239d3b46be38fffa80a5ba469e8fff2b715b6ebc79b12ae5f5cbc9525313865a26929f1d49b26ba5392897c9a71a4e6c24c1c5a49b492269aadccd3d36894cae9958fc2aeb73ed4c00540393322cdc8f291fead13303c4d08c25226251a2d9ddb3b133151ee6279af2ae5f5cbc2225589934a33b4c2b58dd8c1a6372cafc9a3065a0aec022994d32bd4db6253936d2b114bde4ce99ef28f2420c97b526f8d921ae44ce82bb24dd5b4e440887b2a79413e9b4904eab7f266ca198b4f202e56fcb698bc2a60b303c72f93052f796d16c1f9b45279d564604c95912b1e6cc4d95947ab6275eb4d89511baf1e42c2c00d8012672446c97c53f5a55643cccba9b092c265b3a9f8cc0f277a4fc47ec8c391876669c9fa9718b0af268c66c9856b487489c879530397aa2f04b1293033619509ea1392269fff303c7ec94052f263ffcc47527180ae61249389a42a3f36d948fc968925f15206a4091c4ab870314ae1564d89de26aab82d705252d4e766119a9f27396a7660793bd353a59329ceccd7181e5e3c9ce9402ad57303cd8896ab2eb542361c2805707ee4232967d275181e4b3aa7ecc0f29fa5694a0295b92185550e781865120cd6196d389864b27f64fc4ce5797b3c65e5abf5cc2313422f544cf9adf34825facd2a569f91c65a7a9c7ce4d1c92267c15d848f008a4e3caa197610d7a44ba8b3c9a3090e459adb3cda713526d94db393e325f158ce6078fd92c995ecebd994052dd234f4b199917279e611cae89312a60b4e7498257fb82565fea757c9a5206253a28bfd2f5113a45fc4cd5839a3e660e2da9db0936a5539669e9328ac7b05d415d963d29c9492679c9248afbb340c3e49126b557026418098c72e29449e68187c7224d5c4681896e32e2149c601f813d24e156a68f99b52b493349cd2459df81320f84085565bacb6677cad450e7ad4249d44d4899d21ce6aac25e97dd1d5d6aaeb5089a926de268cc4e9aab133a5b6caf889ab1da267548a69456b5572674d5589a8adb757c4b6d989d133a06acb509b6f13366b0c4d490e704563f94117949513423c9c91891811d5f26744d481752d4226ac7689afb1d5e4562db7d89d2d4226a49b789a3133a6dbc4ce9aab13516dbebeb914d1da162764d391a313554c4edb29312a88b3694ae893311fd736dc4d48da5227a3faaa00d2f928024712d89cd453271623ed88983ea6534ca4c4791f3362549a62798d649f8734a469e90f2b5e726846129af2a8d34ef49f852cf9782267480f9a5d259d52464d48c3928ea08eca485717981e5d9c8a09716b4af0accb985a5bb4b6267ab06c9a506f65832b53c099099e5a9c21b9a56aaeb026413994b52aea51a47e15297b0fa676cbdf58638ba6618aa83d2f5113a541ab82db332e095e769f78099057608bccbb979d27d967fe4d380991e4e5264c27918133fd3ca67949414a7e3609c90097c6b14f629c952925d9d924972bc2c9a5207a3b0cbc2547ba2823b3c8785377a6ee60aaccfc99d17825284d3b899f24222f54d2e9b07333d39ee4cd8b4f28664c0a73ec9a70132030c73e8e7b28f5687e4d28339343d4e6e02282bb035e0cb4247939aaa63267415d81692a613a3674693f124614f5e9eb85d9252d5b2e4ce81b52e656896d1289a6afb709c4bed4e5dab6a4a7a7f5d3351fd54a7e99a929e9fd73fac97c52cfa77a6a7294fd29f25f1492e8e292f8b2e7411ccb95b21b0aa6c84925547ba8f64b12cb8c223208e65c2d2cc9a5065a6962ca1d943259e26b2d71c2232f5e6b8a989c9ab36424c4a9d9d3b32d41568611695a0b2870accbd79942a40f481cd908e5ca5f3481cd9092f8a41357c490496cb24d158b6442962cb37f0cec8a688689d2f3a5c4d651e7a3ce26aaa01d4031349601ec359806b443411cd1056c9ad9266fc4d65823b0462692c3cd04730f16ce693a9b38afff5ffc4d55455a8aa2662d31d7af34c55976b2e89a49ed73dac4d651adb0d646b2c6ec76531b94d867939361135953e6bd794f8af635ec44d55693ad2626b2874c4ef21d226b28bfce5122fd447688e89a09d47) (q (ReplayFast.packedGroup 6 0x4d2aa33d64d28cd524eb269492a8375934a0d5399ac9a4e62ca8d64d32a14696b26913b1e4e46928ccd64d233145ceb269172a31359348c4512dac9a44b2890d64d2241431eb2690c6a17f593485f4f43ac9a3d0ac38d64d30e1490eb269242a19759348655959ac9a6562d48d64d352140deb26920ab35f5934cd75933ac9a64cab24d64d2c913b1eb268ec6a10f5934843507bac9a41eabf9d64d2fe53f86b268fe0a7a359349e8531dac9a4c72c39d64d30e540d6b269034b54f5934d5355ddac9a577291bd64d246d45eeb26917aa463593491850e9ac9a4fead8dd64d36355c2e4d589992e162274874531393564c4cdab570bae165934b5095f11cc15c2eb2691ef134256b44d596a1133222f446089a52416169c44e999526be5192ccadb5713560cb4c3584cf0602121c11199952e1661e4bf390372149488eb2696a12be25552ad6d64d2d42269caf89554a3df26acdab91ef065a26928f7d64d2d4241448f795f1233147beaf8964d134a6d5c8f78fb92b5a5a84caa89ab133e070425192232342504c818986b134e025ccb08da506f665d46278c0f2bda2cdc5eb9b73261a5fbc676899928d6675ca5b986d23ee2274d839b110b4e482c730953523025cd4ce5948b06864a941e18e80b2c35934b5095f132c255544d35223ac9a2274b509955189e269467695ad23de675c4cc946b296e6c1c3b589ab133e07042d3920b263a4144dab94a900be488c9199429230257744d3998b1b4a664ca9388bd1182483ccc494652d661c3c2ea85d71ef2493acc5d64d2d4226642d399d7113a52a491192332bba655462795ed30d6303c59b95ad17ae6dcc9c18ced261a5fbca3594b71a526c347e1899f134a016430697b7331647bcdab91f71eb25ef481593311dc25934b50871133113b866118ee12e0646e480293512a664be48e29b651fe634f49a75b07933226aca0290e919b146e64cc89ab21d25ff2b9ad64d189e57b4c358c0f166e2f5cdb993831f866d5c4d291f71a525ef481593311eb236dcbd8986f1a7a3512cebd64d23de3ee44d295ad133e5a84caa80612826675cb268c4f30d6303caf68b3717ae6dcc98697ef19da56044d29b5706ea0decbb396cf30da26ac4cf84a303826514818837706f213cc6b28061270647dc44e89990b4e482cb5095f109da13ac87494652aaa3984b718cd92e6a46e44d39181280a65841258da5360e59748f351efac9a5a84caa8c4f30d6303caf68b372b5a2f5cdb9930d2fde4e0c4d5899f03826d5c4d291f719da22744cc85a70b1a56048f7941306ea0decbb396cf09e661b46b28f132d2a696c4d38d2932c243a46d28cd9280a479a789d64d134a56b44cf89990b4e16348f7905113562274789922905a6671478284f30c1257c4b0a8f0d2c3e42fa8efc22f0446477a789d64d2d42482c78995f122053c4eb2695ad133e26642d389a50b1a47bca0989ab0946070444e920b20a26d5c78984ed13553c4e789964d2d4248ccaee89a730d6025c8c0899936ae2694ad6899f0b4e16348f7941313566914b2696a1246657744d3809723022664309860d36ae2694ad6899f0b4e16348f7941306ee0de44d584a30382227490595cb077e639ca9496b9324a50449ee90bf0f4e415491f9b07079248947869614b48b092c27596e29e2740c47cd99451e25504eb2689a5135656b44cf84a3113a482cc5a9412b2c359344d5899f0946070444e89990b4e482cc3590512d426d5ca9395f1338210b427684eb21d254d4b7e96e332c2585c8188291234148ceb2696a124164c7482895f1246556b6b26889d2416504cad69a450f461e949f99395282956b6b2696a1263a41444d58667134a56b4b1d889d1332169c75e87a727e65fec7e34ebdac9a22749059412b48b5934b509955348a26ac44e920b237a504cb2696a1263a41444d58667134a56b4b1d889d1332169c3d393f3262a3f1ad22c22f04464eb2a0ad6a113325814158899d282a19fcd325315823e048491f53f3ac9a1e94b50931d241657c4d455b07824e0ff408d98e72b954e5644e89990b4e4e542a29b06ab5b5934b5089990b4e637444e9381272a15142c690512c3e6c1eb2696a124164c74af89a8aab0357c4ac0964d360e5a84aaa89a72b5a2d3cc35931d20a226acdab8b371332630c90585a7113a398491b990b2a6a460411793f3360e56b45a7986b181e2cdc98a9a452c9a5a8473091812aaa269cdab920b1332169c44e9535318626ac6119a63134969169de9a772c9a5a849058e61230255544d39b57169e26642d3889d2a6a630c4d59a452c9a0ac45a78b4d13565a8498e9051241648dc1178e612302642caaa89a730d66d5ccaa8ebd134a13b42758121329a5442d22c9a134c626929f9cbc3203e4fccbe682b134422692d83d64d2d4256b45a68b4f30d6303c98e905113562cdc4cc899d1782407c9de8c2518464804d839a5d17ae2f540e09a452416619c2d3889d1cc2269491b94bd2c2a21b4c3984a300c241ec43c90d928266494b919a8b277e04848829a64b48b59345a68b4f13566d5c1999a45113a63f4a09558189e626aad9bd64d13326cdcb508b6516c656049c0931d20a226acdab955b11e63cac3d197f0ab5b5934ad6899b30d6303cb5089ab166e606cb26920b2b5a266cc358c0f2d422cdc4cc8fb316ca2d8caca9815366e) (ReplayFast.packedGroup 6 0x61ac8f789a1184a2664a358b37240268d2d5dc9a7012e6aea736c99f1356128cdab90311f1639b480755ad934a61ac60795ed36aa47bcd6c9581134244c4c4d931f133257c44d584f331863364a4d96a11cc24604ad69b57113a40dc2d395351aca13ac2768a032e1636949118d2934c6267477d867d189e5b3cc748fc32b6a61acaf69ad92b022684898989b19b25b3c9ae8bc136ae47dc6079b55263e526c6128f592d4226ac59b8ced280a5ef48f3902b09365744a9992f9238a6d9485897fd2e06523485c818f33663cacd638d3d2ee26804bda4efbad424c74af889ab09e640dca5e9867133222742d3946510f23984c3995ad2302630cdab953523de2684d31899d23ee3becc358c0f2bda6d54d6c95812262626c98f8cd929363594b858da5244634a41118f59311258143a3874b145e313c4dc96cf26d263a48418fc32c2e56d46768273280a676cbde902b2ba254cc97c91c536ca569c69e8d44b1135a8498e95f1135613cc81b94bd30ce266444e85a728ca21e473098732b5a4604c619b572a6a47bc4d09a63133a436459b9889178247dc77d986b181e57b4daa9ad92b0244c4c4d931f19b2526c6b2970b1b4a488c6948f59216e51e490f99b12dda56b4af896a1135613cc73091811332630cdab889d206e169ca9a91ef1342698c8fb986b181e57b4daa9ad92b0244c4c4d931f19b2526c6b2970b1b4a488c6948b3719da5ba4989849b094664748f35313a3de268416689992be226ac27998c32b5a6d5c44e90370b4e54d498992592d424c74a5e986728ca21e473098732302698c4ce90d92ad65c2c6d290512a8647bc4d082cd36ae47dc4d584f32be222744cc90372ad6630c66c96a11cc2088c828837b06ee0de4d348ced30d6303caf69b5535b256044d0913131364c7ca4d89ab09e6359427682231eb26d5c14c95cb189e5b3c7568db709aa450ad34da69323e4cbaaa1d8e32a7e599cb4c8fd111725434228845535c95bb6b76968931d26d4cada8ced280a5ef481595d12a664be48e29b652b4e34f46a25ae5b5ca20e277dcefb1dfe5a84ad695f1135613cc73091811332630cdab889d206e169ca9a91ef13422694d31899d2a864c74d0d91f719da61cca5e986728ca21e4c2d956b20a248dc66c8d6514065c2c6d292231a52088c9898f03369668f4a3d844f08964992a3dcb37311261acaf69ad92b022684898989b2dd2303cdaa931f29364144b5091e727f651eca025a3d935613cc4cc889d0b4e40dca3288792d424c74af894bd1cc261ccad6918131866d5ca9a91ef134223e44d29a63133a488cb85956b30ce616c7818911347a50a477d8eff2a8661acaf69ad92b0244c4c4d8cd919da5ba4d0d91f71f36303cdaa931f293635946d28d2926262cdccd686092076479cd08991db33e501281dc9a1044640ecd63812732393c0eb50899d0ca23c0c98e98c134e63d5cafd93412af14246b269090ac575934b15520bac9a482a89dd64d22754146b2690509d1b593474659ffac9a67fabbad64d2ee94e46b269090a7f759349fd939113593c76b268f1ca677593499d579dac9a5e727a3d64d1e8e26b2980d64d260226b2b46d64d2d1a26b274bd64d1d2d40ceb269032b2975934ca54fe9ac9a3fa2745d64d1d154eceb2693b2b27b5934c9e4e61ac9a3982829d64d20a54d86b269360a3cf59348f34e89ac9a3a2283ad64d20e96bd6b269af4aed35934bb456c7ac9a5b1a98dd64d26355d06b269740b08b5934c224f27ac9a3c9a73fd64d1cfd4a46b269290a79b59349e64eadac9a3ab2c33d64d30cd3f9eb268fe6b68f5934da35357ac9a4d5a86bd64d21ad4d56b269354af635934bd85791ac9a5e427b5d64d1ed55f5eb2697d6ad275934b4954bdac9a52f2959d64d25654386b2690e0a7db59349f6599bac9a666acc4d64d3311433eb2690cf135952feb2694be9d035934740505fac9a417a776d64d1dda26b2b6cd64d2db1620eb269882b1875934c614eefac9a3bbaa12d64d28496e06b269b80b5375934d4d577dac9a5df2da4d64d36916446b269910b5175934d455a29ac9a68a2889d64d2225576eb2695daa8fb5934a3e4ef1ac9a3bc2b45d64d2d1626b2973d64d25cd6a36b269a8ca31b59348c6552bac9a54aaa8dd64d2a356636b26998cb4d35934d3489aca58359349605a4fac9a693ad06d64d34194afeb2692beb45b5934d16597bac9a65ead17d64d345d646eb26991ab3835934ce05955ac9a6552cf3d64d33cd5b26b2696c8a14b593445489acabff5934aff5429ac9a50a2b89d64d2e2551beb26946ea9cf5934a735137ac9a44dabdcd64d2f7149deb269276b2b75934cad50f5ac9a43d2cc8d64d3321661eb269986abd75934af55441ac9a5102a66d64d29994446b269110a3e359348f85901ac9a6402becd64d2fb1636eb2698dab0eb5934c3a55e3ac9a578a9e9d64d27a5425eb269096aaab5934aaa589fac9a627ab7bd64d2ded5ce6b269738ae775934b9d56b1ac9a5ac2b47d64d2d1d5a96b2696a51359557eb26955eac6f5934b1b53d5ac9a4f52aead64d2ba95856b269614abe75934af95499ac9a5262afcd64d2bf15846b269610aa5b5934a9689acaaa75934aa95505ac9a5412a2bd64d28ad5576b26955ca9df5934a775559ac9a5562864d64d219141aeb26906aa9f75934a7d534bac9a))) (q (ReplayFast.packedGroup 6 0x5b0467697c4ad835b04d7695d12b6a5ec4c8e95ad133626844d584ed04460b3424d9b57065a120c2469a3b2cce1144cf6914324be4234b36591da9161134225966706f6450ab0bd0372d424c74828899922f65b64b5890e92b19669e81b95ad133661ac60796a1263a41444d59b57166e2664cd38c4f2eea65548bd96d92d6243a4745958d134e26844d28ced1e564604cb89617323a669c627917b2c2e6d5c4d299931b4a3594bba986b181e57b4daa9453261a4c8467691f7264a5a8498e90512d6243a4b6c8999206e5634694958132aa2684898989b2b123f0cada96e92b5a266c4d58f2b134e3a2c8c0997124022d3c7ac97bd2d825744a9992f9238a6d94858978f26025454c1256179356269424d95ad13365a84caa89a1059a40dc8bd910336ae4b94bba89a730d601840e0818f316207e41398e9f0532585acd3d86b181e57b4a29930d1aca6d54dab90252806669c6769405134a47dc99297ef2dd25b04d769890a8a756b45a798c9203a514c5e05aedb6224caacd3cced2b5a2d3c4cd958130d6303caf68b37334e6bb4c358c0f2d4257b459b94531782407c98697ef2be255546949743280a6c24adc5aeda61e269498697ef2dd25b04a029aed3021669eb5099a71a5257c4aaa59a79aca5744ad68b4f133661ac59b8999334e6cccb09913133b647946119b3728a62f0480b94fd2be235947ac89ab36ae642c83a95a71a7a3512d9bcc231aca56b45a7986b1eb26d5c59b8bd5134a527ccc994fd1b4a54cc97c91c536ca569c69e8d44b34f3594ae895811eb26d5cb679405334e30946119b372b5a266cb508d651eb226acdab8bd5093a063c0e095f109da13acaaa990b20ea269c4d28f2b23ee66cc69e97bd1a8a569cacb8fe6b66f6cdc6b295ad169e266c7ac89ab36ae2cdc4cc9453178257c4c8593b320ea26948fb8d3d2f7a351484c9972b66f26948fb99932f7a3694a9992f9238a6d94858978f2be2267c33389a52d42480481b95ad169e266cc358c0f263a26acdab89992aaa3984a5e93b3134e4604c398f2b32e24c045b28b63366e18cc318908ab34f3594ae899a72be2642c5ea945317825604b6794051aca56b45a7899b30d6303c7ac89ab36ae2cdc4cc89a523ee34f4bde8d4520ea42c4ad3978f2a2a6032cd3c9a51aca5744cd39aa32b025b3ca02986b181e56b45a7899b36ae2cdc4cc91f72f7a5c74858978f2e065f1ca4f95152b4e34f46a2571db6ae3d6480892f9238a6d94cc98da4a80756b45a7899b2b0261acb6797433666584c5e0945328055b06dab91f7362256e2ba1d5ad2b025b3cba196c0b2e36d5c4d5832d091e65c27f3d771340162c64d0818f2b5a266c4d2806136ae26ac795849d206e4144bbf93ab1c9e62c4228966ea8a740dcad6899b2d424c7482889ab36ae2694196806128a63f9cce0841d089a112c20f92372e3a655481992632cdd5c76ad6971d1335669e7ac9b57334e404497c91c536ca3694cc989a4b34f5604b6794051aca56b45a7899b30d6303c4d59b57166e601ccd399a5134a3cac8fb8f8b2f7a5654d1890b0b00f2cdcd2e95812d9e56b45a7986b181e5f1cb8190c32162601c4d255ad934a56b4c358c0f2bda6d548f79ad92b022684898989b263e2cdc5eb9b732e162f04d2e96892c16403c6d296a12be255546948ced361a3f0cc749a2128d656d4958546bb1d233b4ad6899f1356128cdab91f7065a61ac8f78b3717ae6dccb858bc134ba5a24b5095f12aaa34a44d389a113325ef4861940528d633645a698c331fe6b2403083fb079e0e4c81c98a334064a2a958d8e9344261acaf691ef35b256044d0913131362cdcad68bd736e65c2c5e09a5d2d125a84af895551a5233b4d86902b2ba263a4d10900f1b4a3d64a998feb25f24714db295ad133e47bc4d0818f2d4257c4aaa8d29133226ac85892b12e1656b44d5946b2b062d32958d7fd09e6630ad10c3d11ac963a6b5095f12aaa61ac60795ed36aa47bcd6c9581134244c4c4d931f166e56b45eb9b732e162f04d2e96892c1634a46769b0d1f86267c4d584a336ae47dc196900f134e2664c748d653186336411194052f7a40acd108b4d288a063c958906f22ba410c2289314b4433d648078da52d4257c4aaa986b181e57b4daa91ef35b256044d0913131364c7c59b95ad17ae6dccb858bc134ba5a24b058d2919da6c347e198e91aca56d4dab91f71332630c66c94052f7a40acae8953328d65ff48589b65238a481ac74c4f313555c2e4d596a12be255544d391ef13426d5c4cc84f3318640dc2d3889d2a6a39848c09a631349403eb5095f12aaa269cad6899f23de2684c3589ab36ae2664267900f318640dc2d3889d2a6a088cc8596fd2e1663a4be689a509460ddc1bc903134424744cbc846d1dc64dd2c74d6a12be25554c358c0f2bda6d548f79ad92b022684898989b263e266480798c319b2526c6948b372b5a2f5cdb98bc134ba5a24c748fc33362313c9009af71cbe40ac6b295d11f6a6d5c4d5990b133e3d6483a97fd216166c64ce970b13325a84af89555134e6d5c807889d206e169ca9a89ab3186642ca5c99b10602121c7e98e61118222f445d91ef1342088cad6899f30d64c7482896d92b8e67bc4d2938d2a4e5f9c3d2842d084a4504d1597991cda53ac93d570b940626aa807c4f3135551ae5e095ad17ae) (q (ReplayFast.packedGroup 6 0x6c348de8fc3056255f4a468cd92e065d6a8e7cda536415d6ebc7975a9eeb33b47ba8cd9239e5a84aaa8d29134e3984c358c0f2bda5dd46278b37329a4c3cd3a930d2fde5604b059b57134a47dc4d5832d133e669c6db90371aca56b45a7899b263a41447ac8999361a61b47e194052f7a6c848158da52ba2121c45d88c11f6a54349aa87a3324254d4cca97e71342308caa597f12f81648641999209eeb473cb508e6130e64c7481b94bd329a2f544cf97752402313ccd395ad169e61ac6079051166e26649d992131eea6bdc44d9019293d473eb5095551a523984c358c0f2bda5dd46278b37329a4c3cd3a930d2fde5604b059b57134a47dc4cf99a71b6e40dc6b2931d20a247847e18ced21865d6c81597fd288a574490988bb1f6a54349aa883332415d6e69490c32f8a40ac85890052eb55606ca68bd52eea480462795ad169e266cac0986b181e473aca6cced2b5a2d3c59b994d17825a84cde88f7133223e48d590172be2398445d8da536ae26948fb95551a5261ac60795ed2eea313c80f9a752e864c34bf7960b2402669c6b2986d23ce5014be28cd927666bdacded9bd2b5a266c4d280611356128c81b95f132165dd4627994d17825d0c90099a730d6303cb50931d20a22cdc6769587280a5f1466c93b324266bdcc709a5d2a1a2f5aac3d6a12be255546949775189e65345e0974330d6303caf68b37203e4c34bf799a713560704ad6899b05a626946769b0d30da128cdab91f7206e440c98e9051246e642c7309a752c1626749008d65169e3d644cc97bd2b0e6d5c4d291f72d4257c4aaa8d292f7a26ac25189a72eea40dc881990b30d6303caf68c4f166e65345e0901f34ea5d0c98697ef2c160704cd38d652b5a266c7ac986d361a6bb48f3902b1b4a5744243935b25e23ed483a8415085a109427695bb2f32512c69e8d452b4e35446a99a1536160ef4c1b95cb2ee249e2ac3daed23ce40ac4d08c231b4a57449d9958726b622f44608fb520ea33644758415082e42c4bc787a52b7646b485f907f17ae14bcdba59bdaeea313cca68bc12e86266467690372d424c7482895f1246e26ac0e095ad13360b4ccde960524923364a02986b181e57b459b901f261a5fbcc3689a509466d5c8fb95551a523984d3a960b334e35948f38da526b622ecd1596a12be25554c358c0f2bda5dd46278b37329a2f0480f9a752e864c34bf7960b1a5226646769b0d1f866d5c4d291f7206e4c74828923713560704ad6899b05a666f4b02924919b25014bde902b1aca57447da990b1eb241d4730986d334e479c6d288c1117a22ec9008ec71e7a3cfc4d08c252dae3f448989b71300d68aec1087a534565434ac15249933216b42d8899d2d426b4c29c89152aca590c924594dabe22694bba89ab2b5a266cc3596a1206e440c27584ed05620704169931d20a248dccde8e61230255544d3990b36ae123c62799a71b6e3594ac08c0f2bda6d547ac91f709466534a749535242661e4b8696fd2fce336461197671b4a4094cd5989b2d9e33b4a4d8eacaeeb40dcb50931d20a261ac4d59b5713325dd4caa85b322f65ac47459617134e2684972822f134a460489c84a3328a698cca497cd1d5e54d2ca2d9452b5a44e48bd89a52d4265544d08d3d2eea33b4dab91f730d6303caf69b552c2e3364d6c9321264a34a4ac09131313656247e1899913564b94612931d20a25ac4cd38d65169e3d6459b8bc132ae4fec77f8f012356487c81193cf304e5744a028fb52f7e41d2ca2d5ad227245ec4d296a132aa26841558d3d1356070498e90512d621ce44cd82d900c2128cbba8ced36ae47dcc358c0f2bda6d54b0b8cd935b24c849928d292b0244c4c4d95891f863a2c8c089990b664b944d399a7206e3594ca29a9730464eac96f92f532ea54d49e79a63288a121c45e99fca273267cbc196a11d1661cc98e903722f652f482896b121d25b644cc85b3334e1ccc39c91392a1a1e8c3d28f8934360ac4a0a899d34ca14bc80d90d8b4374144cd396a1263a267c89c950d0f461e9cb588733166e4c3c5ea961719b233b4c3595ed32aa6b64ac089a12262626cb749b57134a47dc6079b5526424c9411789990b6626ac97297751a52269c6db8d652b5a2d3c4cd8f59343661acb50995513425dd44d3931d20a25ac41178e8b230269b4cd3899f227254343d192012c2e336467695ed35b25604898989b2dd26d5c4d291f7181e6d549909325133234a46db8d652b5a2d3c4cd8f59166e0dd481899712fe259dcccf93011cfd686eb339a1b093e125c8d5949f2d125014d908da52dfa5ffc1ec83df2f8540668d59019123e5d4273fcda51cfd44e64cf9783166e4c3c5ea961719b233b4c3595ed2d426554d6c9581134244c4c4d96e936ae26948fb8c0f36aa4c849928e8b30e62664bba8d29334e36dc6b295ad169e3d644d588f9227222eca4f8da52d125014d9059a7934a669c66c90372b5a266cb5089ab36ae0cb424d94032be201840e082d322064eccc5889a109da13aca7681851d3a114426a99b32cce3a7cc685403b34e3364b0b8c4f2806514caf893b2a8a7669c66c9617189e61ac4d09131181e309459b94532b5a266c4d59b57036a5d3cb208e4b2bc1514ea469703044656b44cd95ed36aa514c986958131364c7cdab99931b4a26ac24d91f7065a35947ac960b35a2) (ReplayFast.packedGroup 6 0x128c0e0935aae8b61ac8bd89ab09e6219c909914d23d5688e4d5832d090e688c6db840f0936522ad11d86b19da688c1a794d519b20f5c6b289ab357a0bdc9a491f722f60c0469382fd1a7a55548f9974525560aacb44986b22f63f849e99433135644c47b285bf0b8e171459c95bf32225adab44da2f2a0e6ae47c556b7b0d6577c5ea96b7181e4c34612968928765014c4d9a49225e57447da9800b3cf61acd1189ab3372679c24393d9082a5cbcc3599e7135666e4d0693d91f2a548c4d29a23274a2674243832d2be23d0cb7d9ab930d55bee81896fb30d62694196953d2aa64e2ca54981eae5f693c940986b0446679cb9789f7210657b44cf89ab337268349ec8f952a46393472589a534464e944ce97af2f0640dc243867d065a57c4c4f98ad05664f94a9e90312aa60d84c9592050082475c8e59629303e3e7476694a928e24e2c8ca8e8d335e50944dc92eb2fbe1f5ccfd572fb0d626accf393d9082a121cd1199b92be25cbc1179a4f33ca4aa2b97d86b135666e49ec99e7082a2694d1193a5133a5ebc243832d27225cba9ecd86b134a688c9d2899d2f5e26accdc99e7090e4d24196917527b205b420b93912e5d4f66c3589a513564d248ba97af33ce54ec7c38f9127b239e47af986b134a688c9d2899d135666e4cf393492cda4e44c15566db0d62694d1193a5133a26accdc939130d62694af6899f1356688ccdc93a5133a19f4cf397af13ee59b48419a0d206e121c19695f1134e51c4c639569331a22f4ae393592a7a40c47c59ad322123afca9193992aa668da7afcf5f30d62694d1193a5133a26ac9c899b89ebf269c1599aa0ae5f61ac4d38099099e631cb978f5eaad361acd1189a513560cb4cf3848728e266e481b95f12ad24a049c9916706ea3afc23d94c4a72761acbd789ab2f2a66e2ab4d86b34465ebc4d599e728e266e47669794b0bf569cdb3566db0d666e4d0684872be2693c89b9ae72a464a0415993e52a7a458caae8ecd28e1482e0b684172949679eaf889a92aaa40dcc3589a9135666e4cf3822f349d679ec3589ab337257c44d499e7134e02644d29a23241640c4196998d23024a94bca95c1344a3afcb33849f092e13acb36520bb0d626accdc89a9263a57c413a9a4f045e6c6c90589a92be25552905c9a724164144159984ea74b61ac4d5832d337257c4247804505764e94279836106ea40c481e985f012655a4bd7888528a226a4d27920b2a595146c35809328a258f411799e4b44761ac4d289ab2692688c4d4830105fa0bdcba2939330d6688c4d489ab060266e49c889a6a7272674a989393008a0aecd6d8e7927b15d16c3589ab337257c44d38fe127a626a4d4a899d30d6269c4d5939133716a56c359175352a0234ba28f86b44761ac4d599b92be240dcd119555331a269c8c0973905f65e529a4d86b03924d22af6d5ed30d626944d599b9357a26a419684a3314a4d949d395f1206e52fcaaa998d349e269c8c082f504464194c24986b05b2393c9f3977f07460624d6e5849b0920afcc3599b91352088caf89037331a5ce48c09555134e6834828931d134a128c196806124ea5cecc2793e5296a4504a888eaf340e3e5c02098b3270254fcb4c951ab09361accdc89a9044640dccc691812aaa269cd069051263a2694251832d00c249d47c590312a223abc7cb98490082583410798b3270254fc1fb83fd2d0a6d0aaf6c9ab30d657b49a589a500c24d94cdc945d2816269c81c8ea1056661aa750d86b134a57b4a2e8ea11d0a4c74cdc940b134e02649a5806124ea57c4828998d0446613c8c091412d624a9281cc9a928e24bc4b589039044661ac1968487318e450425199b905b2018493a95f13556693476782b9275640f47c598e736a20edca6c98cf22b55366c3594d9258603acb2a5065b0d60b64139906529f646a2bcad86b05660aac11193e52f296af6c358301357a4dba8add5532a3d59561fe8138a75741449d556b1934a0cb472c8e571d7e59ba750d86b263a66e44d2940b134e128c196934b00c249d4af88ea12c0a0aec828998d341a6b4cb5882232302548c7a19553336a63acb0696549d4361accdc934b2be252fc04c936505b249d47508f93031208948ad97652a213a86c35931d134a128c196934b24ea40e4828998d341a6b4c111984f2e76548c75082751d5e484aa88c9a509460cb403090312a2262d49c49552a8bb61ac4d284a3065a66e416c80612be226749b798852a62123c02282bb274a05bc4d483612a560dd4818945d207a6b6c050967b2aa63ad498a922cabdb61acaf889a52bda26acd16940b26de55544d45a2db0d626ac9b599b9135268b474555edb0d666e44d5586bb0d613cc4d5586babe261ac60795ed2eea313c59b994d261e69d498697ef2b02582cdab89a523ee2f5490099a71aca5a84aaa8e611a523d6445e8da519da61b48f394052f8a33649d9891536526bda7acd6a12aaa34a4730986b181e57b4bba8c4f166e65349879a75261a5fbcac0960b36ae26948fb899f334e36dc6b2931d20a23d644d58f750f4a6b4ca868cd919da22ec9ae9405239d3dd64cc8f750b625824b5095551a525dd481b9103263a414491b986b181e57b46278b37329a4c3cd3a930d2fde5604b059b57134a47dccd38db71aca56b44cd89ab3042590cd458f39134230946769131059a))))) (q (q (q (ReplayFast.packedGroup 6 0x68d49b58d65059a58029b5d86b2a762d3c7518bd5133650ccc4b8bc1133e3f4c90893111b4e56d49b55669a6a64d5a9b5cd3d2a76266c69489a719da5f1486195b91a8a57449b595972b4e6d9a9b5d86b19da5a449b583e12cd14daeb488ced33ce59a666b978f32726d9ab00d86b2a76266c4d384cf013226ac27483d501922694b00833b07f659a47c582ff28e24dac1da83bb1d7e3b241c9966730ba127c24b805d22ea43c2c4bd86b134e5ebc15393ee9fa73f4cc3589a7133a133c04c90472c793f4e81b917b134251bcc4e553bb0d645ec15985bf2f5e54ec4d384cf013226acaaf9a29113a268c8a69a2f090e0c047e996fd28e23b241539896aa7713cc4d54ea393563a8c4d1953b09e6557aa9dd86b206e54eccaa89a11d46268c93a917b1356266cda889a92a56088caaa9051341a4c74d278e6135a6269cb6c8f432302548c8849639134a128c0309553314e450478c824b1f9e5814cda5b51b0d62694da8996d134e65544d084cf0132266c03089ab09464bc481b953b1d46268c8bd925d1f165b946db90f730d665544d0899b134a65b44d384cf24ba5b946db818f2a7626ac20784a336a2455c26c84d51f166834828806105b240dc75189a32c06171c2e295232aca1e948da9071364d43deaa990f731d66b84bc2525db0d665544d0927504466282b72d86b341a2694da8996d134e266c03089ab094640dca9d8ea3134645ec7c582ff2c625b946d39a4f35a65a3ca91935f2aa64974a3856e5aa762694da88f8b133626ac676963130d654eccba8d3d1d46335ccaa8b4f24ea65b44d389a1099e5b945e09a512dd234a44d29b512d2261549e78c25181e44c480a9a7926666b64990949b25565f3c6b295b5266a5744b73924ab6a361ac4cd806132aa268416c8ea3134645ec0509b5122b565b6c3589a51a7a65546129275181e268489890151d46335c5a79a7926666b64990953b22f626ac8f9940b32da26745e18f2d24d205d4d28963f293633b469392ab2dd25554a288da721ce5a44be795b51b6e615499a98392ba25b9c8e29206abff45ecaff887b2a5954ee4d584f32a7626944cd9a1f1d46268c8bd89ab34f66754aa9553b9d46557c4d15a1fb0d626ac751813d1336268c279955ea1ef61accaa899b134226ac87b9a1f2a756556caa85c7210e1714cbd5955b0d63c9ccaa89a9210e49d48bd900d206e6bfc4cd92e51d46268c4d582d32632484c97a89a50946502c03089a72a3e0264ca582b3018e5cc4c7d914d35c2486cd658e7cab4b56949139a43280a56d4da2929eb5ff3a8c4d189ab09e6557a972d2e50b8a171c843997aa5cb26ac4ce84f3210e3c9c75189a322f64b94c9e918928ae26a497d914d35fd4b96caa89a7234626aa751cea313424b94caa89a8b0bf5744c2f52e593564b9475189a1210e26acd738487134a128ca454ea3b0d63a8c4cd85bf22f62274d1789ab27b626a49b792f126b608bc4d2940b26ee269caaf8099099e4774ae053dba4ea4d6c8438c0f1d462d34d3c933335b2266c8988c25202a4f6cd28931f30026af48bd9554b57b34a4d419abd1f856006c0091f330d626949ad8ea31336269cc0089ab0b7e4df404c84a332ea22740c1973cb0034f6cc008ea3169a4d6c843927534a2266c69e93cf22fe45ecaaa517f9a526af2c00d8012ba2359427989aab0033ed4c00917f310a13cc4d5517fab4e45fc6b25801b0d64df493a8ea3133616fc9ad822f22f626acc0091f91b6e369424e840f090e3eec81b889d25665554cc6955f345e535c4d388bd11822694a5c9aaf2d4d4f6ec3592751d46266c9ad822f22f626ac5e08bc309e64f6c4d390372566557c4d28eb1214a4604c6d5abdb57a13cc4d55abdaabe5622c42d86b310a3a8c4cd89ab27b6269c6949abd1fd634f4d14955f1a8a26946768cd923ee5ef4a0282cb30d626ac9ad8ea3169a266c2df937d24ea026424e818f113a2694b9e92b3206e0f848438c25045e44c460790e1265e395c187974524b259bc5e0920529524074a3498590e661cd439c8bd71e5251e2997c22f210e4cbc82f90811eb63d0c7868735244962169b78feb30d6063c4d5849d24ea62144ce816f035e0aec022848f1d46266c2df935b045e45ec81b889d2566557c4369a2f241226949cd91eb25f609d404993e527ae4604ae7982924ca48a2b9ed86b210e08bc93a8e590566070416587352e7a5cb4c6b81f8b57b61ac4d58ea3133616fc9ad822f22f62274aaf9a2f134a4774a0589a70132133cae053dba81626927ddd86b26de26ac97889a526ef61aca059376a2ff13cc4d5537da6fa0b2c8bf537db0d626ac9be8e531ca2393c7cb8fbb031e2694d2c832d0946502c1bd87a71d5e269c81b905127b66af498e9306b57b26a42439abd2e1145fec35917f2fb626ac9be80411ca639447278ea3133616fc9ad9087045e45ec4d29a59065a128ca05837b0f4e583475789a7206e414441c9a2f2bda420493091871dce09dca2784e121da3fdc75a82f52a9e4a6c2418edca89f5934a27517f9ca63944727935b210e26ac4d29a59065a1e9c228917f206e4144d7257dbb0d60ae410581572fb557b6c3583e1091a495c27492129d4761ac75189a707c257b2751d86b22f626ac4d2940b26de55544d4535bb49e4d6ab39c9a92ce63a8c17b9174a6b726a44d59ae7134a) (q (ReplayFast.packedGroup 6 0x26a498e89150cfa08bc4d390372fbe57aca5e9783230261cc86c92f6a777411cd6989a8aabf61ac751899f22d6267487497f3045e411c4d4917b0b7e0accaaf9109277650f448a987121961e2ca77923b30ce46644d390f52c92235c92350f5ad9243d4841951b27a261cc47a924ca333411c4d4917b2332235ca82555fa08e26a4aaf89a72bba3a2aaafd86b3636557c04c82b3045e52d48c090471d1626a2aafd86b134a26ac4d1832d07c2557c92c9b1b1d46267c8b5899d0cfa0acc3b085bf210e268411790471352619ccf196f91c9e3a148a593a72d3258a49e898732e76546c9c088f5283e47848725629a08e26a48bd8e60adf361ac4d183e12df23e2cb1490831f32460495f928d28cd557ec3589a3134a26ac19683e11d46421c8b5899d133e19f43b085bf208e26a490280412abe678cc9d8f9d206e5f9cb4c979b1f1a22748288583270d64eec35904713526c6c8bd82b3210e2684117962923023982d14cd652889557e4d191e1134145ae4d5916b09e6557c8a69a28aabf45ac4d584f32abe61acc9d89a7135608bcd8d9087134226947589181208e3a2c4d4593ba2f6411caaa89a8a2d726ac27990e92fe6411c4d4917b22d6268c884993b1fc2577443d88712d1e432ca77883721e95b9e6d289a91a7a56e4ae891f92dce4a5c99c9400b277411c4d4916b134643a4bf9993b0b8e5592c9dd86b1d462f54843993b3636303c7e09ad9134244c46128b4f31f24ef4c4d931f22d6335ca4d82bb208e26a44d1952b32b634a44d28ced2dd26adc7e1899f263a269cbf990e92212266c4d584f324d208bc8bd955333ce4b04c3599e73636421c4d08c0f184a3a8c5ea8b4f31f24ef415d9047135245ac4d1952b32b634a44d28ced19ae44c47e09ad931365ba4d5b931d134e5fcc8749109133650cc4d584f3045e267c8bd902b206e4144bc195eb317252f4bef96c930e62ce48ed9a392ec639ea960d4452582126c82895eb317253ccc27918123b6643490291411f5652a4c535ab7b0d66154d5b9690b3cf45ec8b589a32fe643a488489ab09e64d7cd05516bb0d6421cd8d89a113360aec117916b22f6411caaa89a8a2d7269c1f0916b33cd411ec359047290205d415d89ab091254ec7f08ea3133e45ecb8989ab09e654ec7f0924328a23e54b7b887b2d1e4442b7bc9ab28a21054921917b290205d4244953b1fc2268c17b96f72bd55c4e4d08f27210e5c4cc9e91b333ca4bec82c9439036a4e44a0e5451aa764e44c3590472a7645ec921948128a226ac4d28e45352a5b4c8ba90cd1f2654c4bb089a30b8a548c884978ca19b61aca9d90471fc245ec9219481135639148ba8f871e924604af55761b0d652040ba82bb13561224279953b1fc245eca98841703625d844d190cd2bfe44ecb47975328713916c358e431c89490ec35953b1356490c0468e4530d6490c99d99592a464bec823917b290251440ba963f134a26ac244921313460114a96986b2902411c0ba963f25f64ceccac92432426268c0228fb122f626aca9d8fe1134a548cad1931d09123a8c4cf8f9b352a59cc17b963523025a0cbc491d501f24bb4b15904920a63ff4ad7837d1096211c93785411e121e7cd4392ad267e1d54cd4552da29654b40739507345d39167228e4721226bea909cfb12a4626aca40848909e654ec7f0917b10f6484caae918d2d1e20d4c8c552db0d645ec4d5953b1fc2269499d99592a46568c98e92fb290213ccb698f8b22ce50e4a9699e4a48761ac8bd89ab2a763f844d2933b32b2548cad19243208e5204a288175057613ccb1e9845230209ccb1596d32aba21b44d19031344622744cd55af935613cca9d8fe122f656ba73dd86b169e39eca029304a9b7536cc355481933a4e44a9d5a23b0d654ec4d589a3090e688c8ea50119efa42c49a7901126a6520497c553b934e54ec4cd8fd3312e61ac81b917b1342578c751899f2bb61d748438f270cfa46ccd069783218a44dc3338f832a462694063939f0e926b9c88497df35e25a1ad73d86b1356421cd73917b206e51bc15984cf1346121c18083e12cb60cb48b85897b12e3f4ca9d899b134e45ec95d96df1cc222fc460911323c2268a889d17b1cc261cc81b931d297a693cbf98ea3133e5e0c889867d22126b4ca6695230a665f7c82756dfb0d64aecbd789a7099e0264b6f822f349d4aeec359037134e133c04c917b257605cc13990512f5e5b7c14a9844a57761ac7518bd52a762d3cc7c92bb226a267c7e99211312e2f04c2c97cb22f668d4bd79625263e44c44cd94331e3a582c81b90871b4e34f469489a713563bbc89b89a519da47840639ab909e6548cd8689a319ae5a446b292131f865014bde95b52a0e56e46a2997530bd68d6a9d899b134e68d4c358ea317aa54ec5a798f9312e2f04c2c899f1fa6484489a97cb362e4c44898899b28665ebc78e92bb263e582c6d389a7013226ac8f08cd709e661ac4d589a50b6645ec81b8885337e266ca418ced341a4144751899f2f5e19f46b2958d1fd20acc06384eb04466ae4d59919f23fa5a447c58ead34fe36dad1ac9a323c361ac1f099e6a62361ac7518bd52a762d3cc7c92bb226a267c7e99211312e2f04c2c97cb362e4c7c612899b286634a459c93112c16411c8f08fc330d654ec4cd94331d46267c7e99211312e2f0459c8b4f17aa) (ReplayFast.packedGroup 6 0x419ca7993be9c8744249ea9b669c8f36dc9aa5517b0d6693caf889a7013226ac81b89a11e4e545cc358e471f1e390caf88f2b134e02644d590370566268479397b9073e400c9b0986b1c86391c9a48e5332ea57c479597b9073e43544d5916b09da313c6b28d3d3662395c66b8d29134e031cbd78c0f184613acbe782ff28e261ac4d382ff135613ac72b8e431c8e394caf88f2b2f720e7485d9077073e43548b584ed2f5e026406389a11d920e841de83b507763b347408e5b1dd612048cd82d321fe4fbc917916324f151c6a3883db134a33b4a16833d00ba2f04c6f94a101fa40a49998b39204a407c8fa9a0f35be4aacbf796e930aa4f3cae88fb536a64c9cb6794052f7a3514ad3901105a64a14db353619352440c9f6907b26c25a944d2942d1fe9545ea8b8f8f206e268479393ed217e1e94a7755179352133c17f9517258a3b2475f83bd134a0cf402e908925ea4c2caa98eef107e3c8c8845011b0d645ac6278bc1184647d4b6794052f5e303ca509333203e6b7cbf796e930aa4f3cae8948d2e065e3c8085b53b0d6394c0638eeb09020e042338497233649e4169922ea1ff40dc4d08f27220643fa8cdd86b206e0acc4d08f27237a4a1487fd9c12501396ec3580c7056626dca5882c70216396c87f4f2b89e626aa833d86b349e267448a899f1f3a394cbd789a701320acc4d09aa123fa420cb359719251f2684793928f20cd458e24b89a4a69357c4c3593491356458c795931d19da2694bd78c0f233601145e094a126662674d27835106820d340209b5322d6313c6b289a707c2026469480c7286640dc159920113423c9c88193ed29323bbc8de907b23020b4c88492a51a7a267cd3b94f31d7e65d4c6e912b0cce4e0cb338b39169e58ec955930311764f3ca225163b0d64d248cd9a4f06a26d4c4d383e12f5e0264063903705662684793903d22c63f24af8910327da574ccff5349b0d65ebc8cd9a4f06a20d4c1a0834d2692269c1f080991356031c15989a11352133ccb484eb28e2659cc3589a707c226a4a3889ab1d7e3b34940847b2ccd659e81e916332ce6aecba583b71d0e4fa47408eb530d6031c4d296672b56127c24b90eaa33761ac4d383e1013226ac06382b32336042c8b182fb1fda61acd279b53134e0f8404c82b323b657c4c6e4fed93523fb476158dda06e268479393ed1dda3b1c83d9564aba73bb486590be9d8761ac4d383e1013226ac26784871d860d829a4c9ab26922692da9c4f31355693e4d584f3349d4a16c35903705660ab4af891029cc352b47305a4fb0d6359461197af181e693c9de928536a6269c4d183e10566026406391632ba6394c66c9ad722d6313c7e099ab2fde526c4d58d291a7a65d49fa95891e564f3ca2257b7933e45ac62797af181e308c4d0993f2d9e4b3c7fc8b4f2f6e637459c55d3b0d6269c4d183e1135654f44d25b53b0d6268c66c9ad722d6313c61197af181e693c9de92851f8266acbf7949b134e0f8469480c71342565ca3a813b2d9e6c24da995d329ea61ac4d189a707c2031c09d8d6513425bf46d284cf060251c488a9abb1d0e0a6c74095ab13495bf6ada95971a5234f49e795d123f2569ca038d44a9eb26a4267830128e24454d5d8e8705363a04ad589a4aba761ac4d18cd935ae45ac6278c232f5e303cd2793bd250a3f04cd597ef293634a4acb94752d9e6d4cd8489a707c2574c01d80c7027653d46b296fd058e0b5476c95971a525584769986b1346269c17a83e12f5e0acc2679471053a3a3a769cda52b6a34f49e795d123f2569ca038d449db34fa488a8ed913515bf6c358e4f22d6269c4d183e1013226ac81b82b313423c9c15699c7045e0bd419895f109da57cc9f6918113524a94d5d96fd1da63a1c740920d2b5643fc9a3933d1fe14456c3589a707c25ebc15984cf06023a3ca384ed99aca3694ada95971a525e966b28d3d279e501cd8d5561b0d626ac4d18331134e0bd472583e1013226a427596fd2ac2121ca38974b2f4a4a02a7ad86b134645ac4d383e1013226ac063903713423c9c0e082d326ca57c4d6199c7045e440cce082f5066257cc4d491812dfa121ca388ec329ea0f0c7438e812b562692942d86b22d6269c4d183e1013226ac063903713423c9c5eb8bd503820b4c9b295f13586671c27684eb045e440cce082f5066257cc4d494a523025bf4243947104764a1476194f507863b4c74383bf1db23a0488a89b703d2532ad27d86b22d6269c4d183e11356031c81b89a11e4e693c5ea81c105a64d94af89ac3338e08bc88199c105ea0cc4af989a9330246042439471178253d41e1901d1d022d3ad27d86b1346269c06382b324026954d27986b134e268c17d83e1013226ac159920134aa63e4a508bc1036a011424791eb0216692c1988fa5338d693ea50903d17820114cef5047b0d65ebc60794a12666308c9869a41203a30e45a6823b35855b6eb6d8e889cbb36948fc5b1baba23514d8d5669a69e59a2905d20b135154264d481752a116b064ce81b53581623e6e48d3d29ca623c72e53a9ab4e42c46a893a91aa545ae8b59047349e26a2d8dd5a723f145aec35903722d6268cd8d955f1336421c4d09047135245ec98e95eb2aaa4604b9c89a723c20f8472c9794a2d745ac4ce939122f643a49dd95231d46267c8b5899d1e865fcc8848533208e))) (q (ReplayFast.packedGroup 6 0x4e0cbf796e93486489cd4e95d12b724f3ca029a151ec54a5ec3597af181e308c9de91f5203a2ce4c618b4eb53b369cada8bc1294269dc5ea899f22d6313cbd78c0f18462684db393ad169e69c4c9f9859280a6a7494b8d452751682ec359a4f1ed657c467689a51aca45ac6278d3d1e5640f49a48cd71a52031c81b97af181e480461189a1341621c496d92f5169e5674d3c98c917aa4cccc9a93bd27065fbcb749a43200626745e093a31ff26164a029a9d1ffe3514ae88fb5333661ac8b58c4f349e3dacaf889a51e5640f4063903710e24bd496d959d17aa5ebc6078c23169e69e4c9a97ef31924d2466b90032746682c7fc8ced24022f04c2c8fff26664e0c69e93bd1a525ba4d218d652ba23ed4a02899d133e0acc4d39205135613ac50184ed13423c9c9f69285122a41ec1638f6d27aa552c7878eed2f362ce4ab399db30fa4a5c80883db231e391accddb67252e4ea6ad39b332b2e5c0c9d45003b0d6693c7b595f1134a3cac81e80c7206e21c497a92db2b3a33b49a48cd7135650b480189a933363f64a02599bb0d6693c7b595f1134a3cac81e80c7206e21c497a92db2b3a267c4d089ab056650b480189a922066b1479393ed1b4a308cbd78c0f169e63249de8d2919da45ac627934919ae2f54d3c99352fde5ba49139333270634f4d2188971136682c6b295b92ba23ed47779ad3263a3984ccd91f92c8652f4c398f0b252e616c81f5003b0d6269c04c82b3099e400cb5994f8a74740dcbd78c0f184669c49d1948ca7ab4f5448a90951f113c96792986aa2434484b464f6b89e626aa8cec9ab233a61ac8b58c4f2be226ac4d38f6b135213ac15997af01325cc4267989d229a34f4795903d2692335cd278d29018e40dc607920118463594d05887125b6269467692f5169e567419e8339243669e4c648bd527d23d24999938323fa46f45e08ff92c4a69c416382d530b26664a028fff3196645c87995d11f6a3514db3970532713daec359a4f26923cac81e8f6b229a34f466b89ab1a52269c0639433206e5ebc60782b313423c9caf8946f22064fb462791bd24ce3ee416982c705aa267c5ea932b13560cec4d2532b9aca5064d05887125b66b7c4d28ced2706226c44b8b4f2fde5014ccc935d2b724cacae88fb529e6268481b8f2727da41ec7638eed2ac953ce59c956707ca53cc85f96431e165b9c6db9637207e4f44c39985b21b24a5cc3b8e5cadcf61aca0295b92ba23ed481b89a128de313c69e97af2dce5e44bce9a9e9ed757c4c3589ab018e40dc15989a128de440c8de82d3229a3f648cec33b13493f665ea89a1206e3c9c9f68ec728de313cbd78c0f2402506496d8fd9169e6164d9d8bc3233a3daa902d86b240a174494a54fda17e4fb2920c9a5092e4902795d86b3662394c9a48cd7349e5ebc4d38099135634a40639037181e26847938c231a7a65d4af88f2b1aca45ac62794fd1f2608a40e39a5724ce6b0c4d48da536aa267c5ea93ed204a41ec8849419277a6b7cbf7949b27ea56d44d28ced2dd261549e795d12e8253ccccd899d2f6e14cc9df89152a2e5014bcd9296a9fb61ac72999751a7a34a49a48cd7366257c479589ab29fa06d44ce8bc103822f548b58c4f1f3a5ebc6078fc129425facbf79361279e395cd8f9025341e4aac6b295d11f6a308cd3b93bd2f6e3ebc0639037056633b4a0297bd1a8a569ca8b9b672206419c8de5517935236948fc54fdb0d6693c9a48e5332ea57c4795916b189e359469e9b3119ae5ebc69480c7286640dc60789a11e4e308ca7e89a530d6545cd2793491ca665d4af88f2b22d6313c6b28d3d3662395c66b8d29018e40dcbd792011342308c7218f871f2a400c4ce8bc12432545c7218f87061a26ac90d84eb2692394ccba916b09da313c69e9b311f3a335c69497af181e308c5e094a1266633b4d6a93cf30aa5ba4bf79a412fd6640ca645ad59a7a34a472999752692335c72b8f2b178245ac6278c23294240a48129a0f25563594ae88fb530d62f04a8b8e431f0e0c344d5921b241e394c72b97cf22d6031cd6a82d335864a146d3966b30d634a4d988d3d349e4d2472999752be23cac6b289ab13423c9c81b822f246e3a24ad38d452f7a5ebc66b89a72866303c61194911dde4eb44718ced34c22d3ca0292f536923a5ab35cdb72f616b569a48e5332ea57c47958d3d35aa61ac4ce95171c863e1c7ca9a4f1ca657c48b58f9d2f5e269c04c80c7206e0acc4d08f2722064fb49428915354247f483d9083277e59acb8c928eb5ab369c7298bd518465ebc607899d17825284d3b93bd2f6e3594d988cd71a5233b4a0297bd1a8a569c86b5219a942267c5eb921935aa0b4cd2a9025250a6b7cd078da72fde4aacada9361279e574474495a71a8a3bbc6769693302e6a72a7ec9a91b4a440c9f6926735863b1c83d9b5517aa44248129419277a6b7cbf7949b27ea56d467696e930aa4f3cae894f32d263dac5a78b39367647e4a7e97b4a6c3615467696e8a00761ac4d589a7206e5ebcbce9980af7335946db9b469c8761ac4d397af099e545cd2793491ca665d4795916b189e359469e9b311f3a335c69480c7206e303c9008c231342392c7c8822b1e92671c9339ac3133a2f04daa899f17aa52848129a552fd64ef4bf797b729364fd4d8493cf2ba23ed467694052f7a3514ad38e4336ce) (q (ReplayFast.packedGroup 6 0x21ec6b28cd7206e26847939a9b22e6269467689a91b4e468c6939b1f2bf23bb4a6697d8b63f34f4bd78c0f363e40947e0920129426954d6f97ef293647cc95589a118462d3cc2c93f12f8e3ffc99895d116724764a158fdd308e59a2aebd86b1346575c3e089a10f7e42fc67689a5349e47cc69e97af181e671c5ea8fc1133e45ac627887b1aca335ca19903724023c9c61186672242506c5a78da731926b7c9c197ef2dd257c47469a8d2d8e5f64cd795f90b1641ac59c9b3b0eae1d9cbb691ff1ffe474ca0294492ba24cc4c479b67107a2074d2455d7b49e671c81b89a11e4e575ccc0986b19ae45ac62797af181e671c5ea8fc1134640dca0c9adf2fde575c67696e9349e21ec4cf978d22422d3c4d095d51b4e199cd8f9025293647cc69e8d65018e50cc159920118465a041179933358a515c7768f0b16726cec85a976d23fe3ffc46f88cf289257446e497b8ad03268cd2799c72bae267c33f89a10cce21ec81b8f272be257cc43894571d1a66bc7859681259640fc48f875720996606cc0986b1346267c4d09037018e0acc1179ac52be2267c33f887b310621c4a2b977d335e225c44d8f0b2f0d6606af89236abaf61ac4d09a4f2baa369c4d199c7133e199c8b58c4f19ae5ebc6078bd5363e40947e0903728326b7cbf7949b23e634f46b29365018e50cc1599201184653349d68b4f2bae6a44afc906b134a33b459c9b3b358a5ba4bb691ff1ffe4fa4a0294492ba24cc4db398472c66349ccc09a9f2739575e4d09a4f1346533481b8f272be248da9ced39d36255e36cac978ca99b3b1c83d90bf0f125332aeac9a310f66b4caea95d7217d643e840899f0cce3f14a2691298bf244a2d4dd03725b65564d4d990ea61f267c43d903713423c9cc64930f169e2ce43b292e73236169cc7b85fd223a4692ce3d86b2f5e303c4d284a3018e07048b582d3250a26a49b299c7067240dcd6189a11e4e57c4ce09a4f1346018493b986b134a128c0309365038245ac06382d3338e0ce4676903713423c9cd61822f25ba46049428da7135213acaf899c1349e56842768c4f134621ec6b28cd7184604ec81e813d31ea5a44be782f328720c34c75927f1782438c97a90472942640c43897ef20524a5cb6787c11fb6526cb749405252236dcb4f9a90a4ef49dcc7096bb178252849998c4f19ae308c27684eb0f4e438cc819015204a21eca328d3d19da369cad08d65240247cc94b99ab31365b3ca4d96e9280a5124c479b2f2d223e6447191071b6e6e047779b4716725d1cae895df2de23b42c47cda711c623446db988ea6cb61ac0639433206e5ebc607920113423c9c61181c926ca050409d903d027e5a44aa68cd71f1e0b4c02d96311aca45acaf88c4f09da6b0c94299c109d608bc4d48da725ba63d48c09439178252848149025134a33b419e84a32b9a63acc5280f50236466c93f8b39312634f45a79417208e577c8fa9b392046416c8d893e3280a3ffcb8195b52ba25b6a7c7d86b26ca40f4aa68cd7349e3e7409d969103923e3cbd78c0f2402308c5ea9b1f1f822694676833d00ba50fcc6f899d178203d4a508b3934ee5fac8fa9a5d291a4c8482d9a0f2dd213cc6768cd71342308c8b58c4f259e5014d769b1130d633b466b89a1184645ac62792cf280a13b45e09a5d133a269409f8141018e50ccbd792012be213acc3a89a931ea43fcb1997e11a4e4e74bc782ff1f4a5c0c8cd91b1282d43fe6b28da72b6a40acae8984736cd5536c3581c92a9a04548b5986b018e0acc27691bd250a57c427589a931ea121c17e90feab8761ac81b90812b8617cc2fe9464b0eb577481b89a130ea3bd4b63536589e661acd279365133e2f544d2805d3526268c66b833d287e26745e08d6518465ebc60794a134ee4ef406390af2f6e6c7c7e09adf264245ac62797ef29364d744d08f8f1de2502cb45858b206e3c9c9d690c71f7257c4a8e88e3246d5a2ec3589a11e4e162cabf95f922d6313c06390372f5e48046db95d50cce4eb48638da72d1647647a8876725ea614caf892dd107e3a34cd78847103a474c9e593cca81761acd279a9313423e3c77895f12fb13bc64d18ec720f642fc88487891de14d96c35936519ae268c02d82d3349e47cc0e480c7286640dcbd78c0f056648044d08f27184634f44d28ced067a50fc251899d1782502ca508c4f09e646f494284ed10f657c4a189029266640946b284eb28ca08bc6d39237252e21c4cd597ef29365ba493b98e311c6640c6db96cf1dde5d1cdc088d128922d3c59c98931b926d1c80e90231ffe574293bd03713423c9cd569276b49f61ac06382b3134e0264d278f2b207a4d8cc359a4f1356269c81b89a12be22694d0587c10f7e5b1c85f9a8d2302662497d89a9313a50b4b3e9508b13b61ac15980c7134e693c795903d2f5e2684d0587c10f7e42fccc4989d1e4a26a47b595f1134a467481b9a8d25f639ac6d38ced135613ac50184ed1aca45ac6278d3d2692335c6948c0f2402308c5e094a120524ccc8129a9d05a6018425198cd348661ac3e089a10f7e42fc1598f27342a6c2cced9a01136e436c7cf911f350a64a48845a43a52e66acbf796e92936690c91395b5279e57447448eef2e8e569c5a791f11a8a4074c1098932c656a76bd78c0f178252849998ced134a45ac6278d3d18462f54d3b9935277a) (ReplayFast.packedGroup 6 0x3a944d484c70996269416a945b338e560c4d09ac50cce133c4d38e9b090e5b2c19691811f3640dc793949924624beccac907b1cd642b49df94b1136e3c54a2683f72112643cc834ea5ab12460481b89a12be258daac4d86b2b12335c7528e611352369c7548d2724f621ecce38e511caa5f3cbd7817323e634f44d589a52b0633b48b58c4f2c2639640639433206e303c15989a11e4e308c9138d6530722f54169984b0382128caf88061237a3a74ce09a9b31e208bc93e93eb169e4e9cb4c8bc134f240747e5929726664e0cbec99ab31364fd4afc95b51672624c81197b2b073489c6b2983918465ebc60799c72c2640548b58c4f2b12335c8128ea51cc226a46d38ea91a4e49ec43d8e511caa5f3c0b991f31a7a26ac4d2958319da48044d08fc134825fbcd4192ab2b6a6d1cdb38db7308e595c22f840f133a2f0493e927f29425a649d39a551f9658cca669859275a2d3a913c4f3135560e6ce389ab134a560c279986b2b12335c7528e611352369c7548d2724f621ec67689a522d6313c4d597af338e584c0639037181e0acc4d08f2718463594ae89839244e0b4c0e084a32be201848de8e9d33826a6c9f58b4f178269e494b93333356626ccee522799da26948b58c4f2f5e671cb098f9b206e303c4d08f2718462f547e09a412fde5ba4c2a9227365e4ef4b3c930f10be5062ac1c99f2b060b4c0e080611d32436aac4cea51cc226a46d38ea91a4e49ecce38e511caa5f3c8f98d3d19da26948b58c4f18465ebc6079613202a664c74d8bd51f826904bf7931f35064aacac48d652f725744c1c9b0d2d9e4ef4af8930eab1313cc4d5527bb0d6671c7288e552f9e47cc69e8ced134a45ac62797af2c26303c61189a329aa664c9558db71d362f5493d89ab22d6313cbd799c72c26303c6118bd51f826904bf7958930723e54ae8527b9f825ec4d208fb52fde5624c1c4e9bb0d645ac4d580c7206e0acc4d08f2705a60704af891bd3382549a730cea52bba3982752d86b2f5e671c81b82b3134e0264a5a8ea5135257c48814ea5b0d6671c15997af134e0264a5a90371d5257c48814ea9abe261acbd799c7056602647548ea51d3605cc93d828131da394472c98d3135613aca5a822f018e40dc4d08f273382529493e995d134612049f484ed2962505c9b189a52b060fdcae1957eb38f26acc35903713423c9cce3970122d64d940e095f135866704a9389a4a6cb61ac9b299c72e025b2c2439733134a0cb48b3903d349e08ac9f4920f05ee43e48ea5a4fb0d6671c4d2832d2e025ccc8b384f3133e693c8b596cb090e031c15989a1358a46f416a95f109d65c44a2a96671f1649c485292fb0cce656485692c920d64efa852d86b134a671c19697012e66459cd2784f32be245ac06382b3237a0b54275971128aa599c7c580571f2e26848528da7058e0f7488c986b090e269419691d50602349c67694d523e634f495589a11e4e4624763888122ce2f544cf916b189e40dcbd78c0f1846199cba39503169e4bd4d3c98c924da5874c9a93bd3666664cbf796cf1b6e5624a03931aa1f361ac4cf80c713423c9ca4591d706c60d9433390f923be42d48409128accf61ac4d08487134a0cb485291d50602349c8b580c7056646f416a82c719da53548fb97af181e2f547e08c4f19b2308ca3a8093348247f4bf7828b2b1254e4ad484972cce1e9c6b2916b189e40dcbd78c0f13423c9c6119839355a57445a78fb531924ef4b67940534926d9aa2ad86b2e02671c24389a5065a5cccd27916b018e0acc8de82d509d65c448ea83011a4e57c48b3903d19da53548fb84f31aca5ebc6078bd51f82313cb658cd9206e48044d08f27184654f4a2a92571c9e565ca3a9af9008a69045e097ef29425624d3b95a9277a5b3ca029407205657447da8d3d349256c45a798592e2e5ff49a7935326ae45cc6d35711b0d65ebc15997109f2b13cc6b25701b49e26a4aee89a11e4e5c0498e89a8a14b4294b08541baf8a4a42b99c4f32e655b2ec3582b32d955cced2797331342506c83d8ec71f2a3ee4d8f99c7349e121cc9192fb32666564d4890ad2aba590c78f5923b0d62684d8f899f0cce3e54ce389a5065a3c9cc91986b338e121c4d09b1f133e199ca0d8ec720f644247ca8fb9134a0cb4d27887b26ca40dc79392371f92024c0469031241e42b4af8887129324bd48c09503306a6b027e4d86b018e0acc7e495f1134240dc77694ccae6748dc4d459238276045c08a9922a46f268481b95dd2be24294a4c541bb49e40dc4d08f27283661acce384871f2a3ee44d2832d363e267cd2790370566268479386672be2280c91b973325f666ec83589a1206e3bbcaae8f0b2191506ea0d89a89f2b280cc35936522d6031c15991bd27d23e5411799c7134a0cb4d8f899f349e40dc4d08f2709da4a14af884eb2be626a4ce09181090e0bdca8492a92502420c11f9553307a61ac27595f1065a21ec06390370566618ca32583db0d6031c81b82b3134239acc1e8eef219e48347e49081304258b4b269190aaa761ac43d80c7206e0acc97a955330c721c473587d7307a618c7e45b1fb0d6671c06390370566268479381c105a645acaf891bd250a67044d495271349671e27999c6abaf61ac15997af086e10cc12359c7b0d6693ca1999c7133e2f54aeb95f1178626748b58c4f1346)))) (q (q (ReplayFast.packedGroup 6 0xacca258bd531f24c34bf796e923e634f49c187c10f7e26a4aee96c735e65124a028c250f2654ac6d2899b24023594aac98c3225656d4c798b39212e64044ce8bc3228e4594d5487cb2f263f746819b13200247e2b49d86b220666e45a682b32f5e6bd4a258bd531f2266c6078c4f35e63bbc2799692b0df55546d391f31a7a4f3c9988d2713565ef46a2986f21ae69242798d649c9f61ac8818d3d19da26948b597af181e088c1598c4f135666e44cd8b4d113a69e49998e4f07ae0fa41ee83e1345e35944d38d272c0e63ccaa891f328960b0c16798c927064c3495597ef22e64f3cc2b9b0d31ee3bbcd795173a88a664caaa89a89c9f61ac88189ab134a4534bd782230566393c8b98099012602344d395551352121ca4594e1241e57ac01d9181314264248189518a88b57446db94452aaa44646d39b46a2e7440cc3589a522e6664c4d48e4f1356088c15997af20a24c74aaa998d134e4604b9d984f210640228b9d10330d6393c8b9916b2f5e303c4d599b9169a69e4999899b113a26948fb8ced229a44c411182b3189e53543e087bf0fb21f5cd7a944b237a267c5ea98c91f724e0c98697ef2d9661ac881916b059e0b0c82889ab1a7a33b4bd7822305664c74aaa998d351a269c6948ec723025cec6129a8f309e55dca5a998522823f0ccba82fb344a4f3c952916f348e3afca459241085a0f24d1456cb9352369cd5c96cb090e5c548fe97cf05fa522c7ce837504aa105c1b08c2535e6011401d986d34e2483cb818f912f8a3e249df9291223e5e5cc158d64a9ab61ac8819051135633b44d297af04460acc66c94d522ce26a46d2931d2aaa44f4cc693fd134e34a47639181008a6a3cc27914105f668948af8e50a7fb61ac88190512f5e088c159931d2aaa269c9fe984e9ca33944881986b17825ebc60789ab33722d34d3c93331a7a33b44d29131189e034c6b280e501da2d8c59c9463202e654c8f1989b30da5692728da472379459ec35910304460accbd791672e29393e881986b22d65ebc60789ab33722d34d3c93331a7a33b44d2914d04460acc6278e4f1ca2394c02093a72d325c34881986b134a45accc993a7135666e44cd889d1f2e0dec881986b13524534bd782230566414498e9555331a61444d3973b2a365f9cc27570da0a25c34c358e511c9e26ac04c808d134e55544d484872a7a522cd7a90aeae1b5c34881986b22d666e44cd82b335ea4a4c27998c2ae1b5354b86914b2a7a26745e08483091a26a480e931d2aaa4c34c6089a71a525fbcced984f30ae4aacb9c93cf34d65112857d0af241d5ce6c35910304460acc08591bd059e62aab4cd86b0082394472787d72d32452a8b9d10330d645ac4d599b9133622744d2914d2f5e088c1598db7332641444d49173263a66344d391812e725cecc2793e5296a420c81890091f2e61449d392552fcf1f5cb4c97e6a74f61ac8a693a70fa651cac28d05111b66142804d86b220626948b582b32f5e088c13889a7351e3b1c4d4931d3372266c44e914105f668949529009330e236c96187d30fae4952961c4ed25855f9e881986b07c25f9ca6951039356440ca93931d1351440ec3595f1206e549c4d491031c9226947a389a3275a3a944cd82b32f5e2684a4c961123025ce44d394b507c24724c3584ed134a5ebc7a389a309d657c481b95271352440c15989a129324604b9c824b2dc658444d383e1296a0cb49d699e109460704c92916b1d4a266c72580cd250a528c16294771d5e61ac7a384ed2f5e269427595f1206e549c4d49103134252648c094272c22269c8b58d651b4a33b4a6a8c4f1a5233647528b4d32be2f0480e9adf1f8656d46118c0f277a565ca3a96cf2f493abe75794650bb2163491451c9a3920bd474299ff254a4f147405527b0d613ac2768f471346269419693ad33c257c40e090372f5e0acc4d08f27090e549c97d920f33825264046918123fa091cb71842b23a93926c358f47134626949d699e103823924cc8931d2ed166464d4920f2a4d5da6c3597af2ed20264cc88da51e8e268c4d090372be23c9c11489a5275a33b4a6a8cd9284e45ac6278d65181e3a945a6899b0566308ca4c96112d924604a738d2902ca2f0480e93bd35be3f0cce695b5355a68743d3954b34b25b3cacb97a49e8f509c752899b324a57c4aac5991b0d6695cbb45925abe23a944cd85bd0b7240dc4d0992533216736c3589a707c23a944cd89a105f667347404ec789d626aa9d6cea513424eb4763899f206e3d1a9d6cea5133e4eb44cd542789e626aad6fcced134a5ebc6078ea5169a69e49998c23277a6b7ca134ea59d4a359427989aa9d4b26ac2798ea51356268cac49181206e268479396370f821efc85f92dcac6f61ac75289a32c6e269c6938cd718465ebc60799c72c2640548b58c4f204a031ca2d926734825fbca4d89ab056646f41699589230250cc81b89a11e4e52b4af994992fae515c9878ec720f62d3c9de96cf361256a4a308b392eda5c0cc298f7d20565744d488f0f1e1645cca2382d31f72671c72a8e51134226a46d397cf2f623f1446f8db6a8c361ac4d3945728c2173ca3e5637ab12268426789a9230240dcaf89636a8b740dcac4918113423c9c11792dd13553a96ac49181135640dc4d08f271d4a08bc96e4ea5abe261ac4d5916b018e0acc8de82c72b12) (q (ReplayFast.packedGroup 6 0x34cdaa94592c3254844d15b55a20661ac72789a50936128c4cf916b3372266c8eb9b551e4e53f43338eef1ec16d56881986b22d6393c11182b3237a66e4bd78c0f169a69e49998c4f134a128cc649383261a126c6db8bd519da5a5c69389a7184a6bccabb95a935ea6d527b0cfb11ec251047c45521a20661ac8b597af181e66e45a69a792666393c4d284a331924c346768bd52d2e349c6129577189e6bcc9008223056646f4a90910330d65a5c4d3916b3372269411182b3237a034c4cd9551357209ccb69889d10d954868fe80e316c603a459c949f35ee430c81589a7270656a40698d652ba23ed424d8db722626d549aa87d3216254848e0918125de2f02daad10330d6088c15991bd01a6359467689a51a4e268c66c940723ee501481595d11f6a69249aa569793565a5c612910330d645acbd78c0f33722d34d3c933336aa393c8988c4f34825fbc98f89a519da6a0c251849b093e428c4d18cd7351e4ef42798d64ad2f440cc35916b3372266c04c8e4f134a53f6c3591031e4e475cbd782230566128c24d899f0cce3bbcb0c8f611f1253f485f858713525a5c13c91fcb51f61ac88182b32f5e088cd4780991a066cc4d9595910f961f1cb8a91412302697c12753bda20661ac8b58c4f2f5e44c460799b9169a63249de96cf280a69e49999a412fde61b46db82b304460264d889aed227a5c9cd3897032f1e5eb481595d11f6a391c69e9b12a14761ac8818ced22d6313cbd79131181e66e45a69a7926666904bf78e4f134a128cc6493bd2d9e61b424d8db736aa4c7cd4191f709e635948518487091e619489e50a3a20661ac8a689a519da5ebc60799b9169a69e49999b552262690462797ef263e6a0c85180cd019e13cc6b291f7094663249de96cf30da126c6db91d722aa483c89e940535ea33628aad10330d626948fb83e12f5e303ccdc8b4d34f24cccdaa91313482313cbf7931f350633b404c914d22aa440cc358c4f2f5e44c460799b9169a69e49999a412fde63249de96cf30da266c04c82232a62482cd2b913d280a5f1466c97030fa61f5cd3894e7271e1a3491a5155a2aa0bd4c639af529a9428e881986b092e088c15991bd2146440cc3584f31aca313cbd79131181e66e45a69a7926666904bf784a331924ef4b67986d093636dc23d8475325a69c4b8197c5344a440cc3591f7189e5ebc8988c0f33722d34d3c933334825fbcc6493bd2d9e61b411182b31352369cccb84cf355669c4c0197031b92506a851d86b22060accbd78223351e13acd23513d9352369489e592da20661ac1f082b3008a6524c9690a333bd6896881986b23ee0f84bd7809904460acc89e8da5099e6aacaaa9a24a27b44f4d9095551a51536ec35809929b6459aa7fd1f929fe4d52a7ecf2729f9393ec35914d1c9e268c7d195c12a56440cc35916b229a34f47278cd713466bd47d195c1328647ccd5c8ced189e5ebc607822324ce26accdc8b4d0566512c5ea98f9261a5fbcb749383237a1efc4d29ae31a4e5f74955985530de5a4ca02552baa566812d71d10330d6369c8b589ab33722d341678bd51a7a33b4bd78c0f04460acc9008c4f0132133cd47972735c6468c8fe8bc1327e4ca412a9859280a3094b559af7307e5e3c99890012f5a6d9c6a2993909e63592ca1d86b220633b462797af181e088c93389ab33722d34159944b17aa63e498697ef2dd24e0c4cd91bd059e3ee44d29201134e34a404c84cf351e13acca1972735c647f44ce8bc1327e4ca4c2a825504a66164a028c2535ee58ccc1f978f1a8a4d3c8028fb5340a6d9cc9c8ff31aca5984cba91a7215e39aad02d86b2206088c15997af340a575ca4555c1b0d6440c6768cd722d6313cbd78c0f0446268cd7a9267135666e45a682b328962f54c7c930d2fde5ba49c1899b237a1efc3e08d3d226248044d48da52a5657044d189ab19ae13ccaee55c1934e6a8499495c12e066634b9d9aa7351a3094d7b9a7130b213cc5e198c303a64a4acc6d98d13515706c359af52b824604cc655c1a20661ac69489ab04460acc8de89a735425e3c62797af181e499ccdc8b4d28962f54c7c930d2fde5ba4c2a95c104aa6bcca028e5f307e40146a2933123f264e42798d64b54361ac88182b32f5e088cd4782cf0586564426695b29f4761ac8818ced1c9e335c8b58c4f2f5e303c11189a335ea499c4d599b9169a0acca258bd531f24e0c3df87c11a7a3e8cc35910319da393c66b916b189e5ebc607822313466bd493389ab33722d34159944b17aa63e498697ef2dd24e0c8de82cf058626948a69aa1220661ac8b59ab919da393c66b8c4f2f5e303c11189a335ea499c4d599b9169a0acca258bd531f24c34bf796e92706266c8de82cf05861efc69e89a5229a47ccbc5980b26525a4ca029b11279e61bca1b84eb07b60f547358d65081e5112d50c9a70132133cd509a8f286e5c9c1ea9ae3232639acc9f8d65081e10b4a028db71b4e4a427d1c9a91b4a5554881986b22d6313cbd78c0f04466bd493389ab33722d34159944b17aa63e498697ef2dd2266c8de82cf0586267c89889a71a5250dc1ea8fa32b1e3594c61912b26526154ada8b39206a52f4d468c2535e65014c1f97bd2ba235148fc9939331a619cbc798732e065bccbb655ddb0d6440c676916b189e5ebc607822335ea499c4d599b9169a) (ReplayFast.packedGroup 5 0x2f54a0c9435113a556498b97d725b66bcca4995e927fe34a4441887727c66c247dc997730d6440c81b916b23ee268cd7a89ab2d2e66e44cd94351f7216f4ca882b301326684881986b122a40dca5e822305664144c339ad3324e5b2486c93bf0c9a074c9285977933a2f0ccbb994935523694cba8e5f2b6a4f3cd8d4fb9b0d6440c8b58223056646f47dc99b913365ebca259037013226a48d184cf3306673c7ce912d20ba43ec9df9ab5207d47dec359103206e34f48b597af2262303c8fe8c25202a0264b4b82230566480462783e123ee536cd7a926735b25fbc98f9ad71aca26accdc944b13362f54a0c889d2ab24c5cbeb92db35e6524c2de93ff227e34a43ef960b133a2f04d549ad129ca6154d26986b2206088c15997af32a255d4cba93cf2ba23ed4a7f9a812b4d69364d48da735726934cc997cf32ea564cbdc5ad789e626aaa6dd1f713560cb4a6d84f330d6440c66c9ad722d6313c8fe97af181e26accdc8b4d34f24cccd6c97ef044640dc4cd9697113a3a0cc649af327c64d745ea8da5135234f461292011aca5854ab595b52c0e44fc5e09aa930a66c44adc95d123f25ff4d8951fdb0d6440cb4b916b135666e44cd91fd2c0e034cb0a51fda06e61ac881916b2f5e088c15991fd135226ac8de82552896267ccdc899b1e4e613c9f69035219650bc85f8545353147f6c3591032f5e026411182b323fa09544d5910330d645ac1599697044666e48de899b2c0e034cb0a5697a06e26acb4b89a71c9e5544aaa89a89c9f440cc358e4f134a126c251899f22d666e44cd91d71e4e53f43338eef2c323d82aa8d86b220645acaa882c335725ebc60799b9169a69e49998c4f1c9e269425198c927064c3424d8db717aa127c24b8ced13365a5c69389a724023094d7995772b5245344d18cd714c613cc2758d6535ee440cc35985917825e9c9cb949f31862ce2d7bdaf7218661ac88197af181e313c6128d2704460acc9009af72c6640acae88fb526aa449c85850c3a186267481597a72ba256cc7da911b26a9449e893978ea29b5544150986b2206121c8b59697134e5ebc60799b9169a69e49998c4f1c9e269425198c92706349c9868ced17aa3094abb95a935e65544161849b1b6e127c24b899b229a44c411182b3240213cc275940714c61f4cc2390c32e066bdcd3897a7008a691c9cb9571293e0bf459c95f725ea54e407898ab23f954e6c359539134e042c94e8fb1109a4ad2c23cd651b6e40acae88fb5308e4d52a03c4f31aca26948fb8ced1a4e3364a039405205657447da9a4926a95546881986b1c9e2694251916b3372266cb4b89a723ae088c1599551237a))) (q (ReplayFast.packedGroup 2 0x3f8496d935f04465554c4189a923026ae4c50953ca3fb61ac881969722d60acc8fe899f135666e4a2584f31336581cb0a51fd934a47f427989aaa3fb61ac8818d6522d6313c8fe97af044647dc4d19af524ce6b64bf79131181e309480a8cd7204a40dc69e80992d2e0acc90089ab337246f4a25899b3542) (q (ReplayFast.packedGroup 1 0x26ac279910330d645accdc899b113a440cc3591fd134e45accdc899b2d2e3f8443385bd29266a44c35910323fa269c8b599b913365a5cbeb97af134a) (ReplayFast.packedGroup 0 0x2be2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000000000000000000008000000004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000000000000000000008000000004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000000000000000000008000000004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 123, 206, 215, 219, 231, 234] 0x48008804000000000000000000008000000004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
