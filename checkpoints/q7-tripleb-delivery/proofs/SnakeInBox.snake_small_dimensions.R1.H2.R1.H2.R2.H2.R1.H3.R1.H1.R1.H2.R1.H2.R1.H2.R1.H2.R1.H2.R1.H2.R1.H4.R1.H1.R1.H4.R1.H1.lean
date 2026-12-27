import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4d88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12589a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbcd722e2)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5702e)) (.fork (leaf 0x15e2b45582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c578a7)) (.fork (leaf 0x1722dc53897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b9370)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a804)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xecdd2254)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x123816)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x106e06262)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdd5b324a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x79072)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf85e925a)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1298a2)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122814)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe3dc024e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfedf625e)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf05d9256)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x124818)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d4598a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e27c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdc5b124a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10f18d) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12d82a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x104a07) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe75c738c)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcdd94242)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x102dfe260)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe2dbe24e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc658523e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5d64234)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd55a3246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11018f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc2d7e23c)) (leaf 0x37c3f8600bf1742d85703e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeadce252)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd1d9c244)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x105603262)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x128820)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xffdf825e)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb9d6c236)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf25dd256)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd8daa248)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459833) (leaf 0x151872))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdbdb024a)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xf55e3258)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822e45a899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121892)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd260)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2e45b837) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12781e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f80e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4d62234)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xeddd4254)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd45a1246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x132834)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x143856))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12689c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11e80c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c63867)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe9dcc252)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x131832)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe45c124e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120810)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf15db256)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd7da8248)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb224a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x6b056)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf75e725a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe7dc838e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1035ff260)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc758723e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12f8ae)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce31c53867)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12b826)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd5da4346)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b414)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f2fc)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45582d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a824)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xe5dc4250)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbbd702de)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd9dac248)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc51833) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1338b6)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f89b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdb5af24a)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xf4de2258)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe6dc6250)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a25449815) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x101dfc260)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4561234)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xed5d3254)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x123896)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x107607262)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b3364)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e23c4580f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc157b2f4)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c638a7)) (.fork (leaf 0x20220438841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc758e3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe95cb252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x103e003fe)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe3dc037e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf0dda256)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x124898)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdc5b1360)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a054)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12d8aa)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021f43d875) (leaf 0x13783e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe7dc8250)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xce595242)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x102dfe3fa)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe2dbe37a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc6d8623e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12f82e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f23c)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb255d2b8)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeb5cf252)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd1d9c336)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x105e04262)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1288a0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xffdf83ee)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba56d236)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x87)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd95ab248)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133836)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdbdb035e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x6604c)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf5de4258)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c718c7)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822e45a839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe75c7250)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcd593242)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2dc59837) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c63867)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d5254)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdedb624c)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e88c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12e82c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c53867)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb155b2b4)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xea5cd252)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd159b244)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1318b2)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe45c1380)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x16626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xff5f73ec)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb956b236)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x85)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf1ddc256)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd85a9248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x3b83806e8da1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb2362)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x72064)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac738e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x129822)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1035ff3fc)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11b806)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12b8a6)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a859) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe05b924c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11620c05803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb355f2bc)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a8a4)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd2d9e33a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x106605262)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1458da))) (.fork (.fork (leaf 0xda19431845) (leaf 0xe65c5250)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x130830)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbc5712e0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12581a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10c611266)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x403e71b8e469f7f3efc639500d9f7e31c2805cfbf18dd40267df8c6ca00f3efc6354fad9f5a2e1a802cfad1709400e7d68b82a0033eb45c04fff9f5a2dfa7cdcf9b16f13ff67cd8b769ff73e6c5ba4ff99f362dca7fbcf9b16e13e367c68b5a9feb3e345ac4ff39f1a2d5a7f8cf8d16a93fbe7c68b529fdb3e6457d4feb9f322be27f4cf9915ed3f9e7cc8af49fcb3e9456c4f9f9f3e2b227f1cf9f158d3e867d08aba9f2b3e8455c4fa995563ea47ca8a9c9fc33ea454c4fdf92f6125a7eec977090d3f6e4bc81049fb325d401f4fd7844e1b2c4c74fd585e60b827e9c4f512ca19b27e8c97d007a02ea7e7c5550b793f362e185410b513f2e292852713393f264c786c110fe20fa7e3c6c110fe1bba744ce891ecd3f167b884c10e9e12ea7e1cc85190e3f0636c898c9f7f319c7ba8c689f7b2d742a48b5e9f7718ec31e863f0c823db439b873b13393ee63e6830105c93ede0ab89809f6b23bc4c0804f13113ece03480629f6320d441b8f689f5f258445c4f91827e16aa734c98704c239a41344f8b89b626327c6cb4f1ee62d427cdcb6d16de3e5e2b089810206158c4c24f9396ba27345af4f8f97122e2c7cec127026625fc2c089809f5b2dec7bd8b7c9f4703145924fab9f562cd45928fa31f563e9c7cc8b351f5a2bac57d8b0d1f562cdc58a8b1e9f472bfc4e28b009f5b2c9457089bb15c53eae7d58fad1f322bf47d38aef1f462b7c7cf8acf1f3a3e3c7c98f971f363e347c58e451c86297a7c5cf8b14d93e367c68a7a9f373e6c5424f979f2e2a4a7c9cf9315453e3e7c78ab29f3b3e745604fad9f323e9c7d28f9f1f422c445898b0115f62bac5768ae315b62b2455d8fad1f2a3e4454d8a9d152e2a2c76e8a889f5b2aac2838aa69f572c545914fa99f522a1c7b78a889f533e445454f9995e23de45794fa79f4a3e8c56e4fa59f4a3e9c7cc8f951f222ab45578aa715362a7454b8a8b1db62a227d3cfa115793e967cf8aca9f473e8c7d08f9d157d3e8e7cf8acc9f432ad47bb8ab69f3f2b0c7b88ac49f3b3e3c7cc8ab09f1f3e4c7c78aa09f273e5c7c98a909f2f3e6c7cb8a829f373e6c7ce8e431c8229727cecf8b14d53e6e7c68a789f333e3c7ca8a9e9f1f3e4c7c78a8e9f273e5c7c98a809f2f3e5c7cc8e411c7e296a7cccf8b14d13e5e7c68a769f2b3e3c7c88a8c9f1f3e4c7c78a7e9f273e4c7ca8e3f1c7a29627cacf8b14cd3e4e7c68a749f233e3c53e8f911f2638ec71c8a549f273e2c5314f919f1a29c27c7cf8f1f2238f471d8a569f233e2c5324f8f94e63e364bc8a6e9f1725d45304f89801228240054f878012281c0054f85801228140054f838012280c0054f81801227ec0054f7f8012279c0054f7d800a26b40034f7b800a26ac0034f79800a26a40034f77800a269c0034f75800226940014f738002268c0014f71800226840014f6f8002267c0014f6d92f625dc4cc4f6b92f225d44cb4f6992ee25ec4ca4f6792ea25e44c94f6592e2002a7b1c8fb00153d8647c800a9ebf23dc0054f5d9026002a7adc81100153d66407800a9eaf20340054f559016002a7a9c6ed000d3d4637580069e9f1ba40034f4d8dce001a7a5c6e5000d3d2637180069e8f1b840034f458dbe001a7a1c6dd000d3d0636d80069e7f1ac40014f3d8d5e000a79dc6ad00053ce635580029e6f1aa40014f358d4a002a799c6a300153cc6350800a9e5f1a7c0054f2d8aee001a795c575000d3ca62b980069e4f15c40034f258ade001a791c56d000d3c862b580069e3f15a40034f1d8ace001a78dc565000d3c6629980029e2f14c40014f158a5e000a789c4e9000d3c4627380069e1f13940034f0d89c6001a785c4e1000d3c2626f80069e0f13740034f058972000a781c4b700053c0625a80029dff12cc0014efd8962000a77dc4ad000d3be625580069def12a40034ef5894e001a779c4a5000d3bc625180069ddf12840034eed893e001a775c49d000d3ba624d80069dcf11e40014ee588ee000a771c47500053b8623980029dbf11c40014edd88de000a76dc46d00053b66003846b00093b5e003846900093b56003846700093b4e003846500093b46003846300093b3e003846100093b36001845f00013b2e001845d00013b26001845b00013b1e001845900013b16001845700013b0e001845500013b06004845300153afe22780089d7b112c0044ebb8842002275cc41f00113ade20e80089d6b106c0044eb3879e0022758c3cd00113abe18c80089d5b08f40024eab84760012754c23900093a9e11b80049d4b08d40024ea384660012750c20d00013a7e10580009d3b08240004e9b840e000274cc20300113a5e08980049d2b04440024e93821e0012748c10d00093a3e08580049d1b04240024e8b81ce0002744c0e500013a1e07180009d0b03840004e8381020012740c07f000939fe03e80049cfb01ec0024e7b80f2001273cc077000939de03a80049ceb01cc0024e7380c20002738c05f000139be02e80049cdb016c0024e6b80b20012734c0570009399e02a80049ccb014c0024e63804e0002730c0250001397e0028023000d39760028021000d396e002801f000d3966002801d000d395e002801b000d39560028019000d394e00080170005394600080150005393e00080130005393600080110005392e000800f00053926000800d0005) (ReplayFast.packedGroup 6 0x3eb47cd8ff516d63e347f68feb1f563e947d38f9916962ce45a68aff162a3e8c57f8b3915a2029c4be4fa395b22bb47d18b01167613fc5714fa395f62ba457c8b0f163e3e8c5984feb9fd62c2458a8b1c9fdb2c547f68b1f16663eac5a64f939f1e2e528cbcba9174e465c5cb8f931731465e7fa8b671ffa40147d0cf8f17253fd67fa8fa11f3e2ccc8cb8fed16413e865a48f9f165a2c945a38b3b13922ce27cfd197162a2c728cccfe91609465e7f48feb16153fa67f4919723323e7c7d091951f5146668c48ad6a32f45fc5735195931246545538495154946564c08aa700a22a928c9cc591efe316a8c8cc931efa32528c7c9891942095c651514d9ac642e46b2518da31a45344c78ddd11c6376a8c6c987231a45344c78ddb11ca37728c6c97f1bb60ee46ee514d9bb644346ee509da13a381c89e8e04a13b263c84e8e07229a381284ed09d13213f967138f871c51462e7178f891c613fb67f58b0f1fda45fc7d38aea9fd73fac8c591891fc9462e8bf8ae8a3132b444c18ad320d225f28c3c1a9130946164c189212307151c30a518181f205940af517f95c23e2c5714e8d9302055c746815aa2fb3de47b5517b932224842f78912a2f315542dd4f41930e1c9c39684831e823db28bbc7f30fe226728bad14d11fe0fca8b6cf75048e45b28b9c4c1098625f44c583ff05ee086c15c51719ea23db28b7c95111aa22ea8b6c219041d45ae30d8982a2d336e41bc8dbaa2cf207c8b2c8d1117d458e7cb8f8b0c5206a28b0c8cf117d457e82c8f68a2bb263c41f8a371081456e3bd898aa2b3184c4c151578306266a78ec98122123c742dc51559822304c3288982a2a726444858a41122545460d88984a29f22ec51488c2a29b100489e898ea2970fbc4c8514989ea451e3448510a28b264449f88291215450e4bf8125074205128a0c82110463da289fc5a512fd44f64998982a273028418a82e29d57261c1348e69131e0d8c1ad8eab227144ee48f8819122944e67498f6aa26f0e4c1ce899aa26b062409b843f03ea0732899c35d22630dc41b98f6aa25f02340488f66a25b0cd41998f66a2570e541cf899aa2531cd439f8f6c9e0f14547838510a24f40441315125839e07644f2866ca2471df44c5512187fe0c8c1fa511f9076263a83fc98d0f3e41fc3ca511d91ae234446d898f0446098288dc671130544666dc88831b75445e3e087c51ed944564c58f6d097e40d43c15113905e22e27adcf351eb62672888c5d31339443e46786f3117544361d988d9130d442e0779082a21316d44c0510783f6441608c9052a207262c168840304520ada880cc11037a304a87fc5e30bbe267287ec5e10bce267283cc76520f143ee3788f68a13b3814703909d124a262a87cc5bd141a16ea87bc7b90f663db287ac6f3106a22ea879c9cf02b943c6846890aa1df00ac4be50ed90b243ae3cc898ca1d320b44158f68a1cf0a044c450e5978a2f6a871c6d721c31e7c5098798a1bf1e144c54f01931a13547809050a1bb1e7c50a879ca1b71b5c7b44f1586f6266a78bcf171e2943662ad886ea1af37bc7c18df0a1ab27740e7507f9e1641fa848c1f32121434e6dc8dbb111a223c7b650d19eda1afc3c250cf931a200c82850cd85c627d416f50cb8afe22fa864ccfd1a21431e6b88f811ae542f670890bca18b27dc1f850c38c6e2612860c32307d542fe4c483c30501426684c8e1aa17b426470c50a9a152262a85dc87d10f6267285cc809131942de2bd855b20c942d634786890d2e42444c250b38a2e283428c50b184521b244c750af92fe169479185a2a15b150c7b650ab8be614d2854c2bd13da0afa853c5c50b7942964c083c32099428e45f8a53117942862e285c91339427e6dc83751b75427670284071c0d426e3da899ca13338547c28e16a11b1d7c846509792b225ca84ac6070c0a3da2849c58911813c167828f68a12306340e6508f8afe231278acf150b4542363ae8f68a11705844c04f259e223c947b650898b6a28942db50879e263db2842c97f0b4628942d0508386be27b41b05081931a1e745228796a0ff3d4c7b6507d982206d4609507b8d8a247c41d5037a06e262a83cc7631ed141de21f88ef20e541d64b486f5117941ce21d8445132220a446050719f0a108a837c315131141b61f68990a0d7091411f8f66a0d301b4263898a9e8b1e547a2879aa0cf26144a1862ca0cb3dcc2fd853b0a69418e4c885fb20c3248c486505f930a03dc0d8505d832e06340ca8199130a3d9c4a4862d1eea15747b4505b8bb2177c81a50599302156c2da50579ee614ec2c28534a0ab263436b8794a0a7075c4f081d0a0a31e7451c879aa09f263449f87450f2941360ad8980a09719d433b899ca093248c49382b8a08f26444898a47121d411641888331ed1410e196904188220fa281fc413129a261281ac7a5206940f63f487e3133940ee17d82e120730a941538f66a06f407c3c090358f523db2819c9810b7e28842dc503186460cdc4c78931204d40be4c2899107d239cc0d4502d819a033c7b5502b926a248c1f85029927e2632813c6c310fe20f2812c7430e8e3da2811c985036227440d6502185f625f280fc98b0efa3d2c3c0501d853a0a647b3501b92fa0c1c80cc0690175405e1248fd4a02b25f4183806d0175404e15182a11ecd4046143828d1ed5)) (q (ReplayFast.packedGroup 6 0x3fdc5b08b3d1fdd3e3e7c78b8ca31b2c9c7f2cb03162d3f9e54b8fe6a3172a547f3500fa01e462c7f28e2ca317462c71a500fa01e46347f28e2aa31b462c71950d7a1ae37b48c68de2a1af435c6fb5195a32a37ac8c68de0a32b435c6fa4fe19fc237a48c68dde9fc3435c6f94f959f2a45346b74f95a18e35f27f1cfe3229a35b27f1d0c71af546268c4914d1ad146268638d769fe33fc48c48fc3192146268c88c9e9fe3463c6564ff99ff23fc47e18c8e9fe3464464e4ff9a31e32aa7fdcffb1ff23f0c6464ff9a322326a7fdd18f1951400e8018ffb1f86322a7fdd1911931400e8c78ca69f7f3efc80191c918ad400e8c98c64a01b403480191c918a9400e8c98c62a017402c80191c918a5400e8c98c60a013402480191c918a1400e8c98c5ea00340048018ff316ca3fea800cf8f172145fe8bf90011ff23fc45b1517f9f1e2e3a7f3cfe722fe46247f18f951fc2465297dc54b13054be67cf897ca5ef209c29f85fb24a54bd66aa82fd1aa543b642e90eca2231e9c3d19111206941be37a86fb20de0b7a979cf73025a03ec07451db85ee476a8bcc9810b8645e2978cf8712a225ba8dcc921131e249c49191b906c54bbe85c87c705c94bb67b9832101da03a28b9c2a522e54bae7b8808300e2018a8d7c921235d4ba6050818903ea10fc09b81d8a217263c1b9910aa27744ec4c852e79eea086418f820ea12f3dcc09580fd01d13e267c49096a0e710fc83952e5919623a445f4fcd9f9a25fa971d1a30d313f1e7be8fc6a087410c4c852e18ba205f459d8b390a46473406c897c9f8b13ec2fa8fc4a5bf0f047c483130862114296ec1cf13ae074a96dc9830c3a283c30d52d99ef60dcc07c816501de045296bc4c51ef219343e184ea9e2f3c5c4bf4f459e8a2632841d083131d42de41990b6a5ab16e44c052d38b7e2602968c3f113214b3e1f48990a59b0fcc4c852cb8c6a2612964c63113094b1e30c8982a58b185c4c152c38c3a260a960c63313094afe3178984a57b3dfc35352bb8b7a260295cc5ab12fd4ade15c898aa56b3dd435952b39f0623f2958c83d131d4abe7c2894ea55b3df437752ab9f0e1132954c0bf12f94a9e7bc84eaa54b1e0c4c552a38f3a2632950c79713194a7e3cf898ca53b1dfc4c54fdb9f2e3f6a94dcf75041d4a663c0898aa52f3ddc25752959f022052949c72d130d4a463958986a51f0d6c4c7528d9ee603a2945c2b713154a2615d898aa50f0af44c552858582262a941c2bf13154a067bd8578a4ff3dc4031527d817225f293dc0c312f949e605d897ca4ef02f44be5275818225f2939c261130d49c67b78028a4df05744c0526d84be261a935c363131d49a61af898ea4cf0d744c7526586c2263a931cf7b022949867c183d0a4bf05644c0525d829625fa92dc14512fd49660a0897ea4af051c4bf5255829225fa929cf730a6949460d58984a49f06b44c2524d9efe0812925c1af1309492613f8988a48f09a44c3524584ce261a921c263130d490641f898ea47f21044c7523d8b4e25fa91dc5a112fd48e62d4897ea46f1c8c4c352358b4625fa919c843131d48c63928986a45f3e1c4b7522d8e52261a915c285131148a613e8988a44f1e6c4c652258f2a2632911c90f132148864898990a43f3e244b9521d9216264290dc6151305486641c898ea42f24544c8521592222642909c90d132148461f58990a0a341444c6520f9ee212ea906cf8908a1482e4bf857f11ae169a8cccf730bfa063429a855913093e7e01e803b130e12144bf4ff39fe63e7c5a18b4516762ce458a897d01aa2c945948b192332479e57f809916013e7e7cf8b2523ce25f458a8b1923322bfc0458b00a41307d40ec52079a5243dc6955205828625fa901c25104b23d9a900c9911282180c8a951ff813e026c7b351fd86021f9c17151fb8bca40d28fccbbf0b962f0283dd07b131d47de1938f66a3eb3e242198450a3e726042e18fcea3e326048198f1d0b8e3db28f7c7bd0f862672736ce6d1ed547b647791eb918228ec45c5195a32a2aa27cfcf9f1659427684e8e0aa3d3427470451e79f3e2cba8c4d18915a945fe8bf8ae4a3cb23a446051e3930e00dc7378262a3c3262c36287f50ef947764c184c523b9477e3938986a3bb260c31f8618a3b7262c17d8301130e1b143c251d99bca23c46f351d799b20a3c66d51d59822190c60951d3930618f42a0861ca3a334a43d58d2a9d4b261c1308ea504c5473e80e82f705cd47362eb81811eda472e7be8f6aa39331348d18c4aa38f307c6108c11182630144f18bfca38b18b44c251c385be270417451c184ca261a8dfc97d017626f405c51bd930e09a44d88264a377088c15c4fd1a04225f404a8fd0a373088c4c551b7814210ec0ec51b582be26028d9c91d123226728d8c4c10986262c4be82f7017546be4c78923124e262c111835aa35b1e9c3d1899ca3571d143a49041a0822642833c98509b2419a8d4c3c3023a0e3a8d3c6f909021c928d2c5850b163da28d1c1f90d2626128d0c1df039d467e0ef81cf233b065c0ca8f66a3370c5418b8fa989b214427d1c9810abe44227ccc98111de41627d3c2cd0f56262a7d2c28313113eae2cc859b1ed13fae4c7832307320d6a7f6cf6f08f53e362ca858f1ed13e6e4c285570c7a18c27d6c74f0e963da27c9ccd9052e336a8cbd1971f26) (q (ReplayFast.packedGroup 6 0x51160269392a88708c494d54419de23ba4289543f812a0bec170824b048e4672a0ac97f286a5052a1ec2f705c150ee91a8ef3247150e646588d5133950de8d288baa417482ca1aca19227d50ce4bf848311ae171c89f54319b3a50be6d88dc4a85b0c548e1542b9f4e3daaa14d34f2636426498f9005217a3fcaa13c8f3243d50961b6899aa8473bbc77c8512a20f077c88354218c7e3db2a0fc255049e4672a0ec8d70afe23bc45e541b85ca27cc170541997de3012a0bc5e52475505691d923d03ca3e748295411930e120ca08541391ae477aa08c8d7281f477c519922ca81b13049075087931a13649138f45210e145aa05c4c50f0d3c6e78d92daa81318fc26892c0a80f025417b82e4a80b447c7939232a80707344ea81d2a8033bec89f53ff88fe3fb29fec9850aa618f496553fb9e5a3c8496553f98a36284c28a53f792fe150496d863d1e52261491c8f9d21214fd64c388cf27e71b1477ad2311dea4a4a868c98b206e40d426290d0a7e340d47b686bf25494fbe4c788cf102e4f6a9f6c39b23514fae4c586c51262448a9f4c4d5241d4f9e1dd838ea7cb15fc2cb91a112fd4f8e0ee81ef20a54f860ee81ed03a54f7e4c58f6d206a131495253dd930a157c26c8949238944f649a913d13153c3690d8f0d22d54f6e4c7939b27554f664c783a112fe151c472923ea7434e844c253d7833606747db53d5931624c48f053d3811e024c7b353d18ce24edc33653cf9fae08944c553cd9dee48ea9e5c987074200e493953c9a4a2273c92753c79ed24ee47f653c58aae4b2a9e1c18d27394f0646488c2a77f19c42be866ca77b25fc92d89cb24b94eee06f80dd13354ee62c8858d1ed14ede2c385831ed14ed62408feca7670c8418f8f66a763490c4f59244a75b262c260893127594ebe7848f110a2d4eb64c586c526d94eae4c79233247e1b049d4c5451ed93d3691f8f4d223d4e9e40d881d1ed14e9635d92b4a74719c42c4866ca743133431f939fa186288c960539d812a4df2733ce671cd649d29cdc87f11023db2879c98121e641329ccc58911a223129bcc24901264de28fbc32523ed4e5e0f8820113354e5610b929aa72700b4049811b24e14e46336818d0d0a26129c7c19303223d9a9c6c21b25354e2e07d928ca7130cc41978f66a70f49644e99204a70b05940b48f6aa707261c11183b124e54e06195937f87fe0fd29bec1f303be04640ec513da27a101c4c7537b9322247c40f9212a6f300bc09a9270a6ef13b49075375861a1fd44c55373904a209c7b453718bde260a9b7d36f0fd60c244c5536f8fde261a7ebcfd70d8e261a9b6c98b0fce448a9b5c73526d30a3c4c3536792fa03649b2c06b25514d8e6de8fe0a6c336546d7535f9b2a36a28c4cd851ab246229aecd2f1a854d6e6828d1ea6b3341468c535799be33d28c7d18f19914bfe65a8cc8a32332d46675193a3264642983cc171855401e60b8c30a0074bf4600500997d630028e4cbeb180d3fbe7f78bda9f1f3e3c5db530b973a2eda986cf8f17614c565ce8bb0a62f4c4c6df93171b4d4c4e8a693171b5545368a69313262a361a8a6d14d1b2d4c4e98891892626356a988d30f26223512987d309261e34c2984d309261a346a984d3092616341a984cfc3261233da7e1cfc3239233827e1d18f1f86332a8c7d18f2012400c8038c7ca31f463c65b5009a60a40249838c42a60b4c0c9828c2ca6074c049818c18a6034bf49808c02a5fb4bf497f8beca5fb3fbc97e8bdc9fdf3fdc7f78bc69fef3e3c7fb8bb29f673dc472790131f653e3e7ff8f8f173d4d567258e491ede012c8358028a6a73dc404680690316018a8e6c5d102fa4732855c58d103a3dcc2ad853f21553e1e33b8f870fe6239c497896ea6a325b434e509d92da12627f2c96b0ff146362248418a2ff111c0c34ff59fea2ca48bf918d16813ffe7fa8fff1fca2caa86bd0d721394c7698e909ca643435c990534fa63a4c829a6cdb71b954d2e6da8dcaa69336dc6e453479b6a37229a2cd8d1b454d0e6c68da0a683353c7ca533f9a4e34f299ecd251a794cee6938d3aa673349469d533799fa344a99accd519d54cce66b8ceca6633fc46604fbf986e3efa997cc391f7d4cb66078c22a65730346115329981e3092993cbe317ed465e8cb8bd29fd3465c5e84ff59fea3fa45834ff596062c6a807ce1f201d3fce70e900e9ffb387c71150059c3a388a992d32517753e869928bb8a32f4c948cb8bbca00340045d05325a64a3e848028ffd1fe63fd45b45325a0022e92991d0011745403e710900ea133384c84c509d9c064272990ce01213947a66ff91e8a63f37f48f450d79bb2435a98ecdd721ad46566ea9194a637374c8ca4fe19ba23f8298ccdcf1fc14c5e6c9914da62a360a7cacd611f293f8e6af8fe2a18f3574863914d1ad5431e8638d78a62b4c4c98a8d57229a359a98ad0c71ae94c4e6a093119a5a4c3e68b930d9a064c2e679930999ba47266638fc3a31e32ca7f8cc831fe13fe66408ff89ff731fc7fd519198f6400a8c7d007231e464463c8fc3191146468c88c96a31f463c6524fbf98923efa806cc472019402e622900aa32731048045007a60e401c8c98c3f2392313a8c9d19318b94c1e6149305982a4c0e5ff930197d24bfe5ec92fd97863fbe5d78ff79f1e2e6a7ffcb3f22fd3e3e8c68f8f1ffe) (ReplayFast.packedGroup 6 0x51c4a3b9312a6834bd49a05189a8e64bd48c45363a3b24d8a98cd1d926314536a3b947325ea512ca38914d1b5d431e97a90c6a64751dc9915193a8e2464a7fdd4711ff54c0ea3b944b260630c27fcd4711ff14cc6a3893309f4351dc7d05587a8ee40027c7d44b28ee3e3a992d4772649463ea25947728e2463a801d4772896400a980d47728964c02984d44b28e251dc9844fc3a89651dca388fc319e95616a25947726194c16a3b944b2609560ea259477260630aaac0d47728963fba7fbd47728963fda7ffd47728963ffa7fad47728963fd297ed47728964bf460353279fd24c9a9a7d1d9269d435e8ec90d6a64347649905195a3b2465298dd1d926354d16a399344a68751cc9a14fe3a5ea3f8a7cad2f51aa23e52abfd4731b1142c6a398d8a9faf3f5c858898aaafb03fc946557b870a44348515579825604bc7b35577927e2632abac1d5138e075aab9c13702723d9aab8c5f70bde26140f9953f138e0752ab7d1c72adb2f945f7556b8c9e192c7b655698d12164c3365567a4ea26bc9545565a53a28cc94c55638ea21d4c7b455619282534648f94d0aabf3a9c7b5555d930e00bc9d8555b930e0a3401a9244a0d341a44c15559888a258c96e55579322180c4a1921caaab04848d0555393160bdc85451e7a3ce25f280bc43f202d4b4e4c0868925a5549e40c939b247d4dce9b995271ed15546098954f83e60752aa6d1191b89552e3618f6caa9307d404381d2aa8f512ca3b8ff721ca3fbc8fc8bacaa8b490caa1c2890516266a915d011045a48aaa4cd49913193fb6245847d1fd955064c081f3020246d2a9fc5ef0bee26140c781f303ad54f68eb8ccd195e32e2a9cd47325ea36444c78cc5131232ec6668ce919f634346908d371a963f8c6c58d9d2a7236646c490c71a8e34cc68e8d0919f254ee6718ce523ae32bc97f5539a3b236cca5f934d26424c6ca94d099263e42f4a945537a57e28b48e255358be2260aa99c63f099a4b227afcf5f1ec221d2a98c2e92836093c9e9552f87860f2c37a952d919e230a8cbc6711305549e4c7891f2a571af488f4fe9a8ee3fa4a958bab1f7a549c8cb552b9f42465a7ded4a5172d51ce6bf882f1b0151de5ae947716ba2d7ca398fbd130551ce078897ea8ef263c97d8b5ea897462c4be5471a8e2262ca259477130d4bd64be92f528e6261aa94ce25201d549e8009324a7e34fc44c5552589de134c9075523810e07eca3c543383be50cc2bf897eaa0b04bc4bf81df2a0a51e2a7fc087024653fa7a4c9870902469c7a491deaa430494a8fc3bf071d54764be809103be00b493c551ba3f22e62a8cc1e528b6486aa8bc0952879545609194f6aa2704c409988baa20f021c8835511928220a448b550f9ed23e34a86c4f309223fb2a85cb3b01aa2ce2a6cd4d910e9542617b82eaaa0f13bc2798f68aa0b25fca7b802d02a64ef27a1cf4f1e864a82a13c95b284d540e4bf85c70afe482aa80cf6921d2157482b5409a8122612a7fc04b29ed53f64b0881f122d53ee4bf8f69234a53e629d943aa9ef00b493854f59dda3bdc28954f38a7648d276ecedd1db61442a78c5171dd614429d5c98f130e3db49d586c11ea24a4aa77c99112865192a76c9870e66232494950efa1de010c93854eb91ae423aa74c8e329c9539e4bf88e10a8e4212a72d10d131d538e10d94dea9c326040268981078e04040978fb6a8a73da47c6854d28a5537e117929aa9bb3d3c7a190eaa9b700c49385089a1122602a6ccf4710dd535e1fb83f4a9ab148428f899ca9a7077c09281d0a9a32064911545fa8be4a4aa67c2911ed5533620883f49f9b25fc2e185411f9a282c95c544d80de5132a65c3911335511e0f99446a993170c7b654c78b8a4b52a62c98d1286530e26c9224a98336cc9a69429297f37146e3909f1b4a36b2a5ec6b5256952ee6d68dc0a9732efc0bb8bc0a96f47e45d69314a96b0eb4a5854b3930618fc26292c4a963101495552c593064b1450c92c69feb2c547fa54af9242260a7f3cf9f24f1516e0ef945b1305462e8c58f9f1fcd52b667194ab99723332a54cbbf0bba2f02a53c97f0232528aa52cbbf02da2f02a51c97f1ed64e1401993bca943263481a90e120a21b54a4fc4cf1ed9514e7d89452a93b26042aa88751e564aea870d0e11319500624194012821526e4bf85410bba48e2a4cc7a9099e489aa4bcd991b59525648189011175518ea318980a86b50d491e543383ca077ca195493a00a3fcaa30c9811f46157ca305491977e175c5e0548f97ce2fbaa46c1fb03a1522e8d29466a90320d4a4051179a52445c6955489a5823c7c8e2548791ae22eaa42c52d2529520e86f8f0f2245520635c92b4a8ff07940ef897f11ae3f32a3ec255049e3d9aa3dc18903163d9aa3cc1df02320742a3bcc75216231daa3ac21b1ecd51ce6a993751aa951c663a8fd718ed50961b79424a8df4a7c7859224a8db1b14422546b9822192c609507b931e207c467854520f551a60f181dd1335519e29b9252a8cb48545299222a8c7157c4778fa328c33bb495d54518c765142a2fca0b252151762a2888124314f164c2863d2789516e2a3897ea8b341a493c545796762ce406c80db1ed551569298f68a2d73c9c8b554539ed214e492954518c822672a27cd211a6d5136032927ea89731d49e78c76a89307eca23c1310399)))) (q (q (ReplayFast.packedGroup 6 0x20a486d809512f9436ea0d843b088a485c4918982acab0a2c9234eff932210ec4c4941b012a25f2b23d4d91ed9398676387430dae5862b1ed543248d55de4c8843b22955196a328990ac87590cabb897d2c8610ec4c1963d1f3e025c4c687411cc2260c7cf898d0e8213ccb2385ff1dfe5672b23c92312c2025c4c687411f62591c4c2818d09ea559c954897f03ca59540f989810afe562c4c790db26fe44844779112acab26349279151039a40fc7cb8f9d253e1b5cb2a4e619cc226343a0964109b2489a730c985031a13d427784f32296559c954903f12fe079494f92270a0e142436b8f69234a562c7cc898f21223984b2c5577931a1d04abb8f031dfe5672abbc9912aee13cc7d85577932225844c687411306248cabb9216acbf24bc917565d8daa518c7b6565b8a9a519ab2cd21124fe595ab20c94913195946933926b2b46443491a50db931a40fc94f89170bf6436ab2ad0651ed1591e4919646ac7b025c93a56478bde3f5ab1dd6391ed1590e4c687412c861f343f387730eea1ddc4c3897d2c7e02544c1897f24ea4aa497c802f0cf258ec4c293532c8e54d4b1e843b2caa263cb2896010bfe20bc908563d931a264449f8829242d591e4c293532a32263cb2a9144ac8726343a087e112c2259c2229643112e2284b2380a52c7a26444778981025e4242b1ed63b1309591e4c8898d0e8258ec4c2818d2422452cb22903f253e23bc425898103e6454407d8f670652263c8ae89830a8e58fc4bf5643931a1d043f08961088a259cb2184d920a1590e4c8898d130a0634908914b105e40fc4ff929f244e262436b84d52c865914b1f897f234a591c7b78255014a3da4b1e88752c82430445f88d7221a261c939802f12f959064c7964111a214f49cd838d2876073c0f2897cacaf0ca41958f66acab078c0ee8987087606349c0840f131251a4aa18241074a491a9c0d37f27020ca47b35649ac9210ec4c855ff930657fc90d5653930619e42a395ff2a3159464bf898f2c02562c2c59140ac9f58044c7564d898257aab25c31505d559264c8898d229640fc26c9226ac8f20bc7b3912d065659044c75645814649fab21c82f06660ca44c796412c7e25fab20d1a522c958fe4be80952acd58f64c2818d1f2e156c8a881f3130158ee4c684d920a158e67648ec50bd65402b1bd2f924694d069a09342ac6b1bd44c35633810a046ca7b5631ac2e586c4cd562f9fee560487294a51755587eb0f898d23a2262a986d30d092a2602b16cd332c5755fc6a390c6ac532efc87e8bc0ac4f2efc0bc8bc0a7934f244c254c98b8e5322b12c6850cd9588e4c38701248e550c4c451fb977e2f04a5491faac433cac7b6561f9a520b4c695561d9cba396ca2b897cac373364b098cdaac33450435e92b4ac2f336c66c82931311585614982951335584e14a8988a6bb4d748c456118eb62632b07ccdb23ae1c144c350fb8dee43eab06d1191b5a36446cc55d1930204c4ae8560b85e6262ab04d2c1143e4b2289ed13d1305581e2c788ef105a2302b02c12102463d9aab3d56712f9580e4778f8d117158062a388d1223d5036812940cabff28b48ac55fd84ae2622754cea91ed557ee4c28bfb23aa57e66028c1a9fff25f458a8ffea8634c6c8589430abef371498d5181a30226027c4c6951f1157d6880907d133557ce4c1863d258957c647588f3235957be4c294f12912421aaf6c7550eb23da2af5c75909ae483aaf4c2a12bcf085c11f94deabcb263c4909526abc704e4724824d005e5772af0c02f24e5532e1cb94caa38f30848e38bfb1809577e0ea89bf039944ee49f913aabbb3d9c89792709e2b36e46dd91691e29576e608956b182557664bf81df24b547064c391c113d2490aad2d0452b49575e1cc8986ab47568c2a4897eab6f0df47b5888d2b6d571e49195c6a3c73a948f18f6aabab34dc6e28d4b1b623f8cae9d0b11b3957461e18fb6ab9f19cc46f922eab9b13f427d8f68ab97262c1109288ab934dbc3f39286a5f7263c97d9218a95f172c8194fd79286245a9e7d3cf1fae261a944c98b250a26e494455c79316571c11194af131d571e4c583072509571634291c4ab87013c85f55bdab7a263aae0c877144221c2834d06912f956e64bf83a12b7156fe2fb8923122d56f69588a1b246556ee3018941122d56e601c9204a24f00d44c38243224d56de7bb8f6cab6b1b5c95a55b39f363db2ad8c98124de26d48da53a58de24e92ad7c8ef29d71bd4a755079a0f2245aad6d36f0fce4ada8c2d185130556ae36a90eaab5315f491c55a79032569649f8916a30b17dc8c255a381e24bec4c74f059dca3cfc78255a185ee0a7ca0d559fa5263bd47a78f6cab3b13bc9f45535aa6a063c4c2559b9282487273dd2791cf649daa63c9810d02531a9f3c39127cd56665df8bc102fa06047b5559792424124111898eab2b4814748925aab2714545088518ab23261c10e9246ab1f0344069899aab1b3ab47b5558b92fe151c46892349fdf1a249df50c193220ffc860530d80a22622a85c031024648127ffcff51ffe542c5925429a03a50f2a60c98724da27c4922554daa9a4764a60554d931e47646d9934d2a9a50a28c5d477175625f48c58b15261a2604872951b1fdd4006a3b8bad130225fc5cc94a520022ed45e45589a3b250a298ed1d926394c4e97a94732896) (ReplayFast.packedGroup 6 0x40664be8f6727a64062b5ac06b24fa3a0494156b392fe19c4ac556b18dea205c47788cf118946fe4be8307007246fa958c98f256228d491f56af89da13c47b456ad9312013c18a9228ad5705ac0b3899aad5326349128a3f25415a9e3ed95fd05c15a964618a2711715a8e21f813103b139a64c382f3044639a2b50d19d2cae4a32b4fcd0d1b8a34846d88d372cd6574ab4ecb99261625fc5e48bcb294a2eac98a569b812a077c86ad0d503a15a6694c956505fa261ab4bc31528fa4332994c24126515a568d181f32581426e3d7909aa113260447790889f6b3ed47db56938ec22632b48c98d206a3db436a929ead1f124c873568d85f2266a994c2f305d13e8e4c0868f1f45425637e86ff212950de4689436a65b4cb49948c11182630245fe89e317f55a2e4c78921223d5a2637f88baad0f260c4908f0c9ff713b42788fb0a163336466d91d70e7a261aa79d4f712fe3dbc9388f691f3e53ca9fbd3f7130555164c391372a895966b2c8990aca359444c756238dea588a7cacf9521614d0e7ca9342a017402c7fd4fa19f422f329a2d325179d42c68589344ad0b42c46cf4ff1a18e34bc6a45311a31251c4a25947726213fe67fc94711fe2330ab41cff9197d55fe7fc8cbca18f431cabf4fe39a9a3f8ab20c0a32c813e4697c8f90ad0323bc1e58980ac3358640f5897cac3325fc33c8982a72317e42c486712721436e76890daacd34504b3456659ca25992765cecb2c3159fe7638ec30dfe580aa06cec92819549ea93898ea6e74dcc4c7559d8e821304ace54e3849e0a64a714e619d9639827c4c8f31f11571e89e95c6a8b7077c0f2945b247154cea998984acfb077c0f2945b24695586ab08990a31b0c7ca7154818de65202a1fc9e1287d4f962c993e4a78710ec9e153d987324f629bbc5f509824dda8d3d1a7130d409e813898e9f6739247d956399d9a58e2b19c0492c6557a619795e8ac7f1d64ace55b786fe56daab2d565131554560489514a6ff17b425e84cb241d503ea078986a96b0c14a5a4e798be614ec2c19252a2ff17d426484bd26ed4ec69d889869d074f3c4bb86cca6174c8c9855407a3461a148295365a6ca25f2b21c2ad05622634b2190b9280e3a0c4f081c710062624173824f04aa51ec8bf4e83a80e590c85c8e55131a0ac41678e7d1d0639e474082ad100626244e3843b05ce090412a89832cc210ec4c88435138e26349bf963f0382010449f9023249e463420b564d8bda5932a03d643131a0ab4a035537aa6e2612b3dcf970abe45440fa8984acf31bfc37e8f68acef24fc90b5407900642e4a03897c9d631b144679230a2ff260cb3089849fb70eb41d2899a9d83263c48f8f4cac0f248c90a566f92864852b00c5f724253f664c88439242158fe4be92752c7e3e7c7ec566da25a4a6aa66c53b2435437686e898caceb1b144c354d193221d1449f94d0acd7352c7f15063932220dc8315643ac8659ac15696752c8659acafe82ad0876545c4be5675931a26443a2893f1052260c4c895fd1246485c222951712f958de4178829242159264c088ef1e39436e86d898eaccf26343a384d520a159aeb3589852c86263415982b1056a0b4c16382cf1cfa3a0c73c8e81055a1d0451e86ff0dfa599c0c696490822408c9e4925103ee07b44c189811f2e03fcb1b967503821354260959d2296241c91356378822063437a89870dfa1bfc3a09637084e5334b3694b5229620bc4bf898f124658042bf877925ee3da42ff959cac930b3c16382d32cd6590c51e86ff0dfa1bd4b33898d130a261c3a082b305620ad482884d51ed2260cb2481f303ee07b44c096752cde109c95583b7226e581ab37c99b2c460e4c1d59606ac9339e474182cf058e0ad415882b32c8659ac1698a3d0dfe1bf437a9667131a26143a0905109aa260c0c68987055a4544927903f081e4a7cb24898d05a61d047408e791d0659acb218a3d0dfe1bf4b338985031a45447cb905109aa260c7b48f7321d259bc4bf90570be63b040ee897c9d8325fc760924d2aea053c4c085cb1cb639547ed818522fe041ab24d6752c923f047cb86ff0dfa3da487486f5130e28f48d2853b20ae41942f995751d62109c90892ab296a0e341db915d10962302758c6f5130e26243808a3d1336550cb1183931d623e941d581552c0e2602b24c97f2c92109cb3656378dea261c4c487012a8649144be92a9011a44bc0179664aceb1bfc37e8f690dea261c4c487012cea25fc33c91a50a7658dc0f1897caceb0784b245673825e59c60269270acdf076c926817f02ce26047c688ef21f159b61da92aaac931bd44c3899b0752588ab1bc99b2a86588c92283ab2c6d599e4c687411322599c4c8898d2c9217fc4c156498e8256742608982accf3da47d89063130559aeb2182b505a60ab4b35898d2cce1364b24566b855a0b4cb2195fd2cd610eca8b897cacd726344c884d91e0559264c687411e065922b34cf691f1a15642f58efeaccf260c4c696612cce26343a084d91292489ab33c9e12bfa545c4be5665a712537ab30d6611321598e40f891f242d59863a2892329df17bca774f03931a1d144a19226ac8302947b35113862610d4174537f92fa025495450dba73615149584eff8a7e494ab21c98d05a60ab416782c7056a0ac41598f791d0239e47418e7d2c863bfc49f87451312)) (q (ReplayFast.packedGroup 6 0x4c5e40187e0a5eb3e2c8a854739ef23db2987c5ef12825192a6bc40b29ad51de81f902aa897221c445899ca97734cca5d547183b646260f781d0a18f26441fb84092599524e84c90bd292558be26c89492d515bae6d28dad2dd54c7e98f90bca3cf26441fb840b25a155361fb83fb13355e1ebc3954caef75dec8f3962eaf0b5e14bbd91e7218d4c46bc291e72ef64c42992d78523ce5dec992918928e2512ca3b930f1a8554e6bc397852a71462e8f3977b2315551ebbd91e72a8d5626bc39588a6275dec8f39785264a4c4a8ecd7852ef6479c99291d928ee51cc97a947128964c5c7f0514daf0a5dec8f3932522994d5ebc29356a607479cbbd9302a66f5e1499b50c9af0a43227c7d1e71f1d463e8f3977b231d400e8f3977b20054c068f3977b26014c26bc2977b23ce4c949845585a3ce5612982d1e72ef64c12ac1d1e72ef6560aac0d1e72ef656027fbd1e71fed3fd68f38ff4a1cb5dec87252fdaef6479c97e5327aef64c9a7f4d77b1fd22f8c5fc5099af0e426285ed78721795f1ebc28cf8af8b5dec5f057c3aef62f7abe0d78519f55efe45b88b30cd95ef64c892cd13be4842bddc2e113860ba2bdcc31501420b7ab1ec55511025c8ab46d68d2c79508631e9420a6ab00c49aa528d81da4a32bdbc0f525194f2e4c382fb27953f0ebbd978523ce33147e15529af0e4c84a9457b5a8f64e72bd9cf7f13355ec64c0848f0bae5c42bd7cc1d17ce4022bd6c53f2d155eaebbd91e72b0a43947de9580af5320a48f657a789164ffabd2d009200f401c80557a39f2e4422bccc97f00725e62bd0d4e911755e7e4c889212c015e764f7926caf37261c7b5901104224912bccc97f01da5e5e1d89204af2b2344b9457938d0a17a49d15791930e08fc9d8578fa0224ec2bc6c4831ed95e2e4c383b124d95e264c8874d2c0d5e1e4c68e0d1296383abc2ccef2f0a33bc4c6874919e15e164c5829f19e1471e60591c6ab87570c4c457839322258c4149220a2d73cb48b557818c8606ec4c2577f8b2e047c4c04f25a4363c94963577d81da4e2abbdcbd52a6a2f5aab7c98517fa3024ab7577993220ffc14d9210aeef025417d82e0aeeb264421b829b21814dae66c936b19b55cce4c89733259d5dce7358f6a9fff479c7ff577185f65d1abb3c3b92ecd5dbe222843b242d5db6ae98db0aed740f486f5769860e5782afcc9830c1257e2bb3c3b12ebd5d9646b90caaec7259cbb0c59323d95d7e4c7887f24653fae4c782231fd55d769839192aeb7263c11183ff24d552ee8ca962b29755d661119246ab7b263c43f95bcaeaf30440dc8c12aeab025408c81df2a7d5d4e0dd95f997ca304c5f795f8aea307d409281df010e10e40ec55c1931a1b54ae08f539ea64382ba7c43f2aa15d36b9b88beae972cec59c852d0a562672ba4c31501120b8aa13c805284d5d1e18a808905cd5d1621d9516a1d726348758a4325415d0e7b495ed25695d0615482deac175a4c3ab87452c160b9ab9fd1e71ffd5bc65f88c052de15cf6abf8cd0ae770ffc19190c113be4b32b9cc665184d5cde37986f91ed15cd64c788cf24655cce4fe914aae6317cc2fa8f68ae5f42e484084d913193f66a9a8fd8ae5b13643d0572ba06a1e243c694f0ae53230451e88beae4f23bc40b88beae4b0ba44e382e6a12f4e2484b52538b32494ab91c873147221d27ccc981091e3e648198f6909aa53d2b90c12d026a40e2b8fc31105e20b8a9eec9850d1e4f72b46c2ef2d195c768058c1b185d5c6e1f383e1039d5c6674a8f6aad975b2c90e57178abe21e273ed2b71cfa4a12976c0ff25d9431e99290c728ee51c4a25930f1a91402e992900aa6234c949885193a64a464a806d32520194cbe992932e9f7f4c947df518fa64a463a7e1d3251f855c564c5892322455b2e5179216a9d353a4b658986ae270a3c92157118b261a2496a570f860e262ab86d1f707320e3aaa6cda52d0a36c4aa6934d1b3256246c891191b895c2e0f981ccae13027c02492709e4715349298f230b815c1e1fc83fd2d555c161fe92aaae0710e4aa84fd78eae3f5ab80c10106d5511ea238984adff26444918745244541864c8874d20c15bf64c889650eae4872b7dc8231dfd523e60f91c723aa523a787cf0f0ede1db4acf56f9aad6260ab7bc9810aaa173495d5551aaa226fca2356f5977e17945e056f3a8d6260ab78cc1d17ca4022b10d43b2c4248e2b77c3a329d2261ab76c68f0abe18e2b75cdc11b8644646c8935eab6f36e46dd888f2b6d3e4e66c8cdb1f26533ab74d2b9141648e2ad1d5a313055b9e7698ed727e15b964c184c10bfe486ab71cf7d1ed95b864b296df8bee3fbab6ec98d206a5a4426890509d273a4c9354fa389223e8ab6dd39b0daa21dab6cce531c9a40e2b6bc9172dab17ec2ff8f68a9773664a5d56d399b244a466d55118bde5442b68d68107022302b67c9912d264872b66d13d07fe4882b65d10d0772263c468897ead931afc3dd92a4aca7077c4bf89312ca55b1e4c289390c824b22992cc3d2c3230ea9a2d345264a5b145da5325a64a2f32b62cbbf17822eb44ed8baaab6f36e4adb8dbaad035a044c456c3886e50f614d943cad83263c2a386c52d7f4864524911ead7b148c2948f6cad7710fc04a90ccad73207c4c756b789b253c2753c2eb05fe0bc44cd55c98fce4dbcae48ea7256d) (q (ReplayFast.packedGroup 6 0x538e18f94e2a9031d44a404fdfa61a3f7a8c9cec91d8a43a29aac12326a96286c509192b1bb43a4c5658dbacae62f2904c18d241163663989450b1af3eacb9b88bcb1ab077c90458d3a35a192444492aeb1a31574ae253ff891a4ffaa2bc26d04e6470ac37cb3b167261bca2b4f1b85360bdca0d4f1f9e3e3c6aa25d44b1b7557164c284d92b893c9e834927eae471544b918f2724a5633e6849786b19b08ac94d57879bf65e1aac1d5832325632e12082fb2ee227e4ba45819b03236e2c64c8871b75631e8d69050b12326144a4868331215df6153977cb18b1a0cc61c5e90cd939de8c38e7724955f864a297e0aefb40e4b2b977cb183306c8035883b1065bc2bc3cd231a6e59ac7ca97872c5634ccb4fcd151a39625681a939b312a3db2ac4d34719ce5624be0969ea0170a6c7ea5303a606402a8dbc18d03ea46dac5fc98f119e1b1488f52639a42498ac5ec3ff20265ef2948d291147648dac5dc9851292155cb918f2d259162e6b2b9210b03734dcc0d58b785ee4074a0d58b5a1723e62c02c803300962cea218329131d5f762ea9110a5ef156c97b51559822304c8aa97dcab572524a1090352b5562c640b898f07fe404cb1b58af88760654a0f9039238550be9a3942eb15b5cdcbfc8f68b1571a54be458a9acae5ef2c53d0e5239160be68e8d37305d62961209138afe33b54bf858a383ea0634a0158a197ca560a994c29b2651627e2489108a42f254448d9216b13b5b54b7f5493891e144a98cd31b2632524ac4dd4e907625b44c4cc817131d398637e8e60b12f135485958958daa1b0c9565893930a252426c868f3123157ca9b5257a4aa26bc92b5001a0025f0ab4ed69d2f855f1e67297c6b11f25f401c81df24ed62364c88fb130f1622e417831d30f14826b029208b11325fc0ef81212f31621e27d9678b10b32e4c295883b0e6306a75cc2fb04d53af675e8eb91335620617982e6b0ff4044135557787f255da970d0e525c22f02c1ecb3b167260f4a2b56698dfe1bf4b34526b931e49ac4e59266a6ab02749aa587b875e0fecc3d587d83f60762c3dc2ff03d24aaabe8c98f12625f42c3cc99112c65802c3bd3a1278a3db2c3ac4450876484c4918990b0e747545fe5871919e205cb9452e197324b844bf5307a60e464a8becdb91b76434c1bf837d22f95c9e4679726a4bb4ef492e8931131d61be7be96bca4bb4ef492e95a3223d61b6aef905301224672c35d605039d5f366088c1303725f32bbec1172ef94ea69d4915cb0d326440c6843b2e65619e6088c132bb606ec0dc91cab0cb304460981bb03724042c0bc167302d618eb428db0b0c3076c0ec585facae5de2983d82d260d60562f59814b0bb595c8b6585b9962261c4c48cc523ae5feac2ccb9912fe26045d694a53071615e4bf81df2f2d615604a91a0b0a73334c21579792fe00e4bcb54ff84aa53fac28cf7b1ed54b86872977b25c22efac27c97f0762542ac26cc3320193aa64c380392fd539be7378ea8b0972f24be15849917a292c45c56b9a9d20ec4b5c88c0ab230a1cac85847a39a2f02c22c4c12a49610e67197c6b083264449185ff242560fe01c95d8b07b3decb5e583b9f964e6ac1bcc1b306d60e698a90e4aa4b17b4a925837999a30bc8058cb8b06b22fc51588c2b067233c40b952d145622fac0cd8191b7560beb358d33305d4a0631e9280a67f4cfc931cd372682606eb35981a9d773aec9315831a1ca2fc2c17d62b2f0d60b68729008b057336466d90b10e72267285ed31923d347a485e5251997633328afc9811f1a457abd1d7a324a160a667197c71a11609e66c829119b554eea9d97c6b04b2efc5e095991ef23f82bd7cbf12f5d607eae98dfb303d542ea85897eaf5f2fecafd8c052f5d608e617900ab04343945f88c04b03f36c46e2931b2a516076c0e8986aa5b205ca96568d930e0904b4654ada95a5f1ac0ed24713664912982d3052325591ea4e9646b0374d1cae9942fa85e5622c0cc37d06fe3daac0bc1e724b560562ae8efeb027535ca3457fd8d8a233cbfe580db01a263ac08c5390aa2494abbec1912ef9603e2a08671215e48e42408f292e624b6ac06c93127dd602e2a092dab013248ca8858078ab639e2c02c7e70dea1f82c01c92f12562672787c2fb119e24c49ea91db09825cdc78753579ed24dde26a9376a31f463c7e193573003475c65757ffa7e2283c86855bf9052258c49f95beafa35f444c757fd8a8a2112bfdd2ff26ad5fe635c95b4afef19dc91757f5890248d2bf9c5eb0bda3da2bf8cecf131a40d426790ceafdf42e48fe57ed8f525592bf5c98705f649cabf4c6c310895f9e4b09060ac0326444919600afcb264414d973aa307260c4989182af033044bc08c12afc7156c82b4e99839a3a640e757e18d16487ab6fc9632dbd52f636994bca3e347cc4c08f6d091e47c2befc6d521c15f76323899cafb71b148ad57d9926e2672af0c2fb2bc15f5e8d195deabff57fc4c157d5902e4e62affc9310a8e57fabe9d33926815f2e5d597cb130152b66628989130e32c48eb94acadf7163c2ac96faafa34fd49f757cbab0a5f2a88ad1151ed15f3e0f681d8af9b5e047b55363a32a4d8ca49d0d723d2524abe5d0e52a365deaa9dccc5131232ec666953aaf93201c90f5527931e3b4476a85452a4d5d7e4c786c32ebd3f862e885d71ed9) (ReplayFast.packedGroup 6 0x260c9e792cd0a764d5c8d387f5012a506a966ce9b1eea261c90c93ed131a260c33883c3287648d491c84812e624b6c7949035259a486c8b9999b031a663ccad95beb3373dd47b489832e626342cc9c987131a260c9e799932b46150429d999b05524ddcc6c8985333222b4bc984f131b9666e4c199930a76150490c898d279e470c85c999b23860c4c1889812b3372614ccd9991115e02543a18f3d2836437418087a92b3d666e4c3898d279e2614cc887430de65fe2a66c5f329996396868903531c9636615498dd1ede40e40c892f2b333261c4c682a926ee5cdc4c284d9333213c48d38fed012a47f481a90b920a166669bb98acb327261c90c93ed131a260c33892350902664c1549721332e1bcc41597f8b327261c4c1867124324fb4a1d898d279e470c1888313332622bc45188ad1f0e66644c389830bd21a14c89809531d64b6ca0d8301252653b4c6c5999b0262612cc9c987130619c490c93ed246a120491c943b131a664cccc85f30bea5cc481297372ff166664c19219131a19c496d8f29012a260cc99898707863c6ca0d830121a21d14bde835102620e3acc9c987130619c49f69235090250ec4c693cf130a17a4c89999331a22632cc9d991204a1bcccc9599785524ddc9ab8f7320724f4cccac04d29e5604e04a813103e606349f398132d45664e36892b4a6af40949ab5991ad5e17a426c8095281a506c7b48301234d663e908835102620e3acc6c8a7116625544ae998b8daa261ca2f94ed1ea21cc4bec8876a59b3a6c8e190b9131a260c338913d124664cc9668985207e644c26c86d5254148664c193cf131e234449885472432292488f55b18cda13c48a05295826a4a52747ce8f1d2e56c2a2fd45f130d66267cb85b31f6d661e2ed91acb30b0ddc9305983a96e3ef4c2559818e7a2672cbfd0ff227d4afe95f92c914622612cbec40b226d50b6129942cb2f7263c2a18881248165e626c90350daa25243d0597792ce59e43f05975931a13644a492250d0a5224c68996f2db965ce18982e2b2e35104a7a923cb2df261c241942329e2503c79d96aeb2bb0cd4cae596d9fda3da2cb5c4d5244965a69cd93d8b07721ec43e983ab2cf4c340278510b2cb3f047d25963930a10440809186b2c31044b80524da7764932cafc3a1235152de985984b296e5f0a7d4c6851f51519e2a89466b19363246dc5295825a3d9a9bcc04d26f13bee2f190ff1dee3bec8d69294b2bb4f4c81d595b8e8a2632c88cbe517de64444c15959887a258c4c85215a42a2944909595798364032caad657131d654e41788b8b1a326144a498d0b2a33eacc0a8f68b29f42e4b54594d80720bec93b539fa73e2612ca5c4d925815e264c889652f11528e72b8e551cb2528aca4cce72f815366bae91d5130547164c1900323aa5d72a3cc09528f160fec1f897ea46360ac7bf96309f473e8c4c05675acea48c2a30c981130a157ca3091c529b24b2aa69c08729a5651e21d943f30a9536678494d8b28b3e4c7bc96d2b2872fbcafd5477a81251dcbf6594189b2489ac29c989198a475cc295161ae6e4582c9fd0350baa46b27fcc24f1ff1536643a94d927f63db2c9ecccd305164ee8c59008a5c32c949704ffd9ffa403ac9cc96709ea6012c9bd19d30f9498e99c9262b26b54d42fb92ceb26744f449197bcb263261434185e927f964be0f796a2b25b4674c2a592b92625fb2c39d00730e64c0ac94d00d265d3ae601c8eb8afdb1314bf65483a906567c86f59278f5212fcab259259a663f8ac3ec08730f9648e044964ab13f2604344989eb2430494b4d591fad063342c8ecf132165646e69a8fe2b1ef55fcc7b8d20b233064c975545583d25c129fec9850aa618f49fe540b8f52502a9dcd3b928a9430e50a90c2a3ff47fcb2559179ed24e9cc8ac53f223d644e2f4942125b564468e49882a0870644821590f8326410ac86d5951ed5642e35e95b4a797261c12493cab21317a4a10861ea00b40147f953fda18628549fe5907abf6608ac82cb3b2d7a2ce2c81c5cd0b9e2672c80c4c509a24a9ac7fd47d253563f64ff9210b1f70904b25587d83be0464c3e58f99fea4c52c7bccd131eb339cbe258f39a2a4d62bddc29b05e65eeac35c2a5054e5904c355885b10a3422aa7c1192a9d63c601c82fb24f163be59d93bb167163b665798e6a52b45dc94a58eb928e5f22c74cbbf02fe2f02c73d1912f8e331497f58e5941e4a92951c7a92545638e97f97c6b08f611c5df54fd928653f284ac961212a3f5ac70d111091e4b527fcc2a529bd5ad64be96b513155a867298e4f2d41425e0ca8e4f212d604641685f330215b264c587f12d91578e7268e4b2bc54cbe9978ff89f7f3efc7fc5331a65e4cc299bcfbf26613ff684c8ffca00b426480257c1af824cdac6fd7c11a1d5f16be08d0c9f433e84be25345a68a5f12806cc3520195f0e5e597c2b1ab021cc6a5651a4d65942c2fd85f132162f6c5e8990b13b62744c8550facf2543aa29d6d528a5485e90b8990a61f4c3c4c85769aed2261aba8c18d2ea149ee4be803301b649eab9dd73b13215b9e76c96e6ae235c444c056e189ea5b8286dced521b53b2e7638ecaa81b3b0ca0656659c9a5992ab8d5352ae161163a79844b0f71094c3d5815903a6052b7dc5eb2df5509e34a9426acb715ecb2d56d1a9d25b427c8d5a31f21))))) (q (q (q (ReplayFast.packedGroup 6 0x4dee4708986b21f19144ce56e593065994b72990f131e656c2fb937aadcb260c338898f1262151cc8796e5317e161c2c188d126e562fe4c1898f0ce2643c8c2897d098a24c42a3966508722344cad98bf105e0ccc19a83e52062457489796212b764df44c258bf931e207cc5f8ec122ba261ccaf9620b1871a14c61521989ea5e4ab60d43b2159643e4c8897d321e2634b60898724324f2c4c195b1130a263c17d89310a8e19c42c488d1259a48d4a1d92390d7a4be4a60828f212e10dc4c6898307863de4bf88f0d099e131480898cb2e62456407b817309e23b6c78890210a365c848d186892369425e8219894ab63260c4c693772cca260c338898f0b122344ad89096ad83260c4c789312d8156c634285e92b61643e4c88437131a0aa43a09777131e260c49896c1130d56f64c786c32b79410e4c788d1102e66329d7d0c9267149a61c99613851646f279ac2fb2072648a7aed4f1210d662e07b8f6aa7f75aac8da4f2d9e5a430c9fd5171a7a60b82962c6710a8e48e2cc6c98f0a8622048ae4f1f898a6422bfac67b2359642e40d990aa12f263c4c195ff0a8e24c4262915d1e9a5882b32d66512c62642cb7c92321a14fce9f98986accb259cb32568f8156032acbfc7a732fd51de29d9356b01f603c4c1562fac5e2632cd5cfc12d5959964b196649d373e2cb808fc1209d65d6cba8984accb59944be5021931a1ea426790211d355f7e4c690352fbe3db2b32d6650646263c19a833332b24f4ccd58987130664be49896c0b357094c9bc903aa1771ffc85d566592fa094ccac9665078666ac1cc8131071d66ae4c186712cca632c4c6825332b2657c2c4898f11a2151c45692351306263c498915d223e3d3435e9621099e3c3426286590cc25cc48ac8edb1e22146ab32c97d130619c412999592cca4fb44c6898711ae66ac2c488b312aa22b4453895d325e51dc15297212d1e665c7b78481207248d40c892b4a8ef6564cd596651166255445688a712ba64bcbde83f704a6470c189831104a604c49f38095031a07ccc5d52b5ab464bcab47c6b92b6962eea3481d89e53260c2a092391e524b6ac97c9830ce2094c9f6898d0786261c46b8589130a1a1426c85e9325e0a6c1529721317642e4b4790b9054a0a6c4c285e909b21a144c384f709e247f495a568f812a47f495a89871ede12049da968f315e503c8579477225162ee4c285e9131a136434298bb054e0a94338898732de665c7b784811ece425c91a58bbb17618ec9cf592f930626142f48253130e235ca1691c3217265d295ad9970d724ad477a87932912639284bd5a3212d65be4c386b90dae4ad28c1c541322562ee4c6898509b2261cc5d894920a252848d6873b282159964c3898f0d8a235c4c189310a8e22b488f545fa8be2632cd5c97d32b20aa41299777115a6564154825333564fb44c388d7285a26343a38743130619c42c492192cca094ccac898711ae0aa48e18313062242e4a16898d0e8e1d0c4c186713356162490c86850bd213644a496a928861b548c196af204a65bcc978f6f30ee4674a6b5665930a5ef4c9983fb07ee5994bfa9959131a1d0c4c1867109ee1984b57941b1cf214ec1808f1f24724b6ca1d8f0d24363ccc7b6876933195fd645988a72fea1e443c784cf10de21dc79092c52e6212047f69171281d4b164c39959238642e496287f5012a0b82bfac95d12aa22cccac8983055264cc1e182530b1226343a191c32172261c46b97f5062250b451f86712432662cc9a86592e6240fc28b94f10a22659c24096a90922503c857913f246a1b54cb28f631eba3cd4ad186091eda0a4414b9613133a3de47b59397255e222c746838524d1662ecac898704a6470c85c942d1166229c96287f5012a0b82962c95d12aa261c4c689830ce24b143a38743130619c4762853b302253ec91c92db1e1a486c7998f6d0ed2662a962d02509023d248d38fed215e3db43b492c50cba4ebab32c2532cca410cc8793d31ece4a54cca51838aba39e2c97c68504a60f0ccb38131333e0254a7993e729964674a34992eafeb26344c186710d8a5fd449885470be63c34422943b273542b64c7939b247e5d7c85659abb35625f44c7995904a61624468995f0552632c17d91c305c242e427b88ad131e260c2a389310ce248fc88f8f4d0ed258848c191590cb24ebacd5c98f1306151c49888d1130e1b14456911eb353550c89b9246b34f588491f5061932217dc4b29060ad83263c47096c0b34b59e4bea5215932217dc4919214b0771454783983ab34724fc8a959a18a32285c289566f9322180cb37599f826210fc1c7599d82e63daaacfd4a92dea5a4279ec04721cd66464c7999991a2445640f911eb2ff1e8c81a848332fd581e4c885f72c0d44ee4c8874522755376476899ca43348644c894dd0bee260aa6ed4dd243226444c687452289598eb318990a9bb48644b18990a5bf105410092deafeb19c42a397f526ad517ea2f8ef5234e537488a58d9a1720c54af7598f81d603ccb50521984a64862ccdc1b32a854b364c788d11262151cb5f521993064f3c90c882f0646263c498964e9d370ba485c9050a43310dc90c599389f6593290cc3c32432664c4f58131071d664e4c69993130e1d04c9c5993a4320f0ccc989eb02620e3acc9c589130e235c4be999312fa3a6c7ba8987131a) (ReplayFast.packedGroup 6 0x90ccaf545586165152c78d8f112f95176a2e898eb24f649c4c557edafda262ac95d92b13155f8647a97e0ad730e84b5c57f98e865fe2adfc7452b7d5a8672596a0a18b264486292cea42726449108a4524255826b048984b3d70a8ccf552e7847e4b9aa58c1e92961430e4c290c32595511612a9444b1d71a44c754ff9865e3fe29bbc74726ed4bbecce92eea85750ac69459dfb3be660aa5bd4b72d3959deb3b8990af7710dc12497baa1e33b1c7668991127e43c2d15ce591caa5662d14ce5f1cb65662aa0c98102325502d13d4e91f754f0647493c0a4f33e7c93c5175a70a495a744c8d70afe428a731c81f33c13a7e74f8e631d115e7e40f979ea70f4e1c4bf503fa07e45d27f1cfe31a6634d48e88d0126b167fecff898ab44b428487c5a23812a25f2d10d16d1f82530e4c689492985687e7bd9206b43b212c91257cbaf9660e2b8cd4f11ed939968da8e652e31686e46890aca05340a494f5635931257f4caf9634b4334f3c93556a383e6680c04a81df2d46096c12e947ab24310fcc905a1786464fb2d0ad1f727d9684e7d58f692e6e5abc9da5a119b9a26243ab82530e8a262cb499a0312f9683e2f2913eb41b0bd417696aab41708849355a09a79e4adaa15cd2b2c3e50aacd6cb1512fa2c948729547177e2f04a5499ad30dd5b6e76b8ed311de5b6ad03c4cf0a314d8e989914d1b864d8a8a3c49109e2451ad02c11d12fd680e21f9516b40317dc4909220b3ff085c95b56ad9312094c1e196acb3fb10fccfe555f93160bdc03499fb2ace4a1c740955eaa430c6c21f82532a4167f612997b8b3f7262c17b8069256d522e2a7948ab2731d04c9c598ba1e646d4023998aa5074f3c9414e65a36a39947db4fbb9f7622f2cfcd98913a6497acfbc2f72e8d67d67cb8fb6b3e72344467897f0072261acc1d9832d3939be73e8e6f250967c64c7854712423d32b37c99112ca1d5cb378a4d2aad67be2fb99ed9242488acbec40f32f95a1e4c185f71306151c3389686acdb59b47b359eb80d264628c2d069230967a62a38921247d679e7b39579009a058abacc98707325d62973c22f25cd55a64b19568b3cb2614a2885e9273d521e2c49486a6d33b3c768912926d1539647294e4b3c744f449097bcb3c3233c8a759dfb09647e4b4e5839975626044bf8b9723f260e2ceecd2b1a5219d433b99d8b3b710f44b09210a1b320b447790d8b3b31ec43db899cb36b205ccda59d78d7656d2ceac0951e35674e164899aa08f26442f78941208d53ae477882929d567468e88d00b107620c4c159cfa042608ace6cd352c55486e834919724354dee9e7821d04424decb4559cb90064152ce4d3cf0436085c88f937ba6f6263ace3d385236967162a3968ab38701acab359c19d1a3daacdfc0692acd3aae73e8eaaab4f24843ab95a6b37b49bc7cb90f3337726143429536aed746b4bb553b98ab64ee28b5cf0d22d63db2a58c30b296141d621e90751f77293c45d52b5a56a1cc47dd59b992fa01ac18180d724f966de4be83071cf55dfe08c977f130266d64779728a20b077c88259b39ece41accd8d5792ce14fee4c0811927f5660e9918981175a2ed4cc159af97de55bc605948eaf2b3e74bca59ad8b9605cc4c059959ed2541c9da5295abfa1bd48665721a172200c172525584460b0a886d10d11ae4952810d73f26462ed4c258bf125fa620c4c15817b02e25fa8acd31b2a513f364bf857d1f99425e17b9922a5f3234445d52cd8fea0bdca415873a60261caad8cbfd2b05512ea258db8a4af495c4bf5529a64254a498f995920094eb64c5874f27596676180897cabff260c26095fea9735e4c08c897eb28326344019940ab332efc5e0959912fe47e44c094b93339566e4c886032b353b067a48f6caee74ef4aca9772ab7726444b08757228944bea9a85f723414dce33e899cadfb264449f96fca6e354d4b85937113095906b20947b2e1552c61d794b0a4530a6cb6759979282133431c552187365482c09c98d207e10444c284d91eb93b2eb9b8ecb1ed1575e12995d6b25f64bc4c752b5a8a21ccc7dd56e589ea630ab32c98711c259d2aebd5d71322260cb32995b2429660639c9980b347264482299a2abaf575c4be5975886e50b2a67c297299d575eaeb813132ea54d4b728323078610dc2c482a7054a26349f6838f2dde0e644c389830ce217a42f985f5130a63747b784811ece4ad491a55d782625b9419183c32bae10dcc0955d7b2ea260c2f489852dca0c8cc9a85f50be619c40989535078610dc2c4898d27da4f9c1c791c329ae5bbc1cc83970622266c4c3973731ba13c424093b5227e4c34248817521e5637681298dcb26b17a44c2842f081e64d298bc741262d4a3e13891bc9d273a4c9475975b2ea10dcb728323078604c4aeb898cb027575c4c6597592fa26341e196e5064610dc098838f0b125994cba89830ce25e4c9d19391012a26148d1971f224a0774c0982a92b7e479c8fa94cab02710dc04a971f0646470c1899812a3eb0c4c20791f4b2eb2634b7283c3064610dc098838f0732261cb77858909e213b44c1867132ea0aa415299971d9a6372cbac43709ee5c7c278898d2dca0f0c1918131071e0e64b77942d238642e4189981331a24094cba4ea3a1ce3a8c91458bf9e8a5082cc4d1a3331140fe81f898cabaf1d041c799392bad)) (q (ReplayFast.packedGroup 6 0x2344a1d5aeda9d20e84b9457b39a5234ac16497b333b15c6626c86852e316bae26c88031e896ba640194c2b5cf3db4a1084d10c715c66d4088031e225c62d72c8ef33496b8e4c2868509b25222abec98101fa0f1c7db52fb9daa3b444c7939b25f655f2d6ed79d35b96b864c08555313d65ae3ac996ab5bf264420890c49fbf4074af358cd84266332915c16d0bba25fad33cf6921f6699abd0c82f07065e8279ec98920220f1c79e922aa3d7194c32b91eab06757f41209832a13b42747ef5aa7850e6a9ad6ed4e933e649ca920c8eb118e5ca2919d233143a490273fc5470b5939d64c0908b270a39d473f9150b5b71bd44678fbab5b344b441796fcb0e72f94c3953d98b326052b77d6ef27b24f6c4c357c9928a1a3447697c8b5af3bfc85599f4b4bf697c4c84fb5ad023ed2d6ad9d91a5558f6477963cb5a75d5cc375ad1aeae472caed5acf876246bad66c59311de22e2d47c8d7351d689e1cc951eaeb3261c11192472eb2689ad65d4e907322302d64c75f27d16b1e89e83ff24256b1604a897cb587261c183803927056b066c895d2b57f0e641e1838eb57b262c20182cf25156aee10a98cca6073b5c7698ed9131a2524bef57e38be620b4bf15007aa8e2f94804973f296e64444c1900726065e04aed8f7d2b315336a668982b30f416ccc35ab9932220a4b3b4fd38cfa3f4ad5bc9810d12428495d5ab58aae3d72bdbc0eb2f6d60cec198986b567164c4c0995f0b1225fad31c32d34c56ac64bf867129cd47365e08bbf1822304cbc0864f23996abe8d1868528f16ab62a39a34b557078c0ec5aa9aeba6a76bc09a9cb54f08749225aa5885252c2bcbd5a30a765e5aa6dc129049a536ad51da2d127e5ccad50c74513196a7e0dc92daaccb1204b325a9da3aa576c4c28f772eae3daad4dc98f102e593ad1dcec321f668ead4cc6d50f5a4a7ad4bc981091e171c81951f583ee0f048fa578d92fe5e34d3657d78e8a56844c559bbb3765f5ca9b5a95aa6a06349ee52818a824a02c80d421206a64047b65a93898a4a9ad48c82b2ff16a3e37a9a88b51b57f437a913913116a2e4c89a2d12924b440c68984b363024401799b0a11726048da89b721156a262c489671f75672e4c684d91292672ad43da85234a6a0c37f8fbab50b20ac37e88c2b50746948749728a1970e6447790cab367065c0ca818d2a6a50fc81c802f012a0a944c693dd131266cc4c05a8189b2200c34284f50a2d51cea5494732b3158963019624b4ff46741fa5a7d848265cad3dc75734853e762c4857f1f3a5c2c4c05a798afe20a447788c0b4ef15fc83b5a7585c642e4b174e6d9cf639b49d85a73831a650e4c18be532854aae0f192aaa1970ec4a7490cb12fd69c6a9a85f7208169be091969ab4bf207cd2f52af926219043df8893255d69b64bf857f299250d2d35d2071eee50aad34c97f131e151c4689a4f234a669a946c1952519698e1d09a62a43b25f490e8991087213d4cea8988b4cf57b49655a65a842260ad31c2432a3d487621f897d243a262427a99d4a43b263449f882912fa263433184f70cd65bf490e95a1131151864c2894928c15e964c28bfb23aa5e92d30c991233a4302d2fc921242540b617b902ca217442cd05536580d64d947409552b4bb39e429d862325b558ce12e9632b4b70924bbb520193224674c7e56a391c26712822d04508725a8c27b818d26fa25f2b51d0450cc613dc4c2898d09ea13c427698d112fa26247b486d70872094ccea898b2c5e42e417182fb31ba261acd1c3352071566e89e92b0a08b264441490451322198c335959b09e213b44be898d127e668cb6796a31315566e33589852b36480427b9045131610fc4be95a11311411633184fb132213f482296fd131969660b280ef0299695e4c383a100723a92d2ad13d07aa4882d29c84f1b4959d64c387e72ce93e9e1108fa72515694614d843733c5693e4c7854711a23d32d26c97d255249d47cf967ca45748ac7b5545b91a2516ad25c98111de47cad24d60523416266a748fbb118a0e64c4c5a47abae657c4bf59c5b38a263ad22cf9f2761690e49f9677145e4872d20d61903be42bad1fcf970abe5742c79d62b31e634d2d1ec4d91db968ee2c393b4b473264440f917ab1fb2644c7e914ab417263c7b59131341568de2bf99b4b46b25fc9db9234b467258c7d89486b463575c4bf59c38536425a816c97d205a670c7b55a2f92fe03bc0b29256aef726448469144af975cfcbe55547aa8e5dec4bf5a2d92962632b4cd69920434f3c93959d39dae3b54c824f0b9e263c2ccd053c79ed212449e34fa19f422efc9a2958717322e5c4ec8bc09fbb25f47cf8fdca2071dc49e7928b2206674a966c2fb25995daebb5898aad835b044bf59a9848666a2cbfd97f12fd3c3e787898aaabf557c4be4efb8bbe3beaad5d5ab1319662ecc58980b32b43eccca5873b0e6260a9dccec527713cd61208f34b01f603c4bf59a592ce6692c72d8e51315645ec8b898ea607560498158ada04a62b2a45cec929155606ac09020b3633934cd859cfab02673a794cf2912fd644ec898982b0d727e4c3558058e826012a7ec75729f95ff649897fca30b0c8c41788ef2ec9465e8cb9184b3d367a44c752cb9036675abbfc1252efd3f662f78fd89e5b3c847965269848649a2ca6d94d12f9663e725998eb2bf) (q (ReplayFast.packedGroup 6 0x4cb45fa9445367e6daadbac97f33626cfadb9d73f264546669a28fa12b0e46645d55b7197f626147f4932b265a47545f38bf2b09f09041299a8f130d46ee414967eb40b575cd02564d8e8a2632a6cc1df31e1511e2ad855d288e2602980d30129b1425659d852d16715ba6b74897eac8f094cba459f99302468c7cb99f8a0b3260482c855b25763bb4b235a3185f6092417154f9a50a260ca7c9b68a7db4fb4d185aaf931e261c4c5822305363aaaad8d487130d5366a6c95b0abe710eccea550585ce0f84171505d9fb646f2bd2ced51d9e5b729a6c8ed25694a469488986b4ff262c1839597256e4f3c111964eb24f232c8f2568b931e233cb4551e1909a4ab292bc0ed24ad4c4e8a693131b8556b64c3922d23be4f3cad64f038cea4af2a62c06700de0a740c59644a41b105490657db92625f6a871c98d0e86438a97fd3cf0d8a4f2acb9c253086265cac86c97f043a0e84c865ad39f3e00e491a5b0f931e24c4d875adfb5be2642ac1d75d2b065bccd6959bf92fa4f4ccdf57e789221a249fc4fb193223ec4bf35561930a17a434293a0a827261cb9b9412a9075014a414fd59c9e392480e8fd4b54326442f79aa12ac15f1ebe38cc525fd545e17d9922b443120ca0a59ff8f9e4892b87d06909825c3ccff4f3b9e7668843af898cb44306344c2898323aa2fec5f283e707c66884afe97b9164a3fd4991934517e6302460f932726563cec2698f711a7e0f7c1f283d92a6a25f458a80952eee545c8e19b3128365c7c4c38caf131633fc85c8313131a345417f8cc514764cc48e893770982248ca628f03184e4784b739715324e61344c78d91279e1c1c381957f3696510c66d8cd1219269fc67393392f8a4d046908d372cd6574c9a6932334e65e94a5b9199367d4d3665c8ccd3086342468e8d332c5636646d9934d20ba47444c191d517ca3fd4991934517e6302460f8c27309a55fc6688ce72f8a348469b966b2ba636cca5f80952af25414a2293e32be647ec5cb9a6d1e2a64145d69362a0bb6a544c05199a88a2e5aa80d3cf04365eb279dc18d2a6a263479d9501012a25f279dd3dd130154060c6898507ce0f8c4c69a212bfa260c0ca81972a6a0b7c85c95011ece3dbc7d88f3b032a065ca808f67288a25f279dcf3b12fe157482b4f3b9ed2423479d94c4aa030f9c1f19a21031a26144c684d9130654d4726950112fe4664762905d355e25f28ccd5fd2e6e261cbbb897caa033dd4a8095fd0df2261cbbb897cb6df261426c98d8b44357f437a8987032e6884db79a21130606344c286f5130e1bf437f87dd2332260c0c68985103e248484a898ca333263c8cc8983031a26141f383d92a6a2634b2695eb12fa262c83482fb237546667d896791f1a4664dab95a312fe613c0ef897cb6df2604cd8897cb44306540cb8f67031a261437a89870fa21f541f383e53442260c0c68985103e248484a898cb44368844c75b6d902e4592db5d73f2d395cb64a4972cb3df24fccf758fd924263f2db4d0f713196d9e9a2973f26456d964b09808b6c7090c0989abeaf1326448308a512f114bb6a3d92ed1ecd6d864bf8ec71d8623842409a34b6bf586433881d2b6bb68b449f90c4b6b70c54050829b05d56d6680284431ff96d5e2ac9064b6ab57f43ea82e6adf33b64b7c5b5384a644e2a75c96129d56d464c887452c0d6d3e154874524216d361b39186b5bf0cb4d6f5b4b998a26249999335300255fada4c0cf008a032a758ceb1130d6d1e2479296b68b0bec1209748b687165437f950cb683049486a5b3f93022eac8fc9b16b67b66bcc265b3b97ca66bacb4c981023265a2d9cc6f325955f9ebf38990b66f55e4b855b35a79e5faad99c35306ae5faa773cedf1dce48f2d98d99d283541b68a58a0120d95fd69c79040a187261486186872fe95f2ebe59008b65f65a44c05b2d8b2623bc46257adaf5a263ad95c59312ce5ac2ba1c6d72e85687ed0f942ab5ab6b546945b29876216244bf5b2797fa3012968c31d25a14cce9998cc519a16c96a3e99c2af4b0634b9f969d2f4a6164a9a93dd13196c8eb9f9314b6430d2c1a79256b63f0c54c575b1dab324392d8dd8d12bd96c664c786c110fe48cad39cc2734e6608ad66c96735996c5e5da984a9e2369cc8065233a466263abd1c82f11de2312bd2c98317ca64440c697a4a3c736e488c833b131d66de4c3897d00720c1ccdb91e2a14f260434090a69f7365647dc59f7a8fa67da736c06924fd49de93b8ea51cd9553e0c6954ea7934f24bd14f099e123c448595b1584a609044c3896310525d82d89c93f0e8a245ad88c1ed03ee266ab5fd6bf131d6c3e4c7881b2a555dce93b8e7b2ee56c3616f90b92c5d6c2e1ff8991130617bc4149ac6b613262c3a090deb44f090cd135a3d9d8e1a3ca87880334796c1e36886b72e856c166048c1eb607264414d83ff29c64802d80c6810d2a2672cf0c6f533c16b764679adca8d75cfc9918bab176a677c4be8c1b310651acbab986f23156bfe4c8818d35bd60ce1299832a8e75bd4a3959ada62a66b2d7ec94122f55c5e4779716b5f761149ec9678aa5b1bd4a96509391a2424a7e9c66f1fa565a607b816521155a1e40c89832d0e2484cb45af9899e145c78992a0b5ef1bdca865af5812a25f2c8ed91d219d6bcebd393eeb5bb67cca749add130d6bc6d218990b5df) (ReplayFast.packedGroup 6 0x3ffc6588eb9130a17bc2be867129fe025417d89850d1e17bc21f898d34b668c49fe894309b25a4c85c94091e8a3db4a6484832846123c94b8529311d53fea7f956911ae258cdab90f52d5d3ae66138fbf309a6df45f28bf2a91f5a74a47932f32864032d66d78921ce26145928ff526464d14db88bfb172e52dca47932f32864032c3fd789164a3fd48739323268a6dc45f28bf336fa4cbcc26900d184e650cb70969ca1cf26248738fff196220a4bc48b251fea4c8c9a2987f2d3a6dac5fa9acd30fe25fc0ef80391d720c1c09283a12286565404a8e6ab59b1bd4d668c271f7e61345f299aeb0ff61fc8738fff196220a4bc48b251fea6d4cb7080952aad3ae6c3f90e71ffe32c44149789164a3fd404a8eb905f625844c587e70dea1d3404a803903be643438c914f365a648275cc97f36a65b84aab587fa1ce3ffc65886f512c220a421f9b53229e25fc38c803903be2624c3f89610dea453c3909b4336a667844c7897f07720b7475c8f752362163cbd451b1812a077c01c96d52a0e3da48d89ac913193ae604a8307311225fc0ef803904463ae4143977302464062c3fc98b12461d349b682d7012a5162c86d4592e296cf69969b3c9cd7090c4bf83a1311e39ec735990d30fd69ee4b29a7b1319439ebc48b251fea439cdbc8989012a0bec99193452de610ec0c6941b273a5b641539b6b36ee4ba404a9789164a3fd48739b792de610ec4c48f1b131656fc4c652e9984e6cdc7df983925d16dde04a9789164a3fd48739b792de610ec4c48f1b1316063417d898d2b7e6ddadbcd323268a17bc2fb9b79184e3efcc2694db296e6cfcbaa8b96ade75bcc7ff8cb1105226248738e632f122c947fa9323131a61e4b45898b32424874b6f568b905226248738fff1962235c731968b2f122c947fa932330f2262c88783b111ae5a2c01c857f0482025417d898b053a0a64111960504d669dcb4d82e312c65b7c13a90f530ae5aba887c29d0532263cb029a5f088a258cb4d56f3931a5e245928ff51ffe32c4414898921ce398cd21d4d312c6690ac3cd34530f25984c3a8c2736f25a6c7df8119309a6cfca6d58579ee65772b45c09505f669dca0d4e6391ae025417d969334ee506a873c98910525e245928ff526464d147ff8cb12d3a6dac5fa90e712fe077c04a85f71cc625fc0ef8039012a04941d091432b725654ad1968a9cc7164c4b198f120d2398c4bf8241012a0becc4498570396048ca0d901d20765bcac2bc97f0762077c01c809530ae4ef4aca95a32d15398e4c78e63119e443c38486f92f5a5abc7b49ac91319439e6138fbf309a2f94cd75b7783be0254dbb83e12aaa61aadbbc43b28355bceb49987913155a2e01c824105f6653473d8e6b20223dac75c821f279e5a2aaabd4d33683077cda054d3984e4c8c9a28b97296e6dac5fa8fbf309a2f94cd75b67a62a4b82a7fcffb2dbd5e264149788b67761347df5789af126ceca7f8be52f123ffc6589b532dc24c9c6139b6717e64cb47df984d36fa66bc0fa94d3172e5cfca5b5b3bb68a2622d9edb3d1f7d6d4e2bf9016af1353fc7ff8cb1087e11142bf97a8a02f235c80b52e9a236613280bc9610dea22eaa7fd4ff2e7e5a72a7fd4ff184e2e64ac3934536d62fd47df984d17ca66baa6dcbf52add53fea7f8b992b0e4d14db88bfb130a5cfcb4e948f328664a2a7fcfff196253fc4bf81df010e653406380c905f6536c2c989632f5153fe4c582fb12fe17dc4c494ff0482405c9749751087e5e24da952e98b265ea2a6dd4db087e4ba4124901d05d5405e0ef9959012a405c090896312ce40ec4c85017a36e258c4c85709805e04bc1259708a3533fd4991511b97ea2fc48e3539da64652dcd9f939d172d3ffe7ff9587268a5cfca5b9b6b17ea4cc45f299aeb6fb26145fd91d5360968aebc09a2b2dea6b42c84c5e92842642431c9a2d20556dce26c89492dd96bf64b39218b6f7087c8de4fff931209045cc8fff26464d147f49b7b13126bf4d7a8fff26464d145cb81df17326dcc08c9b7d208a0e84aeb898b223646a45cb8b9913126bf4d7a9b7d2bae262c7ff9323268a3fa4db98963202e6ceccc18b992dc2260ad9dcbf5265a6cec9985017ad86405c21f898d2d260a6441497b52aad46a64c884392d8616248d48967064644b44c78f71032e4df4892898517f66dc43009331334a523c4779982b6f76cfc5fa932d26622f94cd75b799fd24cb45f28bf2b6d73fa45fa932caaaf555c4c25a5987626962dbecfff26464d147f49b7d35fa6dac4b18b990b122e5c7ff9323268a3fa4cef998336f24f0c4c18be50ce22fcc996933136f60bec4b1803913125bccbab986536ee013c18a90e731365ea49215b77964a6ddadbdcc1f18122ff4c628ffb36f56df65fa932d26622f94cd75b7b8ce2258c2c498c536ae2634278908d2aad6de67ff9323268a26145fd9b7126626de48ea8982b6f3307c6048be517e56ddec378b151f1d6dae7ff9323268a2644db5898517f66dc49988be517e6302460f91d51305523e5fa8c09291d6dae9e18b96b5fb3ffc99193451fd2309c99b932d17ca2fca8fbc991105e47dcd7e898ea33359844c55b73b6e65cfc9915b739c920914db999b117564cc48cc8bb52e7e677c5fa8be5335d6dd6171919b13196dce8cc8fe9048a39249968bf536e66dd4db991991fd2)))) (q (q (ReplayFast.packedGroup 6 0x3ffc6589acd36ce5c24bdf899117562604334865d0cd665644c498cb0482506c59282a5054e26347fa969d262a3c1c98684912a2a5774d2d8f7331121c749ab898f104260d2783cbab1f422fd4db582e32172506c1549b7525aa3c7428885151e0e26145fe956f1dee604c7c58f6d031a64a49e48f7d2de25d4cd8e5a5b855240e49f59889131d5efe4c886650cae19a432e866b32b20494bdf88a7115a696cd318988b4b700e40ef82fb1322696c14d898b28b22634d1890b9055209240929461031a5d440ec898926ee5c7cbfc94b730f60c8c8f395f8aff3262cbfc8981228656e4bd895a3277262b49e3849135c21c7c78393f0abf34f9cd8858f192ce6d9ab84cb152e7e4c8c9a2811903be00e4db386650cae6564d6689911ffe32c44b39709278663c4afc8b25130a6dc483494b734b22f948e98bf330de6df47c7992933be650aa5bd92f131667544c45b67b6ce52dcd5895f9ae7e4c8c9a2969d17ea6dacd66899127866df4ca19928b5636d9ca5b9acd13223ffc658867135626d9ca5b9acd13223ffc65895f9031a235c2c486f535ea4df421c9074abf36bf44c25ab1a78616244c298c309da13c44c4843b012a511478d8241131a262c81d8f7331b952deb9f9323268a2e5ca5b8bf536d625fc3388fff19626ac42f485f50be6197c3318bfd2ade64a4afc93bf11ae5cdc91a84811f9a66b44c64fcd92fe6ac42f48bfd2e7e2e5ca5b898526464d14db58bf52ade64a42fa80952de23f345d6931521ca68ac8738c1ab35b200caf687e0a77f1c7c38e9234b56325fcd588689277e13dc27684f51f996ac6b9f9323268a2e5ca5b8bf536d625fc5d6931535625cfc5cb8bad26464d14a5b9b6b12fe66b4d66897f13224864c658988b35b66b488d991132516ac64c28bfd2ade64a4b7890e53456306c6028be517dd3f36d66899108760bec4bf86711ffe32c47e6973f26464d145cb94b717ea6dacdb388d713120904cea941b131a0aa415282a717ca3efcabc99b11ece2fbccd79ab1210a46747b99929131e568cb9b95fb230a4e2adb3c9892e7e4c8c9a28bab176a677cdb59b67162a5b9497097af164a2604c41973f26464d145d58bb533be2fd4db5918b2c3a674cc2390e5262a2e64338857d31862ff4ab7992928d630145f28beeb6cf446cc889928af5f5cfc991934517562ed4cef8bf536d626044c29b7d0bd264a47f797af17326d9a970d73f26464d145d58bb533be2fd4db592e1359a26449aa9882a5c36df4ca19928adcb13d4d668b152e7e4c8c9a28bab176a677c5fa9b6b13022644c6596e525c20904d66899108763ffc65882fb35ea506c152988303be63c473882e321726754154906931962c94ca6973f26464d145d58bb533be2fd4db591b7031a581446b898b09e2263432d86670caa00e44c084d93202263426c898b2d924b4cc62930d30ae4d5ac80d9011da23b542a085532f12642438897a2a36f2ff4ab7992928d630145f28beea5c32e6498a92e122366444c945355a6aa077c21d91b702423cd2b72db7d328664a2c80c4d92d7a144c2479900b18b26343d286d121b9620ed669af5162a5cfc991934517562ed4cef9b6b130226447ff8cb112fe2e5cc1c867123f215f488d8bf11f9a64a4bd796f131062ff4c6296e531962c9497e8b3b212a6414280850309fe10ec969c9810afa19c4b7282fb283667541548f4513162634315893b128e3e1c85092d29f7f120c38f871b31c950fe2a3939b0d8a24c442259378de24b2e3aa92caae135c2421d987d326e0a94a1f59838b12235c7dd548fa0564342bc4d4c90a8216b2d56c97f0ce26ab2d66c829359a5e24a4799830b123efcc90973f29a53efe6138bad1f426dc47df984d36fa2f945f95983af122eb47d09983184e6164cc197bab0b36dc47df984d36fa2f945f957bbb59a6484b9f94d2b3075e24b9f9983175a3e845fa9b6b2f766b3421f809504925e247ff8cb1291e5cfccc19859175a3e845fa9b6b12c6235c4c08be5335e64a4bd5898b1faa5eac4c5843f012a09244c096812d8624844c78399333e0c9c191898926f269eca1456c3af56262cb9f998313022f945f789630bee2eb4b6189630bee3f5cbc999ad208a2e5ab61cbfd180a306cd1590e5262a2e5c9e1921313193f5646287090dea2624ce28fd52d8656849bc898d342a690abdddb7d328664a27ebc98d1fae5eec90957ab9302575c4c45859af122eb47d09b6b22366444c94548faf122eb47d0900117ea6daca47978920026444b9f9858a91f64a45f299aeb0ff40045d68fa122365cfcc2c5acdaf122eb47d0973f33066dacd669789175a3e84b9f998336d661fca478fff19625eac414858912c617dc80b9487131257f417d98cb2e8e5b3c49f898caf57523c4b18fff1962235c2c490f50ce217dc58a9789175a260459299ad2f562e5c59d8b392c3a00e40ef81190a52036ca6d962509e23fecb579a3329161c24c379a59338968ce2c48963346613b4b1254dbaf122eb47d0973f33066dac4c28bfd29b66b44997900d183630145f28beeb0ff446c997991120196b36c2c911b265e6444806548faf122eb47d0973f33062fd4db58c271f7e61345f299aeb35b5cfccd6579f92c65e7a873cbe528315e26bc48b251fea4c8c9a290e7130a2fecdb8948f359a61fcbc48b251fea4c8c9a290e736e2) (q (ReplayFast.packedGroup 6 0x4afe8d18689039966269609989257d3faead18547131e0ffc7f556b9930e5ae48e056c5ae3a52b2ad8d5fd048256c2b9fd73f30965f0cb629b22a9f302840fd81ccb0472f944c1971d304647545fe982cb38f09044c45165ae664b3c4c7882f22c9527e89e892122954fee7ce9b6c9e2f262c11183ff33f554e6a4c91f0b1e322049cd9035098a63c2d2dc40b081e550a84acf291e1a5fa67b6939b2fd1412601a93b0b41f120cd07577b887e47968f289829d7f612c7de8ff4a3cb479421d85850b1620a4222898d22a74234d7858758ffa43d63f287e0a3cb235c2229a79175a3fa44c08cc5131220a46e69017117623048f290f51a7e1be447698751a02263449f8d15138e454c85c82d905aa3afc18a8311164a46a45da89832daa10ec2168df924264514bbd9a5f0ebe4194b1c9467131e3644426886517fa2c545f28fa1265a412433a86710c1e67748d98c2718264254d829585309a5f0c9979b4b17de432460293392e3a4d04c8f9a5b2a7141264c088d72f7e1be4b6a898503e625f48328f9734aa262c824806b00d23c5c4c58f7d2b960b2c16693fb254253eca4f4f179e2e0464ce34f179ee6262c37c95fd11ae53ec78b87050e0e3e7cb398f67043653e495092ad293d41264c088d72f7e26140f9897d20ca3e5c29d8919123a262c824928726f654047f3897d1f2e14ec37c88d703be070ca7d8f172dd246d487b87050e163e7c87e948524e93f9e7f392a9246a5474a3d52a992fa26044c281f31fce4aa491a81191ce9696ebae8f07b05a3ef48045153888a20a446b9017117657f4c3a898b131a24fc4e3915312f9558e0b9925ea2a70bdc17395052d265b2c4c15875888a235c87a882911761be44608983087620a422296d530ea454cab1886120c95efeb4083c311814a8e4c684cf254551b6470946cb1e3262c498929cb27f013c8845665acca261ac81c7a7320664fac4fc9810b22627ad56c97f11c26ab2c94c80332cd3d3e7a58f4f24594b16962897ea3df47bca645911b0e655baac6db2330596ab62409aaca0e306dc8385265a4ca27ac933575baeb63a4cac6511b980a655a7facff530965f0cb6298f8b07346a45da97c3367e2e64c7c5b3da64e6cf2d9dd1c930e64cb4dbe9b3a9f7f4724c39932d2ade6cead79c6f935e56b5e40e9ad69f1f46a47c757c599d25f12c6fcce931bd5f0667497c0a667339cc6f5683ad064ccadb7d68319a555feabf9332b6d755fc669500d983a4032c11cc1d30453e867d08bf2b2b33e845fa4fe99f423fa29a2d34517e561ce9a28bf4a3934d147f45547aa8e4722804d54720114c2eaa38bf0ae7f5cfc9855323ae7e4c8a7facff526153b364c08ec51d9a3b24477915eb4bb1804d2e59a9b352261a787c2f71e1d50fe470943eb60f6c1c7b45581ab0261caad5c63d2b5566fe72899beafeb5fd44c852edac0a4bb2dadc43b36b56be6d7c898c9fbf394c7ef5abf84866afa7d3cfa713154f1eb5793c6a7733b349dc51f7a25a47dabedd7db13156d963a69b64aa2f0904a8b4fb591de3ed2d00da0113216baed75898cab2356444c35ae9b5d22632d4cda991319573e49695cea51b0cac9465a8b927e6a2abebc7572fad5a8eb51898eb3630914cd85a3b9d8a68eabcfd79f13215b2eb658990a0db41b44c8596b931a200ccb557c992ba5f22d48c6f335213cb67968984a4d349a44c3590b8e86642acc7c12b331d5be676896f8ae132644bbe97f4b6cf6bd4db389672e126d9c33286570cd21974335995936d626244bf8fff19626b344c888d705f63c6c120941b13160b8c15482a5054e2634abc99b120764674db78f291f7d6dbeac59235131e568cb2b938b130a2524db75b6b93125c245cb9587268a25fcd9f9b6b359a2644c658b251fea60e488d991132515c26db386650cd219743359959359a26447ff8cb10072077cb84898131e20becbdf8f07131a3ffc6589acd13226d9cc7899590cba19a433297092f7e696cb4e88d70072077c17d945912aa2eac7d089810cae19ac92e82a9054a0a9c4c498cb04822c941718ff526466cfcdb58bf52dce2294c098ed51db264c4bc484110e3e1c6c7919122b02742e44c598131e465594af890350a4a4c52b73d0b913164ddc1208fff1962235cdb3895d12aa260401c86650cae19a432e866b32b26b344c896e717563e845928ff526466cfc5fa9b6b2c0a262c4c0882f1e220634208902b2aca5fb43d287a70f465324d5b92d51e324c34247849126ae5454aee90350d724bb497d56e7aeca1c44384870d2e6e5b9c891853b2cb64f7c4958efa9e0f23bc4c68f0705360aa415282a713165814a2c898931960904171937721725e5c37987090e1a1be445597372dce3e64b9193deaf2f4ddc0ef97273522263cbcb8f6f09224ed4c44903aaf2f43a49ab97970ab6494a783d95905f6506c4c45315891e4fe2791c98b1262263c8c28f11031a40aa77dcefb0b593c464c59b6f32626df4d16972b265e5594788902aa4bb0beccac941b1311696e4c899d513115a76b84898111de6b34db398f113220beccac969d0246048481c941b13115a7601c81df05f6262ca2c8fff19626b344c89b672e12260433286690cba6564b4e95fd0de61c3c384870d0df25a9c4559a5b055249744c6951526ae5ec4c72930d1e455a7601c81df31e20bec4c594591732) (ReplayFast.packedGroup 6 0x13ec17b85f51ee2262c40b88cf27d245fca22829b30be41a4c41567593165de41ff985f068e67eacfcc9851292135ca2899f8af2725f4bc9967525522622cc9cee91dde1b1449895d712fe664c9649a17131a4c54199833533464f4cbc49b3125214c56d2388cf2d7e4c54d48853f2c69664e36287e73325645e3229a92a553575c9e1897eaa534654a9492a91bf559d6b3a898cb3273bbc77488cf0dea1cbab3ad7931312575c4bf9a05078626142f486c5126225f49868949331259d47778ee933264b241299a17322e20bc199833533465cd49e99b0d10a65712c8bc6c5348e233c98a93d9352258d67719356b3271b1449887e7332658d4417832333ae233cc8b5675b42e6032c8bd9171dc61cbab1ad5d712fe691cb1a88cf2ce96b5ed7a937cb31326142f484d10c7e6622965c9850bd21a14d759876ad8757b4b615793931a25f44c5898933aa259c4be9793130a1bd49659ad71d866ab408e8fd6b5af1bd4965898b13125f24d95881728d65dd440184f52f2626141e1930d2e6204c48799ad71d923dc4b1f8f01335a3d5c3f6916b12fa4e4cd6c90c4a2d725fc8b59399274624a44749372b41345fcb1f8f6d20d26824cbd5ad7ae623eac7b481f335ad43164c4825307860a6c1c790c5242204ec09e840f2e0e66e41888ea327095e4e4c5898d12fa2624cea896728d65dd44be829b1312425cd40928702620f0c17b930d2f26252426c930d1d861244cde8ec70d0a17a4d7a897d03be3f5c0b2816926ce472cc3b4ec79d8e6ab2bc9c29b212e4a1c40184f51292136434285e9102e4f64bc993a52bda25fc7b8937f1eba4e4c8fb903f27dd5f1ec2197c726d6609ca3991c49cff19c42c48e7ea62b3bbc98a516b92fe19c447085472bf24ac47a6916a9d6325f42f480950b121b14467993928366cc417d8eb125263bfcafe8621329f653c8e14eb185f61b1449888cf2e6e3ac476d9025259a5ff47908895112218f436289310bd23cb433d868722ee437cbdd90c2ac4b45dc75854db89821d1cab253f392621b14a0287e70e824fcca0593aaa90f25fc33885471e1a669a84bc253212d4e4e12e9392b34f263c4bf858911a2151cd2799a6ad3b25fc5cb94a92d39690e4c8893f2dfd4d36c1a934d25253f5e0f981df35ea06340ec5a7b9322206484699eead874dfc7b44fd5ab465a82bd5d0c92fa65622c11d8a7304556266d296d32b6e5622bddc9552b9d6166be38d08a9a72ed475f53c5930a25249e2503f8536694481f93c4a5fb258cd2f57a3aa6a17dcbbc59099b72478cc0c83391cf9606e6d2920721a6606ac2bc967102e615cd6d59d78de21d54ceb58579dc24e92c62ced11daa4f6a9aac18d26a962265fe9888a5a7155c31c5049930e09041469048aefb5114bbe58f18d7a63c2b64c65f0cca22e2c80d7072d56102c8a55a1b931e205cd0d500b848210ecd7a900aa36f2f945f756ef931e3c34b77535583e66bd40ec546b8bee2594ad3518ba8c24754cab526ba93e48fab77d39b2ddd56a64bf85af2b515f664159730a8c360c4a3052bd8c8a4af2d0bc253086e685a7b2cf652fb163c6c7888449d5b3ab493558dfb086637acb7c98b0e8a65bac41d39b27de5ebe919913d34114b869e98f1aadcb1bd4cd658a993220ffcc5455fb9d0242a2806c247272951865fe8c0528c240328a1d143240d53f649094fca10b088c1ff8e7ca4335214873c98b060e01a4ba950e5b23e54f27e6cd2905a234aa9dfd71d3456608ad18cbfd34622612d58d2e72fe96dbe65c9b6eb28751ccc1859dfb38e40ea8e9ceed1dd244fadb8c98f0646261c1cc8249355d6226c189888b15b0b34acc55b9909241fa8a1c5db35a957e67768ee9247552de9bb98dca553258cb269808b22b6454ac05b6fb6de4aa2bfcc5412dd168c65f2941934616b06d608db0aea32ff4602898532ae4034d15946197ca60b2d18d823322b68acb8e4fad931e24c43a78fad22826452aead34731ea5752d31c6851ced6c764c888193401427684e8488a50b262c11183ff25093c967758f24aea7262c11183ff256d5bc68349596a79309044c4595592626554c9953b98a764ee2d94c39929ca6ca445d57c5ac9a245ad93c98317ca17bc5f79b26b1f70a6c17998fab05f262c67f91d11a1260babf2c4372fc954f6c7a953d2f89575669095d522b162266029822aa07120ca8153b58e824342b91c82f2df95e5ed4b97deb2df65bc4c54efb8b3222eadb5ccb936d5596e1ff97bcb27f4c34c9f53a59ed257b436b93a4b57f0c8cd5f521f91da251490f5aab884e6aaa97dc4f705c16abe4c3898f13160ffc1799aaea5e7392c9c792f29e333dfc8d94f11aeba68acc5051919976464298acee9245957c68d1868503993c8e8ce95deaf13092417d843722e16a9ed538986a50f200c27a96b78d0a5ada964d5d7288a25fabfbc8e112a624b43f697f6a91b021ca4654d9a9b225f2c23d009305a5874c2358fda27a63f2cfcd2c12c1267e496456d3ada6261c8eb89889f273e4c4c45a0d93165aacd0682c7250d604e0479428adcf261c7b5901120914976b9f9b3f1731412617d9048aed3088c1259768ad3b63e4c165839975660e273ad47330594aa6be28cc519995216cd88f66a1fb610cc6094aab6f7261c1439b7a9fcf094c1e1999eaa032604344857d23e14deeb0c8671039d))) (q (ReplayFast.packedGroup 6 0x3ac4602932f3696432499c93412a52205c42b889d246554a66d2934732ba32bcb9e8b1531ea348469b966b2ba636c46e295291b8236b46cc962b1a6634746849843199a32e4c609af520064114c82919b2e824c0acaed2c904a6691c199995ca87b0bdc14d943d05d213dc8cd53db931a26144a48967088217a404493db29a2262412983c3368a0c54027942d340a4b24aeb898723fa6624153897f342a22ccbe853db92ce11044c582f72c8e2622b5bc98d33aa4bf278fced71e3d664e4c58307044609ac826d0112a8601acd5e526fa4de41347cb91a32a6d589684d9050a82f25fc2419416a79b25fc24193cca55f200c7d457afaf5e48fa7d4c4f51f514f164c69a1725f962061209880b1070a9c81c947d2ce13ac64c28bfb23aa446ad2eccdb2c1e1c4cc1a565b93220a6cb2d59f5a16e67d473c561b902e521aaf2d43b2bc94566ac391c926564cc4b9f8cc513126c8cc188c0532ae6d2cb9e90c926724d049a391591b8a36c4ae9966b1a6e3484c7a953d2c366304c779002a12b50ec84a55d5b45260b2be9cd91266255fcb9e90c92fa65752816c397080a0c2c95555d59b22263c7c998192ba9396e7f4932d17ca3e82ccbd421332d520e96d8e752eb9650eca199069f5b2c547fb53ad930e263c9d6898b0d8a24c43f388cf22823eb4a4155cf92ae573aa2ac39f28a94ea63f9965eafa35f444c3575f931e24c4baf939b27513b064c388d71fda3b02d4dd3cf3535666eccd9010adc752a4b7a96e29d4b259cd6d5175868a0cfc8ba579992fa25fc4c3803907625e6412082fb1d49397672e8e5b1caa25f4044902cb07b3d1cc1e9300b2a3162446a89551f75427696d8f4721393d461238f50a30719c47688ed923053d4601c83b104325faabb9d91330cd614e65d9852b4b3077c01c9a58af3325fc4be82fb00720ec4bcc93d32ee5401e80395809fa717dc7e956f998265be46084f479cbe39747c959139d9e3b44b6952db9dae3b64b6956a39caa395c7c95007adea401a941c98b05ee465caa99282b3df264440c99eea507465c94196a2ab534fa44c692fd932217dc97e5b1d93222504d8e552d92fe151c498943b2a6a4252b71d6e32b314fa69f4818d131225f4a96897f0b125acc76d88d10ce2151c91c943b27d254d44c29afd012a3c6c4c589312b5226349bb914128da3cac81a898b1262151c9bb914128da261433892db32263d1c7a899510e924094d2e8eb0b2a345043388ecb34ba4382ad4c97f0ce216244688547287656a2a96d3e9031a54b44c4897d32a267544c55951930a1a14ab09951130e4f649f49535131a5f24c41937712921364a5b93c5312a5cdcc3b92af273e3b6c399863b2c4954b64c286852ac265444c388cf1312205c9f4953512fa13d4a9699931316685c1299b193386263440189492d6e61dacc9c9871262664cd0b93daaa5b65444c389672b9e261427a88170dea1a1446793d92a5a3b849e088ed131a1364cd687e533c9573e3f695cea96752cca1f530597ca4c12ca8c97d13124fa4ca8898b2ece25f44c493e932a2262c93e8985131a4a1c92d5767812a3c6aca8d53533660bec12089850d0a558401c881732a226344a499392ecd4276c1e9008a37f57a4a4253e9a7d246fc4be909d278626128dfc97f0ce2151c4688589287656a284ec97d213a4fa48df8989278626344a4868527b217a44c382410072205c17d95612ece122c9ab86d7012a69d2bb3d3c51262261cc3b98950d865d9cb89595189166544d7d990b1319427684e8eed1dd239fc4bf897d26fa42747768ee91cfe25fc775898d30fa6a029bed37d130942769f495a9213a2632ca8d84532a142768df874112fa427427a8967297225247eb92caa13b4df44c2587db0fa25f2ad4c97f0ce2151c46885892b524274b5951bfa37e262c9f48987201626228dfd1bf1dd23bb473f897d1fba4df44bf4fdda7d246fc4c6897d131626244c2898724fa4a1a73fc8d11cfd61bed14986eab072c54d91897d305a560a8dfd3e9237e25fc338854712fe23442c495a9246a427676d909d1fb946fe8df897d1316262404a8f1aa6fb6bd49be51bfa37e6b5c4be5ac3930e00e41838223358627bcbc551bf931a262c9f4898724b726144a493d90bd2259c40b897d00725584d7e880335c64e6c7b68f7d0daa496ca7483a107623b848df527d8536545a8dfd2332bda3d2cb964ee19dc25a2292dc97f09ea259c4be83072972077c92d938500d646fc93e80d935014fa64c693e9119e25f4d4897931dda3ba473f897f0916620cb9893c331a15e4e4be97931312675c9f4994f1dc2205c4678ee3117625547628ec322c223a44769a91355a4f0c4c295610bd2252434284d935c661dccf287313129620e24594b6b0af42e4a9856e5b0be023c78d594fb5225cc43628931102e233ca5b853f24a66044422884d10a2214c81a97e921c260cc2678749329d675e9f4979312ce6b6c770898d12ce233c40b86f51df652da9f4d3e9131225f44c59af51e354fa6bc993e91dda233c7748e7f12fe25f427a896735b6047c770952d11da205c37a93c1119e3bec4c4952f261a2634ceb96e530ae5cc43f687e51fae67e29f4c98b2f2626244be93e912fe6a3ccea53e993164fa44c499d512f94fa64c6979312ce6b6c77088170dea233c77d8989131625f4c2b946b2bda) (q (ReplayFast.packedGroup 6 0xb8c4b3903d262d4d3693e8817130e233c36288bb12aa4d32dbac2fb27b2263497e843b0d0a26349f49a7536ea1b5cb57534d930e190431d917726993ea64c293d92d66262c7d497450dea1f54b3c81df130e549401c809520295d164c6898b1f5257f497e829b2e893ea64c6898b25fa10ec04a898d2f464bf49f4898509b21a144c4829b05ee5acc78d972109ea3ea4cb39922a4fb205c46388e93069648e04492fd05360bdc4c293d90bd2205c78d992324fa259cc19898727825a044768ea5326e573c2cd95cd1f5657b4cfc87fb21e94eaea0293aab4c7468cd3159bfb37e3d9ac0bc3b1345e605ccc956b3931a5e8c4bf86710a8e23442c496b31f3e262440b99d512ce6a24752984f2d125ca4c9386fd3446261cb9882fb2ce64b144989094a58b25fc4688589258a19c43ee89670cda3cbc97e843b11da1f443ea946b102e151ca1d898b05364e44b3a9487227a24a4496949f133a68b4d4c9a092cf260449298f6d10ca51baceac98d25fa10eccea97a3102e26244bf85892d6623442a3898d25fa4fa48498931102e25fc4688589258a19c42a3943b25fa25544ae9b61130e632ccc68b972b0e4bf44ae9b61130e632c5928ff530e625fc46886710a8e1624a1d88171e3e54b4498881712fe234433885470b1217a484a552daade090468a91d736ce32c45fe952d2b7e37ec8e889311a7e5acc7cf8dcd20926cccc338be5212a2fbcb9c8c05309a5c746629b4b2e7a52b4ca493332672348469b966b1f2a5b94c17841125a16636cc696c122ba40d42678f6110fa5354d4999a11e6642ea849cfbb21263b7cd87881712fe234497e85890ce2151ca1d952d2b7e24c4b7290950be65cc481298f0b61f4574d87884d1cf24d5ab72d6e51e356d8640b897f11a24bf42c486710a8e50eca9695bf12624b14c979a9136c21b14a1f946d2e621ea42628f6110fa187c799917728165f6cad096e581265b9278fc9310a8e19c44c285e912923c7cd7197e8b3ab263497e843b131a4bf44c599d51311630eb5798c2a287481c2ec9142af472634bd1843725f95e8e4c692fd131a5e8c8cb94d1105e2624aeb897f25fe24c49ed88cf223e14fc964937706660cd481c93d32fa264e4cae57d1afa243ec9f957d19e366cc4ce197372fa14f6e8cb97a31312575c4bf92c927b64f2c74e97b4a9a30c8c4c885f729a16cd67cf9b34a32f263497e919713120f0c129898b05ee5e8c4179b5127b626349f48333066a0a6c97093d32e420bac97d946b06220c4c9bc811d288a5154896938f320251347d98f8b3342452428891a32116662c0d28f7d34ae527c46798c52d7a66fa9bcdb5113160bdc8cb898904a60a6c97d97a306660cd49e9898d2e424b849f483c3105e4f6c4bf86710a8e4de4ae7993711c268ec7e49731276e04d402692711f3e539c91d9a3521e648ac3ac917f282d4ede4bf912d276e3dc4346895f27a14ede4bf85470ce20ccc4c5882f225a4e3c7b880691f664edcbd78f8b2c4221ec43e99c8a6f36d444c697a306660cd49e9898b05ee0a6cb9093e9232e2624970897f0a8e19c441793db130e4de4896938f1ee201a47d98f8b33422344bd7887f11025af493a8f9f247668d477b875527363c2c8675417a82e3db2ce4d4d53341465ebd1898d06464bf297dc4f525f55e8e4c692fd27b64f0c4bf97a32bae2622bd1c98d25fa262c4bf93db2f46596c8cb898d28d6206449082f70a8e0a6c1ff92b733920d6497992e113115e8e4c582f72f4625fc338854736c223844c69a7b13165e8c4bf86710a8e6d8447093db34a25afc35d97312c3569ee4c89a7b33de248440c946b2a4e3dcc2c190652d264a0c958943b2bca214c87b84cf1312615c84057a3930e5e8cd238988af47261cbd1995f13115e8e4c692fd130e25fc2a393db13166944bd1829b0492234433882fb2d7e4f3c4c483c3356649a4aad9ad328764b14bf594c1354e5a1c1ce82892f7a0fe49cb921b0be617d4c9a99a902ea0e1440b99a71ef23daccc580f711de058ccd282752651486e4c5898727b669444bf85472c365e8e4c5829b05f65e8c90d9752b6a3263497e9b512c664f6c0ff8089287a0ccc19a99a3225a01c4c8c838b13120c54027968f23fd50f6a1e9b1d36a24bfc4988089131a3ca484b898927da233cb5f9a910a7e4ddcc9c96af31ba3eacce19af29e53094c4c4543db63a261ca1e89889e1b50ec7868f291ed96d46d8e897f2bae2622d8ec98d13164bf484bc29b212e26229edc98d27b610dc97e53dba7b626142f4898d363a6d444c482532bae25fc9e29a0526ee4abc4c395a92ac26344b9b89870d0a642cbe896af0fce4dd4d7a9b74b3871ea4262992b2fb61d24d9852af931a6574ad492aeb40b6c744c495d712fe4bfc9e29a050786094c4c6898527b66d444988089062a013cce1894933566624a1e898723fa570c46796bf28ba14fc8949895246e11fc81293eb09823b2aa1ed2c9348e0cd479a5b519322250cda85b1da7b626144c6898b1312094cce186852b526c74957943cb387094c17b9647338659ba9edc9850bd247545fd898d0882259c69f911912924f6c59293dd2ac21a14ae29ae323522eb4b6991c9176a4cac75f987336fa54a44b384412d6e2622a94c98b19fe4744a6893e91312331412995d712fe2e6468a94a5278a4bfcc7c8d8f3062) (ReplayFast.packedGroup 6 0x533419492e1198a33fcb9e90c92cb63734432885334ba498ab2dd6a9345a61a2a66c671326653327bccb971312603c8e18315164a674cae58b15131a133c3d48f79062642e446b9a912bae37342c486711a2a69c4adf99e526ee5acc4c794b734265cdc7b78481228e4c34662913f175a5ddc657940f2cb620bc1958329117e4e3c8b896812e666a8c17f840b2542533ccb2565bab0e47247fa9873265a4c2c8e393311fee3de43388da51bf6474469f8d91131e596cc998cff23ba2ff4ba890072afe439465c90c9267634846669341305e4cfc9539842a15f42bc7628f730be614ec41698112c724ee473c94fb246a65fcb699911175a3db47cf98f91efa1b5435f98f70e221c548f088beb1ef32bc9988cc5266a63dc19493d325c233fc8649339031a59cc9a09657289a5664ac494612e7963deb698dfb1a7e36444c7965b19fe43245f2933917de4d04ba898f7303542be46b85890ce252dc24090af26ee5cdcbbb92d6b01f67949e1898913e60954b59898f301e0cac81c95cb2bae57f4cc1824f27a63ee4cf2938f2cae51342c48cc5230a2eb44c695bf2dca33fc1208caf1b9a19c468a9a711bf6474469f8d91172e5004a76898d2b961ea4cf28989049e09549c796b3131e603c19590393546133c46b95d72bfa162441788bf249239e443292a10ffe14ec2f984c52b7e5ccc20589f32a620bfc97286712f92515c79392c2a9db53b4c0896391eda396c7be973f36465664cac956f28c24cc4abf973d2f5553b646b9a910b1219c4a5b96af090242bc7604f278c8a600a924c98d2b961ea4cf296b3131e26241278255271e56fcc07832b20725ccc207840b13e654c417f9aa32bae57f4cc193d31f72235c2c4882f117e5a04b2b944d230a0904d48867126ee52dcd098481234e4c3489f940f24923f04870876728ad603ecf293c31312572c4c699e5049e09549c788d7352219c49bb980f20723dcca5b8481346a568c095938ab01f572c33885892bfa26241209401172e561c8e4898d2b7e5acc4c799e5049e09549c791e72dca33fc65795d7330627cc9d488d73522373468a9a711bf65f249bb91d11a7e3644c9997bd35460fec5f2980f268a65fc99694572da63db436a86bf2e7e66bc5f793311e4e1ffc662933521924ce49a0981b1a4263d4b9e9af51f72469ca76963b22aa2ff488d4f27849e0904afe867125423e2c96b8f73299a4f4c793947ca54f5a8cc0c52d7b5221624a5b96af1d826bd4d985457931a572c9d497c911ae19c42c49a91301e65fc4c482412bfa4ddc26284cf28ae53343ff94b734261204282913f281e4b5c9538f63321d515e5cb958723922f949a2932d33ca5acc4c78989049e09549c795cb131a56fcb99840f35465b9467f8241195e27ccafe88d73522575c6e685890ce23454d388da51bf64ddc8e88d3f1b223de426284cf299a5aa466294b734263f04b9f8481261a1244cd78bef227e503c5d6933136464774ba8957f2e7a4324924968128ae60d466c884724c5500646b9400a4c763d46dd9262a4934924a67d4cf2c2a03dc0b981f124bd47762f491dcb4e36794d3893c312fd69c621d9a71130e572c4c695bf33ca5acc4c7898925ce5df404a96b3131e6794ae5898d2b7e69c44c3898925ce0a941538241078e0c7417d841134fa5c7c171818d23ce5c04b59898d2b9667944c795bf34e2261c4c4841104820becc6592e7031a42e43a481011f8208b413890dd2aba40e40f9998f1cee5b9ab80d7012d66263c1b698baa5cf090417d831d20824b9c0c89170b4e36794d3893c312fd69c621d898d2b9656fccf296b3131e26241e38411063a69c4b59898f063a2634adf965b27522624aeb88d70ce24ddcd488fab08225f243a482a52efa603ccbf918329be3dbc27886f92f4e4e3c81597ed2fbe216c4319834a9bf4ddc8748e79296d69c682097bd34e206440c9947d29be4f4ad38c98d2b9656fccf296b3131e26241e38411063a4104bde941b366206440c982f128fa470c1899a71288a537cb845a71863a69c4c99898d2b7e596c9d489892bae0f1c46b867126ee6a447d597c9301e65fccb0831d131a56fcbde83fb218e69c44c483c70ce24ddcd488fab02020db4a12834d272e3fe4bfa8f6f009a43a4a5b853b27725ba40ba925eb2c365847e0822f2fea3dbc87494b729f614ec73c94cd21a23c34d1a885710d21da49568705117d460e435886d21c1537e11794df069a5c029d4c8d70ce225549d458bb831a07ccabc98baa1bb1624338868509b24374b5487a70f46251c3129183206a5104a7a913f11962354a1c8fcb1e0567964c695cb012a10ec4c289890bd21364342939f12926344be4937733ca26144a498d109b21a1417d8241283669d417187490dae5abcc6c59e5930e6a44a5b97371f565abcbd398772b561b5435f87492c5e6cc43ff94ed33ca255433988d32cbd66fe17b94e3337d4bf665798f5198a5cf28bac22122e9572e4c495f313153ab675695caad675acc4c692fd27864f627c7cf8f309560f6c21983d31c56dd60779010b5f723bc2c988c0af4709e49c64fa9842e6b72c0bc039302d4f664c6898527b23ea49bb97a32bfa6becb9b898713120254dba57a3930a17a44c684d90d0a4e7c31d86412f465f249bb93d925fa642c93e89892d5e3eac21d93e9012a466c9a682fb0482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c95b95e700d255e2ae5c12b3362262caf4901321ce55e2a4dd49b2b9549be99e93592686646c937587f9f3e44fab5acd1d2ff667366c8933d26b24d04ce690d6a9c75f0c802575393160c1cba9598fb31e5212bf2c035051a49b27c7cd1d322660a27decff51f7a3e3a878d6b3131e262ccf290f12fca6bf44c250f1b3ca13d44c5899105365acc4c79a8f12ce261c9c890e7131243c421d985ea1e366c44c356e9a32a5f0a86bcd9921ad661e4c5806b05a642a29a4d34b269165fe4bf997f0a82661cb745785a68e513c9a7966b2eda5e12a18d1e92cd64014a1897c2a94f4c7c80250d79b22263c7f994bf26365f0c80290d71f574d2cae98e59a13e369272bd62d26363664a5f4e559a124c7c68e931b2c5a3714ca1cd991fe554f6c7a953d25b6650aae5da0f1ed95fe699e8d1d26824cac9a3966b269e5db47fe8dc52ff168f699c944f268259ac937d3472eda4d269a797859b8a4014bfcd31b263d450e4bf920722865fe2984d3091a6a5e127f8cd331fe14d7e9af8dc2ad0b5a149a457afad0a36caae9d5d326913fceae98db2a133348c69c533d9a424cf2995cd211a7147268e4932a9fd33fa4995532da3924cb2807cfe926594c9e993932ca69f37e49a753219bf24c8298fcdf9263d47a66fd934eac5737ec99057c39bf64c7a907d069241d47668ec8fa12b0e2ed4d9197c317de471cc26973d31ea348469b966b2ba636c4602971d19723334c218d091a3a34ccb158d991b5a371c8ca91e91fd24cb4998957f21924ce49a0934b21ae403c84c8e24a01f403c2228ff2addf5bbc4c156d184ee5b42ce1d9c313153b062c58ec0aceb59d44c85401a802261a8aed15d2f5d5d0eba18f68a1e743cc93755b9909656e2c81c7a33205604e7279812a2a7454c4c85a5982326962842d0851315536ea6d898aa9fb17bca7e5a31b462260ab91c3232e45683ed07897e9e2f0a9c78b4ec39d863b14d1e4fdf9c9a3f7ad13c31b344d40b6215902ca01b0a6480657e5afca2642932d265131d551e9859546a51b048494659b19c9266c2b53c4452d4d43968728988a6175cfc98559e5ad66263c4c699e5132217dc4b191452b96395472b8e59131241247d5897f03be529aa3ac98b1cfa5314a3a581792fe0904c0b55cbb3ca26444c695bf13160bdc4b185f7228a20a4d0896b3131e24fcb6795cb1bf22c5499191c9131243c4a529ac303be3eac5cc973f30e64cb4a718da52d6a32bcd7a81f32fae10fcbb08cc5175a61fccb49b231a2a4d94c188d011a7e5f4c8c58be5314d5ad64c582f7048200e41d882232d6a09acdba9386a9c72634cf2899112c617dc8a28829162a2624b59898f2b7e262c8789ac31f565114d63893f2d9e572c1e394e32a8251144c5898f023a0e6c96f831b354a442c0359553058e0b3c74096ab24ae66faaa0d7612a826bd497681652abd3eaeadf898b2ef66bd4ad050f1931267944c8898d2b7e262c17b89630bee45143af882921e23eacb59898f358e24fcb6797832b9634fc4bf8b9735ea5f5c21f977b086a10b4ad889872e8e5c941118d15164a67ec73e99b133ea263c1118671132217dcd6394e322624ecc7b391b92ca23dccd948edf22a567d66d299f51fde42dcb5759f59322258c414898d0bee45143af90f11f5656fc4c596b3131e261c11196d1324e4c8cb9f98732d66263c4c8898d2b7e258c41485f7127e5b3c4c38be5335e2fbc4c59ac7044639f4bc195c7196245143af90f11f5619c4d7a97d70392072c0f9891d34223404be48df933ea2eb4d9196b3131e606499191c92e7e61cc99686711b22263476284f131864e8c6628bfd2ea219f4be99ad51cbe68a4bab80f722b2399475a924ab3eb454c7b9853b33ea521413a979134e246f2b68c2732da246f2d38d4e935a5673e4c5882f27666b1c14e99faafa750acbe956e3adc6673aae5d9e51322258c2fb898d130a250c34284d925825e0c414914521e26344307875f1f56630aabec1fb009e022417b97492836095414e901d2af255f2cf2c43b33c9645ec0194d5322d6796cf295cb278625faae5c98d2d66263cae59a711b4a19c44c495d71b9a603c6589049130e0bec12098cb164a46a49d48749053633fccf2977d172e3fd49c782a5054e1624adf8dfb1a7e3314a179af5031a07cca4295792e3e69f4195938b26aa6aac8f381dd28d2550c7ed83bd276246f49698f90a85f5acc6c88d15131a47448eb9b67266a432499c9341285d4b4e1a785e524c150be68a898d23a236448699867285e574cb358d371a4263d4b9e92d317fa6444cab956d18094b4e2f4868509b22524ad592d32fbd4e3e3d484cf20a242e404a82e2a7532624c07898704825ddac07d9e52786603c46b898d2b966a444c485890ce267949bb96b327520a9c152938f1ee640e49e9804d2af253ca9c7c8d7131a6a443389377131e52dc7b784812cae4e3c7b39a352b4604ac9c553a9972e561c8e4980f2b964ea446b898d35222624aeb8dcd0b1219c468a9a712b7e37ecbe499e526ee474469f96b31b22263c8e18315164a3fd4c39932d215e2e5cac391c91312603c8e18315164a3fd4c39932d2172235c4c695cb2bae16243388d1534e23694adf8dfb33ca474469f96b31b22263cce984c5099e2c549858ff7238e3de47b9853b105a58e473c92352ea24cbcbbb8caf2afe) (ReplayFast.packedGroup 6 0x2dca4655efb17e57bccb885852a0d538eb1594e2b38f07cc21d8095338e4244b59812f20754fd60c681f31316577cb59812f2026439cc54523ba9ea510491d58bfb17e5a52ae5c2c92b9554963ac9524b2db541ccb65665930e24c440b966527ea5fcca5956b382560654aef565f8fd219dcb2f506191ae1bd483a54dd92fe151c40b943b1182649c33a867729b96c4e49188292daa6c4a878cd1d339967aecf598da9e4725fc8d6867520b648e2a4acd1d2929602e31e980ab02b64dc8d29814a92b58b486b581591c259f4c0a848134cd5ba66e28dc12c565ba2cffc2d125155ba6b749b58a02f59e4a1b5431a89e50c2ae5c22307fe6da41688f772b9554463ab89612a222624414893f13160ffc099812b025e405c80989872ea6439c1838223243241acb2b8f7528863aaccff9494b28b0b14165899aad3b54ecc21975d2d3a6512adad639025e04ac809898711ae1bd41ff93cf0436469cabc919d2bda3dc4b1b95b52c7568864bf87b736d21ec487f9a20a09b262c1118307209967fe37f96392c765fccaf684d733fe483a755c8d111ae539475555cb9fb65d6a8a1cd291a560b241689468b3bb25fcd6a99dd2286177cd1055e9931666c4af495cb1e45435e6c890d6b3cb679487890612d66263cd7e90f11312575cd0b897ea0c326444149060a97325fccbf88dd23596bf687899e5131a64e44c396b3131e6bf47a88039076252e417d93770e8202540ef93c334b262347b7927705ba5ed2d7ed4b921e267944c69939130e0bec9bb84f512ce5acc4c7897f35fa262482482412b7656fc9c89b670be659e4ca89a8929ca232cdbd98d321e267944c6897f26ee6d9c2f984f50e82200ccbb858912ce56ec9c894b91ef603dc87197991f163fb486758d39ed6634c9bb84f50e82200c2f999770fc65f24add897f0b1219c4c9c8987345a438c2a098031efe176495c9ac51f3e39ec9d881e334b5634e0f999b130d239dc07d9038b007600cc69899c9fdb59e481a876b1fda43a4ba150e3a6ee13d43a088030be665dcb3c8589345a5264bef8fed2e6243a4871876b2e856d9e87899e5131a64e44c39b671312475cb59898f05f625fc1208cc5266a259c27a95bb272256fcd7e8671172e52e49bb91d10e8236447f793a3012a10eccd88bad1a2a5fc48a8898921e267944c69939130e259c4bf99b12b7610ec27a93a3297207cc9c895bf04825acc4c79afd0e82622c0808411356240bcd3182db054a663c79e51519b4a4544b0e964319fe432499c93170dfa1bfcb3c8f73302240e4175944d3546595ca4297df043245b4a7d827129ca491a98bc7412fe2345433e8cc52f92561cc9c8cb1100613d44b38dcd23a24c5cca89a890fc62c54465944b2e7e6c8c8d68f653222433cacf850f28c22c94b9e958131ea52b4c0f5151a1e267944c68741131256ecc9c898712ce25fcbf884f5274619f4cd886710b1210eca5c81f327225f2412096b3131e4124d7e937722a21bf437f967921d23dccc08853b1cf2649c81c8f9735465f7ca7d94e511aa6dec8d68f6b219e6a7c97a5151a1e267944c687412fe2259c27a93a30cfa16240f995bb27225f24d7e867132725acc4c7931732a26a243f194e511966dec8d68f651ed6438c8678f7b01ee3e2cbef91511fda51dcd4f5799b5fa07cc8c354b9a1e267944c69939130e13d44b396b3131e2614d7e94b912fe077c7a897991311590e17d83ff053601acb219254b03f3424a278d1d2686607a878c98b33ca2634add90f112fe5acc4c7829b31a26b8c195832905ee4f4cafd58d1b3ca2634b59898f131656ecd7190f112fe262414d98d121e204644bf58d1a2ea262c1ff944533f6595a8bad17512fd607e9a39925303d6b8e878897f131a6794add93c335c556ee4c885f72b75395ed358e56b5c726244c29ae321e225fccf285e92d66263c4c69a172b756b8ecf289850d0a263427a898909b264a44a485e925826b8cc68989321e225fc4c596b3131e6b0c4b39b0b2b760a6c756971933ca43c44bf898b2d66263c4c285e9131a259cd8595bb05363ab472e99e512ce13d44c294b9131a17a4add898b2d66263cd8590f11fa625fc4c49ac30dea624c9c28f6b345e1d64af55719ae324434d7a82f72bf544364c686d521e225fccf284f512ce077ca5c8fd30dea136440189492d66263c9c28f6b21e64ef4077968100723e7c8869a851e9e635c3ac972cb45f259c4c79a2f29d23eec2c9859b21d2259c4bf898f345e53a44618efb2d025d0c7479a18abd743c44bf96b3131e68bc1d380ef13160a6cc3d8089288a0bdc1ff804f131a25242f499e51ee257ac26b920f22e643ccaa99567256e3d9c1e4958f069603cc75d4ead9316263c1108eacabf757ec4c54fd3b3ca13d44bf96b3131e077ca5c94a2abf701acafd9566a1e36794b59898f131a43c42fb8fd3105e5c8cb7e9a8f06520cac4c3921913113f4e7e9898921e26794098898d13165acc4c7984f127e13d42fb89650ce2162441495bb35fa6b1421d922927222614a84912527ce535c8fa831128d13f4e4c690f1127e17dccf289650eae20a448b97c90b123f4cc9391b31f022474b59898f13166a3c4c3822335fa261427a95bb27222624d628803309e48a478b843b355e535ca8495c7074a0c4ccec98bb288640a290cd9b11316404c90c55e79316)) (q (ReplayFast.packedGroup 6 0x212c44087d920fd3d6e0c6843d12fe3e74af98a3d31624b940f1901312b6254c4b0898d100613644a496391c96263c9fd854711a259f4a2d8f5b12fe235cb1c84d9087a0634c58901312c2151cc9b98152876541c7b887590bda4dfc907939b05ee636c8ae4f5ba8763e7ccf1884b10fa4e6ca6190eb1eb6426caf687d70cfe3b6c28e59e3930e0c1c4c7923f24664574cf1949f279e01a474f9a5b2489392ec549733034e3eca758c97f1312262caf98a3d12a626344c284d9129258e47588e491ede392c09799b12bda261cce590cf35d6235ca838f692d865fcc17b920f1f363db42419aff279a2622d7fc98f07fe0a6cad64eb192fe2614b1c898d129213644c499e5131657cc51e843d1d62261cd7f898b1d62261c183897f130a58e44c689492bd236944c499e52be628f409881330256275c8099af9042e08fcaad938d130e08fc4c58307042e556c6808cb11ffe309c5cb9587087a2f949a29b7d309a55fc8648dcd23ae26344bf95f3147a254c4b08d152232205c2a388d12f2a4b94662973d31ea4cf4ced8987047e262c10b95f30fb254d44c6898512921364d7490cf288621941eb95372d8e4a243d891d2b3b76d7ca1d9a1f289e676c6c79343268e47a480297c326363714bb699251a3a545c6848b25295a3fd48db9906a71b263c8428329357661449425af993166794095901313ae04cc0988eb1130e0c1c4c68985129213644bf89892be628f44ad8953087a467490c957925ba62c4daf898f00d2516c972958b0a8e2344bca915d1de6212c9cd884d21d66be4a9b5affb5fe263c40b97532a6a06540cb919d1f36404c8358f75042e5c3c8d2996d271a58640e894072d2a61dc3079a4eb41f683c2f28a19247956b64c384d9100656b4854873b1df23bbc7ac87b723a61472b87c98d2a4a65acb8783d728854e364c38195032e41ac4c5919d042e404c4bf898f11a2151caf9943b0fb2263426c9ae9219e510cdb483d725115d4e46889852c72263426c880333ca4b74aef95f103f6566c3ac87552bda469476e967cb3b70ffc19499daa50b08fc4c582171eea0c1c4c684d9250a5d4c1949069288654949c690eab5f319fc84d4eb192fe2614b1c898d129213644c499e5131657cc51e880311ae3ac44c783ff35f225fc4c28eb1131e04cc09589d71316404cd9d898b0256404c1ff843d131257cc4c687d90f9a6ba4ada8fc133f655e4b2b98feb5f36bfcd7c8f7505420ca410d950733b654d495b91a303f65a54acd94f134ca57b43e48f48a56f26344c284d912923e6c944898b2be625fcb1c950711ae28f44ad8953256e1d64af687c9234a66547609a21261a63f295bd28912fe235c4ad8953131a262c86782f734424adc90791a4b5f32614b1c898d129213644c499e52be628f44b0843d10064674aef99bb2be207ec2ab959b0eaa57b43e487d71d826be443287592c22469442e9a612e5163f6a9990eb347e217443288beab3726344c284d91006566ad7fc98b07fe2614b1c898d129213644c495f3147a0c1c1119aff1eea0a84194823f250a676ca21953532d643ac7cd91a527196bfe4c583ff131a261426c843d13126794af98803233a4864aef95f1065607ecced829f2b354e36cb690f6ab37672ca839ab4b677262c1ff897f11ae26344c2894909b22624cf295f312b6254c183921904464a14194823f2886676c87595351f366882758c989131657cc21e9b031ca2394c9e6898b13126794af9843d360625fc2a388172232235c4c695e91b4a2e5c51e895b12a6258461381310266275c6e6979525ca677458a8be51a2a3404ac393452e7e66bc5f78eb1198a641c872944f36765a0c864933d13160a847298e51131a26144a484d923aa2fec21e82f70fb2093cd929ae9219e2c947e0884b10ca54dc33f99d92b3632bc65c8ccd213a342468e99251f2a4d1c8f490052f864c6c6e2976d271a363aafcd44332d54f36af9897f130a58e44c699372a0e151c46b894909b210f440187d9364a6bacd5a95f1280e54d4b0c98151f364dfc7b693cd2bf2564ad5ac98d130a2524d5a9536a71b595c9c6559b93160a8410b92852b364a22af4c97f131267944c595f3147a258421e95e903e60634b8184111f3a6bfc84896b3105e0c740979013131e63f48b2854711a2213c91f55e9abd225fad81c97f0a8e2634c9b88d7130a2524cf2919d25ba60547b887590bda55e4af795deabd326344c2894909b210f44c499e5131657cc14d82f70fb26ba442f886d10aa54dc8d196b32bd226144c6894909b22624af987d935d221b4a9b867f10aa217cce587cd078e28f44ad895312c210f446b9b031ede0134cd882552ce65fcccb28f9f2d8e6602d81c29b3606263c9198547279e4ac47fc919d31f957a64c395e9237e263c034854711a24572cc0d98123bd474e33f8691133954ae4c788212a553d064bf88d732fe254c7c35489a34626344c284d92d525264c5f948928463d02753c3111d4d57be0fd91a312fe26344c284d9100657bac77d8ef1f065d2a84ed53b30864274bae52f192fe261c46b898b12464bc4cf28095087613642f793f732de474ca0084832bfa41bc37986f9282a470ca7d85e31dee177c85c94db235a1a4428953d592fe0bec4c388d7131624c4ce185470d8a4f548ed943b234e13043d293df22825884bfe5971ac8e) (q (ReplayFast.packedGroup 6 0x3c64ae5579593166794882818d03e625fc75889892be61bd446b95250876577aad3c43b2b4e25fc4688547102e6794882818d2e0607cc758898d1312262caf988032d66577c099812f2f2a5494d6d90132bfa261c18394dd343a2624cf2898b2be63ac4882818d03e6577c4bf88d10faa5492d0eda1d1f16133c9a99579042e556c935898b35b6261c183897f11a2151c4c6985110fe588404a9b5ea4d749ac4c38307042e556c4bf86d510ca212c82b923f22ba182c035943b35a63db47bd979aa4d74a7cd16884924d568764c59adb130e0c1c4bf88d1102e263440190cf343a48cc9e7955b30a168764249a1ca9bb262c0999adb130e0c1c4bf88d12a4a57f440b96892f2a2634b3c95ed1ee21354abc90cf042e556cc288849109665aac28c97f11a2151c40b898b247e457489e806b25120b34c2894dcab4f44144bf88d10876205ccf2818d2e0607cc7588989131657cc4c695df02665494d6d96890dfa261cad393f4a9bb25fc46887b70f62537487b55a7adaa569aa88d10512fe54444c499e5131657cc4bf96393396541c4c6894909b244140c697031d62205c46894fd202e3dc43ac85ed32d6483c21d854733ca0634b8181f32d66577c099812f2f2a6b6cc6d9013109657e2a88c98f087667940c6970303e626244c595f3131a5accaef812f2a22404cc6d808d1c9557e64c3830722b9441621d9104b39726343aa99caaa27262c11199b12be604aca899013243257f4b3c83292bf1441604a9104b1730ffcc5c5105b3ca26248828987336225fc4c29639131657cc4c69937220a261c4bf89852c7226344a484d91d622624cf2898b2be6205c2a388d12ea623442a38817131266c44c29639131a252426c8eb1131657cca9a8195032e46747cd906b20263dd410b970f2cf24694cb694372a264a14bdf912d071e4e6ca21940721d65864db496ef227a4a22ba9d2dd2ea6586409881332a265a24a1d86fd2cf257b4a8397f326fe6bacad95937931e0ffcc9b9b192bbe57c40fd959b0eae584487398b8b633262c1ff8989336257cc4c6813102565444809921906524842c9bc98b04462614b1c898d12921364af99535032a065c8ce8f9b202641ac7ba92852e1e59e2882c43b012a67947588989131657cc37a897f11ae54944c29639131a44147588989131657cc37a897f11ae5494ba9898d130a13644a495351f3667940cb819512fe235c4c4898b2be61bd4b1c8eb11006205cc9b95132a0e6c644c58eb1131a2624af986f512fe2614b1c99372a0e0a6c46b88172a2654bc2a3953512921364c4983ff36063dbc02699ad34ce57b4879936f241e6504af78e67330e5724ce05b0393160ffc758898d131257cc40186f512fe2614b1c99370536235c40b951309b22524a9a8f9b032e0654b2b9b0304364a248b99437302a4694cb69203280e61dcdb494431e863f1ad8cdb192182205c4bf88d7363257cc40186f52c7264dca83829b2fee151c26c9619302a1d649bf920f05ee61d47b6915d364a48ec43d887d23a54306a46940729e261da882c98f07fe4414aef95f103f6566c3ac87570eaa5844af691a5218258dcb44510593160ffc46b89892be61bd44c29639131a252426c8eb12a6a3e6c8828f6f336257b4ce582f735d66504a83963b2d860a6ccd6920f1eda1fb424195aca20b065c0ca898b07fe235caf986f52c7226344a484d92cae46748098f7504364a248b991a532da3eecdb49203288643aaa92c13102663eea8b9d1732a493ac64c4898b087a3ac4882898735860254aa7c98f102e0c1ccf28989336226340ef954f130a252426c8119220e57cc40191a1280e467ca9a95371eea085c2ae950735ba3d2ea78939b931e26344c2894909b24e84c3b939b0daa48cc7a590eaa20b3ac48828eb11312262caf98a3d12b6254c4678095273d44164c7809513160ffc4c699e5087a077caa789851292136408c9107131257cc40191a1220a501ca9a95372d2a1574acd96110fae57b4a788f6f2842467c36a821b21d61ecc944539f931a64dccf2843d03be553c4c2894909b2046488388032342501ca9a9537273e157495a95072b3653c43e495ed28423b74360872e9d63025475852859316086c83592852e1e4692758c97f131267944c595f3147a258421e898d10063ac40f9818d2e063e7484893e12d664b74daf812f2026078cc5899e333ca26244c58eb1031a5c0c21e909127c207ccb5992dd12fe6d7c0978f5b1f3a57cc51e98b125ca2e5cac38be5268a078c8098dcd2bd236944ad895312c2340468a898d184e235ccee88bf198a23bc5d698bd33ca0634b818cc503e62634cee8bfd172e561c21e8be5268a37344bf9b5f1a02345461391190a8e50ecb9f9b23367a2fbccd7975134626d2c87290c9267a513c73a99e503e610f44bf818d36be151ca1d92dd2cfa262c4c689892be6200c9fa871b32f648cc3ec95b89ceb32bc65c8ccd1cea6794848812f131607ccb599013031a59d273acd8f36324d0caed934723d24014be1931b1b8a5db4c928d1d1a1254ecc21975d1e8e39d2c5ec98f1b220ffcc5498bd27ea67acb99973f195e2c94207840b367a66bcc7c9631309a68c499a90e51972432499e944f199a4d0cc218d091a3a6494bb6934b23d24014cfd97c323c657dacf1c98727ea263c9fd854711a250ecd6999e31092) (ReplayFast.packedGroup 6 0x520c4c6910512fe261415482a5054e55e44c4843b325e67346e69abf04a60f0c04a930311ae252426c98932a6a06548ce9883009a3e7c879940f33ca2624cb89535078626344c28949220a13649b4898509b22524a9a8f9b037e02dcd1f9a752a6644a4cb25369a80e61dca119369217242faa07d40f116e5034a039a0f30ed4deeaef99bb2be24deca2481fd1f2e155caff8b251e2a3f54c828d911fea17b49a08bef30ee2c54c8399132dea4bf465c91c51f86513cc768d0b2cd63474ae9962d1b325ebca5f9362a81b54d44c29619037e526cd1f9532b39b34fc4c6910523a23454a41897f130a58e4154829b19fe2e5cac399e517ca4d14dbe91d517f6624c5d68fe9184e61349979b4b21924ce415282a72af2025421d930311ae64bc662894909b22624ce68d3f131a25fc4c2963905520a6c67f82a508764c0c5cb8cc531262eb44a484d917f6474468a8c272a6a66cc1f3941f233a3e6c6578f6f320a6374260940d162a5cfcd399b6f1972513c666966b1f2a5f1c04a843b130a58e446b881712621b142a38f0f2ca62114d3a940710a654dabe3d0d72c5a347468498432f8e644c592850b2db96736aef99bb2be24deca7c8f970aae2c94c828ff517de641c872944f2cd66734abc8095087626344a484d905f60904a4282e32d4242e4ad1923b294167366578cb9199a57fc7ea85ed2d2a61dc58a863b2dea42747e18d091a3a6734c04892312b22544a6d94b9256a22c4a084fd592fe235cd4898dd234a3dbc24092351faa40e2affc97f11ae6a4440b8547338657fca1f91a52875520e4bf89852c72235c4c69105352264bc4c49483026210e4d5f99fd10061d04bf887e7308a1bd4a83962f31ba4694cca8fc1012a5ab476d8ec12b366904a0359fdb3ca520c0988989220a25fcc978439357e0c8c46b898d130a252426c95f333fa025412993e305c26cc4b8f91c327ce42e4189954d1fb23e6c8299489032e0654882962f1f8204c44c4897f325e10e4d5f963911ae2634d48894909b2586405b96732cda4f3c8d398dd204a599c260945f224622cc45488b7125e63accbf5489abbe6d3c908948911666022829c98d130a58bc36a81312c72235c4a484d920a6501cb4a953730ee508ca7a863b10ca214c24194112566504c45996671f0e487c8d6548392fe2614b1c88d7131a4414d48894909b2520c98988030e82611437a9051234a3eec83a809532da254c4ad96dd32fe5c547cd5313a90637344c6910535222e5cac3897f325e26148ea8bfb31262eb47f48cc5129213648e889891a2a67946138d3f2be610ec04a8cff28366cc49f18be505f60bfc1789345195e6df499b984d2afe432499c931313126794af98cff130a47545fd898d31262eb47f48c27012a10eca0d82fb195e4cdc5cb958717ca4d14dbe984d2afe4324d988d3f290637344bf963911ae252426c910523a23454a9a941f363e3e6cbdc91c31ede3934b398b252172637481280b7015e3fd4b3397a51e1e61b459c8b1534e647ecb6992fd29124c147e18cb9289e3cecc768d0b2cd643c2989d5df33764deca7c92dd03fa155cb328b2501623c546c88ff516722c549a08bef2012641cbae9b6f197263b4a278d092cd63474ae9962d21ae3664cb797af297e644cb7a931326315c56a9a937aa90737344bf89852c72235c4c691053522252426c99e50266520c3a098450dea418486798dd332a65b481a80951db63e6cd20953525b9520ecf2812f13ae04cc4c6910535222e5cac3897f130a47545fd9893175a3fa466291d1131234546138d3f2be610ec04a8cff28366cc45f282fb268a32bcdbe9337309a55fc8649339363e6d7c978973f36462fbcc839b6f1972513c666966b1f2a599486b962d1a3a3424c2198ed1e8e520ab32d6392cca57fcb9b5b1f931a474468a95f319fe26148ea8bfb31262eb47f48c27012a10eca0d82fb195e4cdc5cb9587268a6df4c26957f21924ce4662973d366234fc4bf963911ae64bc4a484d92a6a065c8ce9b1f315e507c7cd9657164a42e4d5d8ff531f258bcd39953d0daa510c65c944f28e64f3cb35982d234e3e54bae98dd204a63b42608f0f1a125c54a4a5105a20a4f0ccf2910502323d2cbd19105130e262cc6689e1012a553a7a5d9e5220a0464bd198cd131e2624cf2898b2be6205c4679105220e263408c81df130a13644a499cb253654d44f08f4b234651e29c2cdc523293d2e4c6898509b2200c7a558cd93160a6c88293c333ca441408c98cd2f454a6e4c284f92a0e501c2ae9536af4710ecc2a58cda20a2634c498989130a252426c898b05ee67940cb89e10232262c04a941f288a64b4a8498cd2cae5e8ac66d9e5032e27844c583ff02320254a0f9445325a5424b2b821b319a4a6c13d8e7d270a43ca882c98b131267944bf910503e60634a8895a7131e0ffcbca898733620c1c1118eb129ca5f9487382a10546404cabc998f2cae5acc07d83db1cee5d6c808928b27ea49b2873c98b131e088c18383ff21ce421494496572eb53ac621d8eb0afcb5f944c353f5815202cc8294eb19316569c4c79795130e088c18399e5131266c41ff9105031a5c0c0f9897f1d622634af988032d66577c9fa98b1202648640998757127e439c84292891eea08fc194992711825a24a899381288623b4b6a8ec9081e40a4a3395a50f62)))) (q (q (ReplayFast.packedGroup 6 0x52847bd9043209248e4a729b7b1ed65134c2e9578ad8325fcd16893f3546452c967898f227a20bc2a388d12d813c8e0db999ab5df59e4cb65985877a05c4cc25a71930e090417d8f7b20864044b7393b134e26deacaac11912fe04cccaa957930ba263cd0d854735dd48e64bf85411f7648e44a9895b0bb63c8ac22c98d0e82200c26c894933966114d749b652c7254dca8396dd2086602cb9986270816696cc94899b077a6592993c43b131a4414a418987130a6794993910703be04644a484d9328266cc40187413396528494d94f1234651e2cd9d9b330a94c9e21d932712fe26344c2894909b24414af988030e82672cc2299412a6e5282af9d327172e561c4bf9483130e32c47ff898923ae44144c28cc5266a2634c498bad129213648ea8bfb33ca474468a8c271a7e57ccc6599b3012a0bec1208cff164a66ec5f2941b05c669d48648ff50aae214c4369345335e2fbc15490b90daa4ce4a5099051b763694c2699072dea52b4db78b151a12513c9888d1d2cd658b47ca968530c6366c6e296eb263247646e69abf1b1d54deb1c9679234a65b2ca0c9850aae3e6ca9a99baa64f2624a41898733624414095932712fe2614b1c8133131a252426c88030e82672cc2299412cf21e9c3d1996d2dba155c2a095370cfe1a44a1c952512a64a04791532788764c9a940c8850bb64a02993c09520720beca0d5483b3ca520c0f9818d0876577c08c99e5220a520c0f9818d2e0604cc993897f20c2235c37a952512b659945fe8961131a1d04bf88803025e04ac5cb9587325e6a446e691d11a2a309c04a903927c24b74daf8be535465ccc0f18f41268a567c208840f0816599c86790e11b4a58c46628f8b0daa5ee4762882d350653eca1f88ef21a6576c6c8973f175a6c14d9e9b23309a4cd4d18982d323e5d74ca4953b26724ccca279343268e47a480297c326363714bb699251a3a342467f935331715ee637a898d0e82200c46b9a9131ba65b42409a41294159964c6874112fe2524ca08f41012a6d7a993d9e5025e04ac0998b972b0e520c0c6970312fe4414c978dcd03e626348e889891a2a309c69f95f3338e10ec04a903919fe32bca0d93e125ba2f9417f80b501624d149938b39162a4cdcb9f99af309a55fc86493392cca5ee45928ff734626dbc65c92eb1f16658cb22947d2cae470ca6b83132c624f54b2697871a12610c6628ccca7ab263488291d11a2a2624cf295f319fe309c5f28b972b0e4d14a41818d0876025496e812f025640e4a0d8b152e7e66bcc2699c7195e04ccb32897f01622ce405a97b9164a3fdcd189b6f289e4c9c99b957f21924ce469f966b1f2a07cc9758f8b32c6369417f93e1325e0bc4b22947d23860c4c78a934709aa2ff4daf9b312e0637349ea8d912eda371498d94e310523b24b9b94011e214baecf29483338e32bc099812f025640e4b32897f172e063421d809525ba2624a0d8b152e7e309c0588b39016a5ee45928ff7346232e4af98cff17ca561c9a299af309a6dbc4c6910523a2345499393372afe432499c82ff27c234fcc9797031b9a4bacb2697330822103c20597872c6264f2975d9e51312520c095812f2072063421d809525ba506c05a97b9164a04ccb328b1501622ce40f9897f36be6cc4ce38caf2be634fcb8191051a2a26349ea8ec933ca04cc097812b20725994a41818d0876025496e898928362c540588b39016a2634882897f325e6a8cd9899c72be634fcb8188d71b9a4bac728824f065265548e190b92d52510c9e791a722461304c6e52eb97fa26348e88d1519fe32bccf28c27172e561c5f29345264e4cdcb9f99af309a55fc864933912fe07cc04a9b5f25ba04bc09988d7366e3dc4975973731ba2c94a0084811e923fdc80495db348268c4bae90d132de6dbca9d913d2402633ac9eccc532795ee621d97b9323251f2764ccc503e625fc0c69b5f0266235c29d92351d926a4476294fb105a474467f8c27172e561c5f29345264e4cdcb9f99af309a55fc86493391b224d045fe8dcd1fee4024d189b6f1972513c666966b1e221c1cb0798e530865be4a338d092eba5b54b5a4f1197ca2e5c80481f312fe0634daf8cff0266235c6e691d1184e549445f88ef175a3c44a9d8d091a3a58b486b890927ee65bab32c98d220a474468a898933ca57cc67f9483338e32bc6138b972b0e2f949a29327266e063421d809528365cfccd7984d2afe432499c82f105fe07cc4bf9b5f27c26cc469f992f2e066a446e6966525e233146c897332e7a4d04208840f0816369478a9631268e63d4a185483b3ca520c08c8989328e26348829a9133ca520c0ef8119220e26144a484d910061d0494d9ab508763fa2ca3d94708765114152992cb28f6794a4181df0232441c4c68985129213648828989328e10ec04a9855288a64b4d9894072a6a507cc5790b92c5e1b54c3b944128464a449e786c531653fa68d19478a90725fc4c68985129213648829a912c72520c154843b054a0a9cabc8fe91006611437a950731ba4694bd38f6f2dba46742ab99ba9fd3263488291d11a2a520c4bf89852c720aa414d8cff172e561ccf28be5268a6df48ea8bfb31262eb47f48c27309a4cbcda590c92672025415282a72af24f8c21d9303325e33144a484d9131234fcce68dcd07860c8c129999f357e5c7c1cb8caf26f6) (ReplayFast.packedGroup 6 0x4040f9897f11ae0254cf3947d1ece59c4a708f9f0afe172c905518983ba4622c5fc3c7012a25fc0f981012e16435491d98bf33ce51ecb0c947d0afe172cc3f9670a4770624b8558bfa9c262daa14d4851311394e4b087572d9539367268e53048e50a2a77c98d09b226442f789432d2a468ca7798bf0c22183c91d5885b10a5fe2cccd3cf0446263c2a389213331447e098897f264e26444c6911f12461d14b62898f0a8e2344a959841131261144c3824105f64c9c4c8911f12465b144bf898f11a2207c2a38f4d247e26343a29a4335e254d478658419322207c4b090633082405a786c095264e26344c887451246275c099897f088a55641719b5f1e1a42e4b10890529315b16993898d1f764c9c4c88829264e2644c228987359a26248eb8cc5266a412412082fb33ca025469f898d223e59844c291d10e8a248c68a8cb10262373409789d7025604cc5cb958712fe309cd21893f35e254d4bb79559316e6d14d3e93e136be0b8cb8f81e319fe2c9485c8f1521923fd499c9911364e6134b9e98f5289e59ac7ca96c5130a04041e394251d3650941e38369081a550c4cd8fdb24c23e9274dce9b230d5b166d293492eda618c6c8962d0a8e234468e943b1a12619cb62526182a24982af3d005295a395288fc98d223e4c9c7ddc9910eae25844149af0a23f61144c3898b1a0234544c6932713226b3465899e502623734097812b02662e5cac3897f184e34fc04a901d1312475cc4098b7062a11145928ff5223e2e5cac38989308a261ccf28095131604ac097901d31020c545928ff530e662dc21681c3038a11141888313217209048eb8d3f060e340468a898d264e2644d668cb1026237344eb813312fe309c824822317ca66bc5f7984d2afe43247dd8829127e6bc479f8cc52e7a63d4af39791227a100cd859ac70bf66c9cb6a8f051dc639b44c3898b044641241208d011fbe6aec9ca8da52f9a09c4b8e91bd295a0d4c1a48d091b2236e4bfc4e6daaf201a4736944d2aa63e2cc0c85190a2248f44c3897f11a20d4cd2691bd05164eea91ecd91247a261c4c58223209210b412091311e625394dbd91bd21065b9c145954333363a449264f319e621114c93898d118241dc476886725c64a8434d87b70f6267647f2904b245e262c4be8987060e1fda91ecda52ff23424a56971d20fa4172bc8d845130e262c1118133088a4c9c4c888292da20904095812f203a0c1c4eb897f28ea67ec755957920ee6aec9ca96e704e209ec07b979124be3e7c74881731d2e48f42a39264abcf4c9c4c8898d127e20a44c3898b04460c1c6808d1533ca04c46e68c27130a641c8bd9b0b295a3644af38e7d1a123694c0c97f89f774c9c4c889871316088c095812f012a62dc21681c5088a4074c40831304820c1c4c689d7026604c44148fbb2eb25b44b5294e51d560a2c13a827111de100cd85968d22da2614abc944d3289447e4c78d8f0a8e248440f88d134be447c91f8f4d25f223042f785ff0bf63cdcd298cc5130a64447b49335309a3b9c864973d162a16c479598f5175a6414d939915295a342488c97f8a0bb619482e5945a02203dc0b7925eb08b6114ca25805aa0e6012c22c13302624c9c4c8896112fe235c37a8fbaa9df53bc4c859c7a63e3ff2ca2d9450de64c9c4c886f92daa2634ce389230e8a24fca3259c7a64e2644afe809512fe04bc095898b2ef650a2ca2c97f264e2644bbd8989131a4c9c4c899450e8a248c4bf88d7026604c48518095025e275c09598b7357220a4d4888ed11d2690c4a896d52a6a671c2409b5f25bb55943069234b28b25fc9938991012a04bc095898b203a0bdc4c4977b2835589e5df8bc12c4e56640ba9944b38f25fc3d187a7209665fa983da9d260d520e1fd92aaacbf254cb2f5941930a13644a49940afd3151c46897e8b2f3200c3a09978b46f2344d1b514b884e0ff48a54f0dac32077c78651059f963db2b59cdcd26354c9e21d99e5264e06340f995df023225fc09996b3220a2634a418987338e1d04bf88803131266c404a82fb048240e49f092dd36be0bac0f1831306226114b6096a91eea1bf482a9b3732163e2ca26927f131e02cc9d89a5b2a8640440db924ead535aa44c49483130e0bec12099e5012a66c499381f32d6640e4175831106260634aef811912fe6d7c9f08133220a2634ce387412fe2410c2a09a71289a55e4caa9657043209c4a6b905cad5326248829483130e4c9ccf2818d338e07ccaef811912fe0904cd896b3207202549f09b5f25ba078c17d82eb06260c44c228133131a1d0440196a929423e2c26a9aef1d8a53ec46894e5131e6dec947944d24fe5b9c059905f1e464ec2947d9e5264e06340f995df023225fc468898f29ca520c4c382fb1312090404a99b12d6640e41759b5f220a2634ce387412fe255e4caa8219251d5aa64c49483130e0bec12099e5012a66c499381f32d6640e417583110626063496e81e32bbe04644bf9b5f27c204cc882898d338e1d04bf88803219e5aa43d387a31f8265547b8944d2e063b1429d9a7129423ddca1d88d129ca263cdbd8f6b330a25fca1d88d1131e23544c3896112b65ccc87f9a5b348a4ae2cc2db132e66102cd2d998513355c0e882898d33ca520c4c39327338e200cb548fc10e82433c4c48241012a04644bf8133031a5c0ccd8967932da)) (q (ReplayFast.packedGroup 6 0x4d12bb4d769130d447ecf2897f223e50a44c793271322207c46889210a8e48fccc89047130a0254d5091af2a6a17fcab893712e9e4f2442496cb1e72393cb6a53c9ad4a41cc79b91a4a35f264440f921313196a8688f9429131e4c9c4c8892133ca025422293711312263449f97d728c9411e9938991103e24849878941208e6a84d1c898b088a0254ad089889c9f4694a1b8edf2cf95a9621f84452d49394e7298990a8534c9c4c8882928514c1e49e8f88b0a7345499e898d2ff24d04684934730a64d3c7fe931f26363714bb6966b289e56666948d2b2c3e0b343d99599260d50a6cf28095131a447c4bf9327132250a47248e4f1ca246bc9e491af285239447278e49131a447c4bf932713226794b1d977b2c814f264c382fb2b2e26140f9818b2c82075c21a81dd1f766bc43a29693131601a4ccc93c934fe554c8e784031d5e3af47ed96551311565e4c885ef2cc2250c90996cf131601a4acb51afa85239447278e4933ca02544c6911f264e264422289612c822614b30898b316e2622d60dac126915e169a090e52f0950a6cf28095131a447c4bf932713223eec49f9429264e26444c68fbb33ca025488f844526e2690c4c591af247639345cb958733ca025488f91af17ca4d149938991088a43540ee81e324765c2c4c693713486262c17b8d011f7634fc49f8d1512fe309c46b8989198a506cad0947d2d2e62dc14c922305c65c7c59290ef336259c402698bf227a248485c83131e2a3fd465780ad016636946c89b3d335e2c5459c984d1fee551cda593bf2192439465c933d199a4d04a5d81f31a02262c9938991131a24fc68a8b9712fe0674a6184d90daa41447d394732ba215fc2af947f28661a3cd7355d1a64e67946138bad2ba23edcc1e8dcd077a34249a49143314952ee5fe94bb1a124274bb99842a9774d1c68e90992cd65db46e293492642373480293e7263e450ca5d4e4d930e3934a428988a8535b2c3a296930ebe1d744c591a505ee58ec0f9898928365dec21a842d130e66649e499b131025b44a1483112092261c21a9327132224fcb65874513160bdcb498095201a6aec138827b237a53941d290771d1a3dac0358e7d357a6b1ca34953ea85350a4a3d97b703ae4e2cb0c81dd2b4641349d891bd29ca6b4ab1dc991127e5b2c3a2898b05ee1d743af91a52d263eec04a89850bde58e4d85963b2426246448e8989283610fcbbd9927130e666412095c72ee2620475590b9117641cc26c8f051dc623b47cd95931f965354db48f6d0daa5cbac52cd1d2eda513cc9251af931a4c9ccf28095223e264422293713486262c17b8d011f7625fc4c28989198a506cad08299261e44f449091af264e26444c2898d1f76262ccf28445012a2624ad0930f124236446628d01223e4dc44a8895912fe235cc528caf205a2e5cac38bfb130a47548e499e5184e4c9c4c88445131233144bf88d7314a32bc99b898d1f760254ad0930f1242364489e82f728360a6488f93711a7e345484f957d164a4f74ca08ff5175a61ccdbe984d36964324cb280fd17ca2fbcc8390e519724cf466693412d3a342468e90992cd6574c7f98985131a13649ee83c712fe235c4c88445127e3eec45a825305c642e4a7792251e8a07448da886d2c3254cca4d4ff39b9a4d3c802931f263637147f98d992c5a69ac0759132a05b3694a7c93dd32822eb45f28b972b0e2fec4c291d5239267946139337164a3fd4c399b7d309a6d2c864897f11ae02544c495a1198a0bdc69f8d15131a447c9938bef320e439465c933d199a4d04b4e8d091a3a4264b35976d2696395c6e6902d32e6094c9f382e32e3e42e4a7781d103ba450c78a953aa35f261cccc9a7d04825214c5294e5235e491c9558e931d0a3a64826553bac5a37146cc93211b5a40146e09195263d395e9a59349269e36e46dd900506fe395c98f553d964a2e5ccf28095264e26442229371131a4f745d698f91fea261426c994112fe235c7dd898b1312568498789211b2244f466291d517f60bdc680893f1a2a309ca3e98b705c65c7cb38804d21720c4ca7790511e8a577c0e8990517ca078c0ee80b317de3c5458a8fa7320e4024a39953d2eba463ca9d8d0b26b642649378dcd116a503485254f9972e561c5fd898523aa4724cf28c27266e4c9c4c8898d1f7602544c495a1261e24846c88919198a0bdc9b88d3f127e34544bf81fb29f25234ba49697009e591cd4681e303ba2f947438dcd268a3ed4dbe8e89309a3edcda5973d07920ef413690c92286336499c98f52682513cb35976d2692632478a8f8128a2474cca55133a40e3ddc899569d972e63e44c4953b2d3a5754bae51339a52587c1559132b2cb26144c6897f264e3eec4c899e5088a0bdc04a941b053255f426c994126e24f741e388d72b424c3c89e893f28fa62dc1719671009a42e41898f9f21e653bc91290511e8a074443699652c32078c0ee80b32a663acc881949b225222c4916557da64e2644b239a8d2afa23bc74458a5a64e26444c2898d1f76679404a95a1261e24846c8913d05ee506c14c911f26e234fc68a8b972b0e25fc6139acd33326294db19a7d0482475ca428b251b9a0b8cb8f933527ba65047fa90b9219261cca779b7d2bbe0744c268be51d0e3a140f181dd17de422c9338f15320e3a5ca1290e534d63694d1e59e7878e) (q (ReplayFast.packedGroup 6 0x577c0f18dcd025604bcb538cff13123a844c499e5264e264488f9b37131a3eecb308985105e248c49f87452ede690ca9a81f32bbe04ac09796a7012a25fc7ce9b5f35e255642fd85ff2bfa09044c3940111ae6374bf6848134825f7a750d71f1d4225fc46b98dd32fe120496e4ea1930e32c4d6691d705f669f4da2977705c62c9475090b91fea55e4a4c99111ce66134abf90c92672642c44d8cc52e7a63d4a27966b1f2a6d346d293fb1e2a6b044c38547068e0d04d6997eaa7f7263c2a395e4b21726444c6893f0e8a3eec4c382fb05c642e4a4c897f105e690ca9a9b5f0bfe248cc858d15131a47444c88987359a32c4b308b972b0e3eecda28b251fea6444c26957f21924ce44179a43364e0bec17190b934fa475cb8f8dcd0e8a6bc44ac898512fe54d47ce9b5f127e485c69f90491e2a3314b9e98f5289e59ac7ca93fb11de2eb4c7c9a31295a342468e962d2d0a4d3c802931f26363714c318da506ce26344c3897f112e23a4433929f244a46b47c5905b2046461c89f8eb71f3e550c7ed9242a7f737344c893fb2af63644dbd95d32f9a4d3cb8e95e6b217263cc859a68b69b0d94da656a7812a62dc4c45b37b66e57f44c5911f105e25fc993899133ca26347dd893f012a0bdc4c496a735e25a4c79f95a10ebe6d54ba39a032ef6469485c923f366e57f44c4898b264e26347dd82f7132225fccf28095223e20bcb539af12b425dec4c399992ab62e5cac396932e8e2c947fa987323ae66c4d668cb136aa0c442169113342234fc68a8d01184e64245f28cc5335e4cd4c2690c92e7a63d4c2981f32da23644ae395350bde6c9c9d9898720fa440482e53b3ae3a52b468497f91b4a0d941b393b3249639dcccd99faab8f5b446c899e5184e4c9c5cb911f2d4e26244c68fbb366e57f44c582f7132220bcd7896932e8e2c944bf80952b425dec4c399b13332556cc848f3f0ebe46946628d01359a475c99a90c919623fd4ac3987317ca66bcc26973d31ea2fbcd019927085a444cd088d3f127e34549099a55339e246448e95c71cfa3694b1397f91a1252b4c1198f9175a23bcc55974b1f5948fe4c7854712422344d2f917b247e3d34cc89077118217ecb6a8e8311da3c1476f8ee30d9e562c9a886750cee4b8cc1d599b930e0cf4201999b248d5b46cf28c27264e2e5c88f96a7131226347dd9b372bfa262c17b8991105e6bc4b499747164a25fc04a95a12ef6261ccd899992ab66424daa8f3f0ebe46946628d01359a475c99a90c919623fd4ac3987317ca66bcc26973d31ea614c0f996d10a8e2344d2f8343068241dcb6a8e7d2b22491c77396e704ea03dcab158539fea26347dd8991105e6bc45f28bef342234fc49f8d01131626145fd9893320e17bcd1c8bad339e3644c7c8da530a55a9e4c4898b264e26347dd82f733ca025469f8991127e3454d9b95fd1a02447c4178b97184e1114b53889b116222cca7297d7219a5c7c89c8ea1053a37340f98313164a55e4a148be51fea07448c4937124765904c5f9b3d335e58640f19223290a013487796711b4a61344908987195e3e7c056957f131e36448a19235162a2ce48648f15198a1844aa3933918265c74bc25b3793126cdc680898b223e20bc5cb958712fe4c9c4c899e5184e263468a8fbb35e21d7c3ae9a111a7e5a4c8d2809505ee5e84a0d83892d4a5decb0194372d02261c6588bad131e36446629acd3362475cccc82412c1639a4dbd9335248e5d1c5f282753212432459293451fea63e4cd78bef309a5cf4c7a969703e6497c5f28bef1316608cd188bbf34526c2c737525fa95a3424bfc8da506ca0d9c18f93b324be51ecacb94c524963a54b735697931a34044c58991130a2fecc8385ef30a6673c6d25b379a02262c88f882f172e561c4bf932713226794613844512c234fc04a82f71312506cad08ea1053a263468a94292af224fc99693712312488c490898f1b2253940f99b3721aa48ec5f2947b2c32078cb4b948528fa01348778b25130e32bc866971f2ce23fd446b99e7266e0c4c78a8f9f015a66bc6d28b15167261347fb95472afe4efc8649b6f19724cf49a093472286513cb35976d269237146e69321070e22d4dac9235263e18448ca8c131b8236b46cc962d1a3a3424c76975d20122ff4db993d6a287450cd0f942b077a50cc74654e5a64e262ccf2899112c2025422295a105ee506c4c6893f223e20bc14e8ea12af24dc4911913d231225fc4c294e533ca2e5c993899112c2111488f898b05ee0254a0d8ea128526df4ac3932d184e6134997898523aa2fecad0898d127e20bc14e957926e2488c4908d91131e246468a895112b234044bf88d7208e32bcabf90c9198a5cf4a7c9327132267942228961130a25fc46b9047012a568417b941b131a24fc88f882f053a3a84abc9371244624844c7832132c953e66d294f9164a54f49ee994109b23fd47458bad2ab2577caf898f903fa53bcb4a8be527421ffc31d8bef2da65144b14944b320e63d47c1982d1972450cbae944f31da5fec684935b24de0c9c6e654e5930e66641209a7d290a411c8668e8b29ca447426c90b92ab2491c95580b3244e67fcaa15047b3ca0bdc04a941b053a447c75095792b424c9cda28241290a433474590b929de577a906c313086a4832cf3d57933cd593e4c7964f0d7a69a2a14d58717ca) (ReplayFast.packedGroup 6 0x4014a4b96b3263d529eb519913294d47ceca18fab269e40148f9931ea94f445c8be944f268e59ac9a7976d294d4736ae99943269e529e8e394a69fef650c7d591e9200a5f0c8f9d1c72d66427c6d29496a2f345e450691f2a5ab3ef4a0181f325a96aa67a392db35514e8e3449731274555beb169873a322616468e531d9a7e59ac68a931c9f7b468c3449402a6474c8c7de98732ade2ff47fb992128c24734cab50bd9a0260a298ed76d1a3a471cb16931d292e40146e090bca84350847b685530c71529698e90bd20095b8e6e09194b06f5cf4c7a944f26864d1c8f490052f86471cbb6966b324a34fc68e89673052309cc1b514db1ea4532985d3231f7a61cc996930b26626134abf93af219234a4695961f36de1ee4b71514da68e513c8f4966b200a5db4c09d1c72f85665e7679996b2f33b4c76c9978a41b0f140fb920c9c933924c0954d3b07246a4a695325a64a366c8a653219b8e4c82b59cdc72d6546566e39194adf73714990562b9b8a58aa8e3cdc52d654cf66cd8daca6c336649b050bd9b9a42f28f4cdcd23d14d3e6e6934ea63b373498e5949b2924cf2864d0c926794ce6ca49338af835f0499c530ba616471ac21d8431a1549e693c897ca61f4c3c4c6518fa31e2622b34d6692df5611ec2394a4af673f34bd95699aaca5a62bded7bd132159deb3b8990b1f710ecc7d514ba2962642783cf072f954c1e4039306acbf2354b2f4f519ea2261ac74cbbf178263a48ab53099a2a4c22abac24105de55d2cf6c9910bde67b2846c68f2d264234b92849123355a66b4c929ca3df17142e491ee9f7b3ef492e5145a28a2642a52c981175a52928a0c991127e248497b908d28c93dd64c888291ee95beeb7d9141360d56364c8896134bd678640f99e0a94b5294ac65b1186226c42c12d8f536de3d1c96d9825311164869858c049eeb2644bd4858f0b2a454a9d5d88929556ce63ae9b38a5ef163c97b59e192c26782ce8d62d33a24d6accbced70bde665a77acef5275542664c5831d082246aca4758f3b226481ab82c12130d55ff644097fcb32f157c3479996a25710dc4cd912b2e0941b61fc840b20d96186d88986113355c1617a81e12e094d6e9ad98f2ad3f5a7c84c57bd886e0c8cbde5445862a6202b3bc7452ced6d1e2e39b46a3db43a48f650cd84a6028418a90ccaaeb0c44171530fa93a416481297deb1f70284c7d575597565d544c05213a61a457abaac97f172e47e4ac650fda1fa3422d9bc81f28f15ebe6cd97aea11f2344847547991a215fc460514592c6451292ed32324b96796cac956ea64f4c9c4c899e5131e207c4909479366e5d54909898cb3cb679498781f3366e077c08c957513125114a3d8f750312062ca3e9327132220a4c908dcd2d3610d42168be52eaa51e4a528c27131a34547dd893f3486697cd788d3f2d9e69544c58d011b221d7ccfb918d35860bdc5928da523ca51d48d48b992946605c9a28ff5303232bcd9e8bef335e6134abf90c9198a5cf4a908bad365e63e47c9982331ea6212a90cf8d2f5151e6cf2930f03e66cdc2229478a61f26249938991130a17bc4c68095261e4c9c4c68fbb012a2614b30898b05ee34fc68a8991128220a44c485ef366e0464d6195211b4a55649109a392d965b3cb668919123a3644d0897d72ef610b421a9817195e40040358e7d2aa60b3cd069b211b724722800db370232077c9938991131226144c6966113166b0c7dd8095128220a4aac96cb2fae5deca519819085a10d4c0b8caf342268e46c885ef2442247448c95211b4a34fc68a91c8a61f263c4909a5f261e1114beb51c9998a26148ea8bfb1732561c8e499e5184e4cdc4c59ac31a024c9c4c889410bde624c800987336fa6134da5973d2192474cc7a97f91a12610c6668cb9320e2f945f751d3930a336466d991325b642c439c91d330ed5566a908da513126cdc993898d1f765114cf280951a7e2614b308d01131634544c885ef03be0464a528c27088a5564a9197d728f262dc592930f234603b47459893328246a449093a117ca33145d696d31b224d14d8b9b7d367a2fbcc269335320e4324872933d26826b3c6578cb9199a610c6848d1d213259acbb68e5707363f9a72bcdcd1cad54864c49b37264e26144c6966113166b0c7dd99e5012a34fc6808d151322250441485ef23aa2fec08c94a5184e0f1c84f95211b9a58244c49b3733ca4c9c4c68fbb2a422614b30898b3586511404a82f71322250441485ef03be0464222895912a25f5ca3c9471316e52c498791a303fa0c8426c913d1242419c9608869230621b442b8643256a530c96c90b91eaa0b8c94a945104823e0c46492b3117e05b42ce93bd29463e7cd05922d00d6440ab04da392d965b3cb668d912fae5dec21684351732605cac38caf23924cdcb04961f00d6624c26c9553175a40041678be530e62fbcd069b7d320e43ccc26968319726dbc02790c9267a513c59293412cd663e4ae9982d269e5d747fe98e71ca9582608c81df294651144c59327132226142f7960922ea682ab04c3c7130a046496c864309b25824b4a9180a2eb262c8ba99ceaf8b248c2f789412f896cde9938991366e248c88f882f172e561c4bf99e5184e263468a96611f7624fcd2191d10e8a261469f95350bfe17ecd78976f242e07cc04a95592aa24f84daf8f9d12b2))))) (q (q (q (ReplayFast.packedGroup 6 0x5264a508ed30b8e69b4a2d8fd0a69f261ca5a899b1f9a57d468098291a3a58b4b42934f200a4c7c8e397af26ba4d64c2d975d17ca60b29adcd91198a52ac9ad98df31e63404ca4966b26864744a5091f31da658b4c828d1d30862c545f29300a6b732c466294ab264e2eaccf28c27309a2ff468a898d21926dbc9a0982931e63474b3591f317ca4d6ab7fc98b19fe474449196ff293252849d79b6f289e488ca9a8ed3352e171cb3593e1320a468c95f86811f2a074cdaf8be503c6516cb27944b1b2255ec45991f32c5a560cc39557baba64c9c4c0897f23f22eac5cb898d1f76261cda28b2531f260b4769824123ae32c404a97d710526bc44b18c271a7e23bc68a857f2af66decd4e975d2b6e3474b1691f332865becdac8b15263e331499259c590526bc444d895912a224fc4bf898f338a67c4cf4854712423cdc43d887d28ca5b548828ee71dc63b94d0394c8aab7261c12082fb12fe6664aad898d1f765ddc14c8e49264e2e5cac39b3f1756679404a97d710526bc44b18c27309a32c4da28b25277e6dac17190b91f7e55fcd3e91d712b2254469f898111de261468a857f2bca432ca5a96132ed249cc8de947b1f3e0a3c13993e1198a5a34a558f851f9a5f04c6f944f2cd63e54b86916725ca3644ba591f3368e687ab86d5732e1957964b1895912a220a4993898111de26344bf857f012a263cdb688d10a8e55cccf490d510f65864a2d95e50b8a58927d8cf9f34d9584e4c383a52c255f3e0ee97ceab3b56747d854b583c652d2820c18d208150ee3a089313092552e4c590350f9a40dcd8484c52a95523ea47943a9db3250c2f784d91db151ae129818d03be10fc04a812503b207dc0f6829b1e3654244c6946b062241b48955031931a4ddc4c0857d0d126a5c4c789310a8e10fc81a90310552528482884cf1eda56f442c93a6a0632634a0d87412fe252847b69a2d20624b3a977c98b32664bbc8685797930215f43449796adc3025499389812dc23c6a9dad3b5366265ba87ed62d305a43f2836d06d132165f64c8829b031a65f4abb9136b1e7513cc79969eaa1b46f492193cf1f3e5434ba151f1930253248f890f92346458a882d4d522096d1e7e59b46b43f32c459293bf198a52ac68a8bfd130225fc8fc8b971756687cb168d1d3086616c58a98a0aeaf5d5cbc091272f9949e68349278ab2b25fc0ef9595336e57627f7c98111de259c27a8fef2fb217d4da184912e226a1aaf1c04b2bc548164c7881712fe00e40ef89810d1223bc2c99205307e568cbd890271eda3f847e757d989ea23bc4b38fef27461bf4bec5807a64e260441798070ce223bc2c9896708720c8c1c6898f12625f54d7298870bea3f1477e951922495dfe24897118b3e5c42a41c30f075a109ca41501b831a406a7d4c817060e58147d4977ea037077c01c901b349159a6b3496bcb39726042bf868f11de157c4a4963933965d54d4b8fa32fe657b4d759ae6a83b1bd4a0e4f8f91ae540c9da53bf97fa26145d5897f172e52a4c7c93bea76b4ed44c556a3a68236444c790e52d45523e8d19b5eaa735534d45597992921d044c0868f100665e4a9c5179930245e4a47532b99fe6dbca558cff1316513c9958f8f222d4eb64c386f5131e4eb42ca96b0a6034c048c797fb2c2e57d2ac2d25d17562604ac29920ab5f205cad75079adaa41e2a8dcc2731116486c90951b30415f2e5d598f92f96674cc23591d899e6472bfec8172ff93b6676c8ed51da21a3ca10519189025b529dac7e727695d564c0857f11de45e2a47d4a1345a6d74a47500f995e2eac80793372afe4974a0c8d91130e2604a819755222e576cc60975d2321434e6c896d321a64532a81d50312fd511e4c8940334923ecc15181a12e653c4e4c68803130247c426790cf20aa1ebc78987b5214242cc95d84f9288e541ad54d829355256daa25d44b1f023c52a54d839175626044bf8b9723f263e4c105583964a63e458a9583295268acbae8b25305a61bc78359ed928667b2911c9910bfe1d7c9114f47a66a55fc7a392db28e65182b74cd1d2cd658b4b745325a64a4e1299ed35d267a4c84802931f232a3704b8d935ea74f26044c788ef11a2627c9d390acb49f26042bf88ef349e47c2b8dd1191b21403e7d0900eb2b3656480754d3a9a66562b74d943292e5ba2992d3251b815c16b82971ab49725244c09a4b2cba5c5a87ed0fd1a395a7ea27969f23a242f27f1d8432d3e34747f15625899e5892bf0c8012fc15e7611183b12f3a4e0a9add35b2c5a5664c2d5191b6de4ebca27919130b24d04b9256c9a75e3314c1b57d9afb25b22c31d863328636947d5909f338d43e687c8980a8f323bc40b9478a19343249d79b6f1a5234acb0f98ad31114d2e4c78d8f2232574cca199c6b13b264449f882935226272c31d86326964d3c7fe931f238e5834b5955b7a3226162d0dc98f1262686a9d5d3ab30515b5e37e96d69fef263c40b975eb237646cbb68ff7269656dc7f851cd931e363c88c91cca94b4d84b5994a51b8239649af5925b0b634749ac99251fe2455ab51d4ab289e59ac8ab976d2c5a3eac68e91e930524014b5197c322fa471ab92cd1d2cd65c92adbcd291a56587c8f487c5200a56dcc095725ac5a455e4c78d911fed671e9a791c7338d529ea27966b19fe262ca53976d30523eac68e934f2c5a) (ReplayFast.packedGroup 6 0x520c824965f0e8209045fe91f9345a24dc4a290cb105e21648f3902b21f2429c2e385c921425dacc338f81279e584cc7c8c27196248346d28be5305a5d74adb8d1d3236616c9ac50cb931a4c9c4c0857f11de6db44c7818d35460a9c4a28937345a262c3a097f11006597c4c382fb11724b9486587cd0fbe3f2c81a9b352056283cb2b92a5005e4082d9ac98b131a40d44c39b3536123dcc9e795e120716cd64c6898b0e825fc44018f6d206a52f4b339b09366a543a82ac98d10061d044c088ef0afe509ca5085c721f2156c82a882b10ba65accb650559302263440187412942171c87c855b352e1a04db6898f130e4b9486591ad2cce4152844c85921f1458e287850d22c642227e5c9811da63f2c8f890b2a37b25fc4c489852dfe45944c5898713220634993898111de02548fa91bd300e259cbea898f2906479c4c693271302259cbf089870afe23bcc4c97e32cbe1d0412082fb10065fc49bb84f52a025e5c3f087a5345a24dc3f190cf356e458c42c81ed2a8654328dec98513125bfc4c891f512fe45944c5965f131a1d044c3824105f60634993898111de15fc04a93e110065fc4bf4898f29060e6419191e72a8655749d891bd1f3e0864d4594a11da66a5c2e39a6d257e43e444c95730ab63dc4a865a8b84320c8c1208981126e2514d519a8b054e40e41aa970d2ae65a841dd8f972a9a43e47c090a0afd326044bf857f102e23442a389312fd2523cd4b516593224c9c4c088ef05364594b9d8feb131e1f6440b908e9fd702544c382fb0482264414d82eb06260c44dad818d264e2604477898d0afe5cec7f59adf20da263c40b88d1211e256c4b3895327c2452cd1696db1e26468c0e99b5f03c66b4caa25165812a261c17d824113220a6c175831306220634993898111de15fcdb691651fde263c20593e10446520cb09d6131335452e4c7914b293e6a6ccd456ff931a26244bf8095264e2604beb893f2dfe5b8446b950329d63c6cdb556e1930a5bfc0c6898d127e02544c497d710524c9c4c0897f11de2e5cac39b3f1756679468a857f130e32c417d91d704826b34b70898b19fe474449195bf184e6134abf93af1f5e54144b086ff2dad541669f9777368a541415382a507ba2c9485c93bf294252646628ed3352e171c99594ab23e2468c95f90f92cd660a482781d32ae6214c4368f9528b636ec6d28d912ba64c727d7c98d2dc2262c4c3824105f6063449f80952fae20a4993898111de15fc7d78095031a2634b70898b2b7e4f844c3824105f624fcbeb9327130215fc8b78923130e090417d818d131a24fc4149327130242dc477857f12c2245c84798990bfe263ca419054a2df5ddca8282a7054a42e4ab994a1216a6a5a7d7c8b925ca3ebc8b789592eee54141ee90b9294252647699a9723e21a04c6355e3812a578c89a8f34a0ab261c4c6898110065fc4a8694a134b63b4ccb691f120a95b864c3824105f6063449f8829264e260485b80951e360a6cb70999912c24f8489086ff0dfa1f74b3c96d520f25bc4d64512192c2261c0c6882911de15fc7d7908f3132263c8de948334b64482b7fc98d127e02544c497d712fe4c9c4c096ff11ae540cdb5898d264e26044bf96ff11ae540c9038b972b0e6cfc5d599e5012a2624beb882935e2258c613984d1f7e3eec69f893f216e2ff468a91f905ee5aec45986f30df25cdc94a9a8d198a6d2cc4e96d521722c946809141338a13549df93af21ca36447a28b15289e4d04c829003314259ac928980123e55aee4c68fbb1312025417b941b05320a74993898112fe5bfc46b9503240e2e5cac39b3f17566794beb882935e2258c613984d1f7e25644a88d3f127e23bc5fe89851a2a47e474482532d764334cb995732e3e42e459290d536465284af293bf2c32078c0ee8d011e2a3314da58be5275e4394c16944f2cd63e54d54898d264e26044bf96ff11ae540c9038d15172e561cd9f809513125f5c4149af112c6309c7df8bab33ca613449f857f3696528468093af277e3314872944f1f7634fcb358f95130a43545f288ef1d1225644a88bfd23f2475cd138da52b824d1cbc699052bb6133cbae905124a21ed43d7982921422c5468e945b231e58b46c8935932864cf2d54ccaf29566aa468e962d2d0a5bec46b893f264e26042bf9b39124259f48c89464adf73644ca196fb36b24c7cb71949726c236949ae831b2a3e4d649f394cb2bea3e14bae97fb19b2336c96d90b12da660ac39c91053602171495e5b6b9316248cbf697deb00358b468e982930026aa2b7fd32712fe2e5cac39b3f175667944c6809513125f5c4149af112c6309cc268fbf12b225447dd8d3f127e2ff44c28d15130215fc4c38cb105f60904da29a7d2afe0b8c59290b9277e5bfc993897f172e561cd9f8bab33ca263404a89892fae20a4d788963184e61346588fbb130e6d1459293bf36d663e412082fb05c642e47df957f34fa475c69f893f13022ff44c28d1523f26664aad88b3338a52d4b09935b1312261c120897f33324c9c4c0898d012a5f5c7dd9b4505f60b8c85c955b338a584ca5a882935e2226c4598b972b0e6cfc5d599e512c6309cc268cb1164a4efcdb598f91f7e55fcaba9a7d2eee475c69f893f17fa261468a857f23f2446449094652a6a4f84662899b29563f34c6f9339289e59ac7ca934f055e)) (q (ReplayFast.packedGroup 6 0x3c6ca1f8d91131640d4c978cff240e06344778b972b0e6cfc5d599e517fa3454cac857f23f24f7c7ff897f012a2624b7f8991264e26147c7941d1e36262cc97898111ae540c0c6898d0afe68b449b894520a242e43ff91fd21a26394497902b214246143839434a7bf5284bef90e12172201c50987ff198a3b5cbf682e323fa4f7caed892b125e0bec84c90a1195e369487c933121da214cd9188bf118236eca3098211e8e1c0c9d78cdb306d5a0e6c89683275e5a8a828c98d128a28e449b9a2d131640d446b898111de15fc8289667254647c435f98e50fe61fc485090f90ab62164ba6541d930225fc46b950313220634477898d0afe61c4a0e9729131e1f343e987d9105e5de48bc898a9f1f02544bf8989131a3ffc993898111ae540c7c796ff13223c6ca1f8d91130a262cc97818d0646479cd488cff1a7e094c9038d152e3e0aa43a391ab369e5ddccba8da507f62f9465791f52fc652dc2489a12a3eb4c9c4bf8b972b0e6cfc5d599e532b24cc44c091f9164a63e4a30957f275e4d044c28991031a0c8c8f391f504a62ff404a8c2727c24efcac19b6f22d23a9c78a5b6fb6de56dc9a3944f2dd15c7e04a8f1b131664bc19182532e3e47d40c6898d25de262cc97832323ea094c0c6898d012a68b4d51902b054e0a9486897ef21694bbea5090b925de0b8c15382a505fe55caa1fc98b102e670ca1f5573aae65f3c9f3899a9f1f4c9c4c0897f1ffe235ca81898d1f1e2624129897f1ffe235c4c296ff132206344c68095264e260417b829b36b65dd4175898f2172205c2a395af1f921f7c3ec991d2f193e3e4c58f8f0e821f9c50797f127e13ffe4c296ff13220634993897f172e561cd9f8bab33ca2ff468a898d131226048fc8095130e32c417d82411ffe6db469f8f1b2eee6d14d3e957505c6262c67f82a9054e0a9459290b923a263e485a94612afe4ebcbcb898d012a2624b7f899136da3c6c4c591d11a2a33fc65889871ffe4c9c4bf8b972b0e6cfc5d599e5130247e4da28b2531f25184abf93af130a0904bbb82a5054e0aa417d9a7d2aea0b8c85c90b517fa52a469f91d7031a15fc51c92a32fd2263c6c8904926823ddc3449a97198a619cb9e98f5289e59ac8ab8be521f93dde69f809513223c6c67f8cb1130e3ffc993897f172e561cd9f8bab33ca26048fc9b45164a63e4a30957f275e36449a091d7184e4efcdb7944f2cd6455cb168d1d30523314a555797a9325284bcb97e91eee309c4c78d91277e3ec49a09b6f2f9a2f94a27982d2cd65d74ab79156b6db6db44c296ff13220634993898111de25fc2bf8a3d0faa1f448369a37131e3c5c4c4897f264e26048369a37131e261c6588fff23ae6db466293350fba1bf437f87d5147a2614b7f8991031a34544c69aa30536262c67f91d1275e25fc4c5965f131a251449b9a2d130a26440c6898111de15fc9d18c2726862604c9385c921114d0e9a181f522c6433c81a87a336026a5a9a1c97f130268dc6c88d15131a262c8e88cff196233145cb9587367e2eaccf2984d2e7a63d4a27934317fa2c949df94ab324a2c944c091f917565d2c58a98a0b24b60a4c924f179e2e597c51e898111de26342bf942729426a5c2e3868121f2156cb3c996b2cce2174c9391ac9e2f261c4c8898b1e2e0a6c1ff985f2c6e6b2cbb4506db6da1f443ee86fd0dfe1f5451e8987113e41b4db889852dfe26440c6898d13124c9c4c0897f0afe0254bf893a32942578c7699a9734da468c7789b5f312e53eadb8d06d130a2624b7f899123ea6db44578cc50fba1bf437f8a3d130e09048eb82fb19620634993897f172e561cd9f8bab33ca2ff468a898d130247e404a898b1a026dc414d9b5b35be5dd488c96db05d62c946d28d8f320a0c449d198f9162a309c9f094612b026284985997d36de52acadb985b2b2263cc68e8fe32eae4d0cae9976d2c566d64be196e3292e2f94984506d92fe26244c689852dfe41b44c5965f132247d4db687dd0dfa1bfc3ea8a3d130e090417d818d264e2604477857f012a5fc49d197e927c2263ca4183990646479caa196232aba6a2a836da2d132247d44c3824105f6063404a829b20da5dd4dae82eb071a0c44be7914ab6db261c4c4824105f62614b7f8991264e2604477897f1a2a26342bf809536da4c9c4bf91bd1fde4592db6cd3f1e365ddcda29a7d2aea0b8c4c58cff05520a9c1528b252172474485a9b6d2a724c9c4c0897f0afe23bcdb6898d23a242e468a8a392546686c9bb9501297a2164c4f90e8a97b4ddc4c097e311de60d4a5e93572efe4f1aa9cd4992f2e686e65889871ffe4c9c4bf8b972b0e6cfc5d599e5130247e4c7c94612afe4ebc6c8934123ae309c9df9b6f289e59ac8ab962d1a3a60a466294aaa16b06344c69327130215fc04a9573216a5f3cd4b94a114724a8cd0d832327ce54e27d8ced31d9e261c12082fb264e2604dbd828729d23ec49d85165930a0254b7f8991031a4f844c39327130225fc2bf88ef237a6db44c79483131245944c5965f131a1d0412082fb10064154d168937128a432c0fa916320a240d43d287a3352e6c048f7908925c9432e993898112fe15fc47791bd36da36444c68989130a5bfc8b2898b23a2345467f8cb1130e3ffc5cb9587367e2eaccf28c27309a55fc9d78b25277e6dbca279343012a26440c693e1131e) (q (ReplayFast.packedGroup 6 0x4f940e991a3260e41ec88a88ef0aaa6a44b2497a921f25bdc24889513206536ca2951159ea25e3ca269a48a0f73ffc4c489231ef602540ef907b130e0bec01c8241222a39ec80853dd930a17bc4c6932727ba2602d89c095031a4f944b097a8a37725844c58e6123766c4a80dc095031a4f94da08f1b12c25ea486acf1b03be43544c39ac32036263c7288fa8af1f261c17d803904825e3ab6ac991012a26244c697d72daa17dc8a256d5a64e26044c896d5131a025476c8985225e67b44c58fff03be43542cb9ab914a623bcd21989cb5734c9c4c096d51322263476c809513122614beb912f1316248cd5c5a43b4861244a9a8fbd1e3967b64c6932713025b544c88ed9130a44bc4c589231ffe02544c48f7b03be261c17d80390482445473d9010a22b4ec4c0e9243131e4f3ca74854522295b564c696d5131a4c9c4c09893131a02544c499ed2b1a1be437a8fff2d3669bc09098b7313a262ab6ac991012a2624beb85f7228956364c6958d130e0beccf680951ffe26244c680392daa506cb4d91991ea2581473894d8a33326448cc8a53130e309c4c48fff33da263417d80392daa0254d37969b024262dc4c59b41348633fc4c6898b23a234546588991130e6b3499389891ffe67b417d80392daa6d14592983917565984cf2984d2afe4ebc69f8d8f2682226c52989232bfa025417190b923ae5f5c4c09535120a3ef4a4c8cc52e7a63d4a27966b239a5d7cd27962d29222e6468e98f92755466604a89891ffe67b44c6898705f600e4b6a9a6f2d360484c5b898b1322248cbeb9ab8ab1b2614ac69198adab261c4c886ff12c21bf4b6a9a5f131e5e74ace898ab3db2634cf68985132217bc99393dd130167b64c6899133da44bc4c589891ffe077c04a97d72902258cb0090631ff55206a408d3f132267b4897898b124602544c497d7264e51ec6578fff03be2604da0969b0b2e394c4c78d912fda5524a9a893f28c95fb668a8bab1316598472d8c27266e2ff44c889232fda474467f8981164a4c1cc1c99e5309a55fc9d7934111de24fcc4e88293486428c74492172fbe1244a9a88c917323b4ca488b151f7a4b54c828cc531425604884911124a243948c194a69ff720d44c58923012a4c9c4c093771ff64f1c81a996f1f3e5594cce94589ff720d42c98ffb27fe4d5aa53cda5294d394e7ff969b264e26042cb99ed012a6d04b935481932267b4897898b1312258404a97d720c660144c587e71322248ca4088350d72394c3c59b08a25f26444c48fff03be025417b898d2fae44bc7dd898ca25f506c14c829d2c0a43548979144a8f726344c899ed28f6262c491898932b63ffc0ef82fb00720254a2c9565264e26049b69b452fba258cb0096070d123fecb9557dd93164c9c4c8892332b63ffc0ef82fb00720254a2c9565206a260424793072d36165cbee809513223ef4a9a893f28c95f7649f88292066485cbee536d9ffe077c17d8039012a51ec4c594591322248ccad896126da418c35c9804a8f726247ff899103be02544c697d728f60a6414e960521aa44bc8a2547b812a26244c682fb1f76506acf6d9ed1ffe261c01c82fb13222624a3d8963294a5a4cbcf898f2f3a48544c5547b930e3ffc04a969b28f658e44c889871ffe5a6c0909a6f28f6263480e898b264e26249ae9b4505f6090404a82e32172077c01c945912465a4c4c085973682500cc24895111de2604983898b214653a4463969931c240d2c24c991103e4c1c4c598492cc622ec47594e9119a5a648d690350f1a1494a495639931e3d44b028e7129b167b64c2958d131659844c6558d932202547ff8989130e0bec01c958d2d266b0c4c7898d103e67b2ac6c9910bde261cac6898d131e5984bce898aa94b26244c382fb012a506c7dd898ca6bb3eec4c6547b812a26244c382fb28363eec4c65403a64e260434491a31312261c7ff82fb13220254d3794032a6a51ec7a8898f12425634b499465127e2632ac6d41b2b1a26329acd3592eda58b49ae94a4ae0b0f9cb825755a64e3b644c04fff9ffe4c9cbaa897e9fff2624993897f130215fc4c68fff11de58e4a6188d72a0656844c59a91131a25244c08fa309b25fcc81295ab2dd9568699380952b424c9cce5898cab433c6cad089910bde20a44c689491302157c2bf868f332e5974d258f5335cd530e4c68fff12922624993898112fe15fc04a898705f60904a61898b2cc258bc4c6897f13123ffc4c394c313164c9c4c0857f11de65e2b17d41b05c60aa485c868f2c5e5264b2e54c384820bec4c69327130215fc04a94c333962632a61cf1b2b420b8c4c890b90d1e665cb2e94c29fff26347ff809513125bfc4c89327130a3e3ca0e8f1b13166a444bf992f1302235ca81943f19fe34fc903818d172e561cd9f8bab33ca2ff468a995923f24f7c154874728366cc417d9099195e3694d91933128c25d94b9b8cc52fc6546cb41576592fe235c4c088ef2eca20b487484811e922f949e38c27201d4f7e993898112fe3ffc46b9503131a02544c496ff132226147c7941d1e36262c81a992f031a23bc2bf93df2bfa5d948c29051100e1ffc870898b130268b449b8859205643e485390d10b9245da870d7df21c25fb442e892b125e6892828c98b20a252829efc09512fe26244c68fff264e260446b9503130a5bfc7c7941d1322) (ReplayFast.packedGroup 6 0x4c9c4c088ef012a4eb48f682df3066094cafe8f1b131656fcbfe8be532662eac72d8bfd1ffe5b54c34840b28360bfc178840f31d210446d297d705f6261c8198d15031a6a8cc988a3f352247446579b311a7e33fc0ef8b2530726794a0c933132763db436a86bf162a43648ad90252d5e49eac9dcbe5264e2c94c1c94192daa3c6c4c597212b7e5ff4c3484111b4a5f5c4c48095275a506c17d8987206634548e88caf1a7e33fc76b99d32bb6655c6629683327663028f6cf1b13165c84adf97fd17ca64cc9938bab1cb62ff47ff96d530d2102c4c48095275a506c17f82f1081e63a42088da52fae0bec4c390331a2a0634d5199310e8e28fcd4891d1130232bcd988d3f19fe164c0ef90b9062a27cc592983933ca506499891ed024a4f9cc3051edae4e47b47b686d50d7e2c5486c915b204a5abcb9b927ba0d23b0424893f91732331493d98f92f96619ca3098c12d0547b6d48898111de164c76b84c5099e451c8f6973122be19ac32b8f25216564c64c48095275a506c17d898736623c6c4c597d7264e2604b90859332625ff478d898b131202549d6941b05f6261cd489721264e26044779b312fae164cb6a818d20665f7cc089ae126ad5f7ebe49aa3131656fc868903529425f7c89e892f125642e450987ff2f7a58dc16f95fd306a2324c8b5033b52226042c99377091e40cc7668ef333875cdc9e357fd931202549d6941b05f6261cd988f1b13165c849938981131e205c85589312ffa233c36299c31e1e409437c8ef4a75b263478d898b275a64e4b905931930a64c4c48946309a25ffa9d6cfff2daa4eb4c3d8f1b13165c844c481df012a4c9c4c089871ea20bec01c824107620bac9d8898d06220c4c14595bf31266a54c34840b34b6618409296051fde5134bc780ef02f649629d6d327130223bcb9089671e36262c2c989891ffe077c04a898f275a6cac40b9833215624c417d80392a2e6bb4a2c898d1d521d0473084f526ee4f3cb4c8f692a1e436c81a8ef12fcd3c6e99389812e42164cb6a8989012a0bdc78d8967238226142f498fb0dea5ac4477898f07fe592c129941f362a654c908564bac9654244c68ec336355426b6a91c1130a02544c48f1b05ee5f5cb90932713025424b25898d21724a1cc98894909ea421ac7dd721012a2624b6a8f1b264e26044c285e91ffe077c4c39ac3007263ecca69015131e2634d408ec32c7e64c4b3451c1adaa0634b90809513123c6c4b393271302164c7ff81df23825ac44c7987b07fe58dcbb18253024a0c8c9f3950903b2535cd8851c1a64e26044779721012a2624b6a8f1b12ce0bdc2c98fff03be261cd6180390482263ca84881735da4704754828b04ea085ca35951528f240640909594afaf5c84993868913015c86b90898d264e624c4c0501b8a526532b90cfff2daa5c84c3d898d20364744beb8d15184e26240ef8095264e2eac4c0818d314669bcda093e52aaa074cc3593e12e662c948d181f7345a068c20881a1081646a4c1c99e51f7e3694b18984d33be3eccc5459df99fe696cb938d9133be2634d48898111de68b43a08803284e5fc4b48880313023e6423f9af6ad235a442aa9649293a5bdc87c8491105e43a48c985cf3266536cc0289532359677e69f941b33be0bc46578f152afe4ebc9a0934723d24014be191c72eda59aca2798f5198a5cf2b93da91130223bc40b97272ffa61c4b6d95fd0df2670c16f98b51ed9696ec3d898705f600e41209a5b27615c86b90898d264e624c4c05721a036263c49897d7131a5b544c48fff03be02549938981031a628cd379b4127ca55540e9986b23465c8404a932713025b540c693e51ffe6d044c789891e36435437a9726ae435c8436288cf2712506cb9397fd2d7e1be429f90251e1d5c8604a932713025b540c693e5131e24c44c48fff03be261c17d80390482677cb9094590e8241044778e61336a205cd7688c72c7a5a64aa590352cfe3e629c4c98f119e66d2820c741012a261c17d898904823ffc0ef803928b25c8499389812daa06349f2898f126241044179389248251347bd954b2cfe23bc7308f9928761f2c81b4f7b930e3dec808981d24864f3ca749404aa971d04498895b0f9a1f7c4a9954b203e4a6424787a7220a4fe280dd3271ffe2624b6a898d2fae406c99398931301406e4c5829b012a26040c69a6f203662a47289446a037262c04a818d1e36435437a93e536825c9c4c757d7931a5f5c80d907b2eaa261280dd6d513123ffc99389811316406c9ee57d7a7ba263404a89892fae5b547ff81df2e0a34546139327175626040c698a334de6d049f2955503a64f8459291a303ee4c1c8d4983929a64cb480d898b19fe248c8e89777276a3b4cc899491091e6414cf0987b362634fca0d99df05e232bc78a933711de518cd4b97a91d9a40cc8848bfd33ca2e644a88f0f0baa6134c7c91111b223314da59889230652ac9d78b1526563694c149341314259ac68e93472ff64d62cf0c989012a4c9c4c0898f119e207c36299e12f5a3c3ca0d5777a64e26047ff89892daa406c4c58923012a077c0c681d303ee4f84da097d72e0a261c17d803904825ddca2c91bb131e61ec7a8904927620ec4aa19a49050e696c754969907ee535ca268f6b0f560cec838507b92463dec04a96d51ffe077cb828989264e26040c69b412036)))) (q (q (ReplayFast.packedGroup 5 0x5a6495194e91fed4c360a6930d295d5fc64c78817130223bc2c997f135da6b94902501b891e406c9fc4f1b931a4c9c4c098931e36262cc9887472ffa5c84adf9327130223bc4c48095275a506c17d89872fae164cb6a818d30d26a8c208903331d2260447785930bd26dcc7d1863f21d24c3ac74d8e930226b8481258e99ffe5b5478d898b2e4256fcbfe98690816262404a93ad28360bfc178840f31d210446d293272fae0bec4c390332f9234540c69aa332621d1c51f91d1195e6cc469f8cff175626045fe8e5b326620bc19583232ec219ac4aa91eb126224ac6c8923131de51f44c089872ec225545d58e5b1b4a40cc68a95bf23a223bc657859321720c54592983933ca4cc48a39059261e5cdc7608b15173233149919580a8fb0b7cafe947d230a2e64ac39b1733ca4cc4c1a81f500e26d245f2986722fa5064cab957f2d9160d65d58e5b2b0e6c5ccf29331130223bcc1a88c912623644bb089551b4a40ccadf91d1164a63e4a30957f275e4d04869892b2f92133c8a394d50ffe3c9cd4951ebae424c9c4c096d52ffa64cc1918989012a4eb4a0d82fb130e20bcbb0866511de47ac19597d71e36262c819818d326228fcd9885931eda0b7ca3e983303ea646403890690156456c96380cb0d7e55acb3d993eb067262404a93ad28360bec65793271756396c7ff96d51e36262cb9095bf2ffa61a420582ff05e2103cc748987130264cc7b682df2bfa46145cc9587362e679499888ef306636441918bfd08223694beb90331a2a474469f8cff164a63e4a30957f275e4d04c9d90d2a28f5f244c088ef0b26133c8a390b3296e53542ad8f5f2575434e8698cc52e793db6b90932713025b54bfe99330646262404a93ad28360bec4c3882f2ec219ac33288ef23d63c6c4c595bf30d20f4c5d58e5b17fa5f5c8198411031a6a8cc988a3f195e6cc42c990b9062a2c94c1c99e526623db4993809513123c6c4c596d52e4256fcbfe986908220634d5189810b265f5c9d6941b05f6261c18a9727164a42e47ff840b05fe0bc420798e91b4a40cc68a91d1195e34fc67f8bab1dae674c26284cf1e12576c8a38b150c3e3314a5b95850a76655c5cc95809edb3db498786bf1ede451c8ad8f8b20d25962ac0d5812d0564ce9938bab1cb62ff4b6a8f1b13165c84adf97fd30d210446d297d7131202549d6941b05f6261c7ff90331a2a0634c988747147e6a448e8898111de32bcd988cff32662f947d091ed05be57f4129824f3066364486c81f531aa64640389b4920d202acc33917d22b6032cd82930d04de49749988ecd19b23314a0c93c7266a655c38b93af306e635a86cd7211312) (q (ReplayFast.packedGroup 4 0x2334463897f17326794613924331f2613414590c92e7a5ecc9a09825289e59ac9a5962d1a3a60a4a559b272e39624e9938981131a624c7ff96d51e360a9415396050536262c4c682a92fae4c9c4c097210b2626240ef8095031a07649bb88ef2b7e6a44819992b1ede40e47b9818d0536262c15390392cae4a340cf902a9ee73dcc81a9ae131b940d699397212fae5b5478d829b13163ffc04a81df131a56fc819903535224ddc154898121a25594cce906924f2547481c8f7333853dbe12a898111de3dbc90994f6b257262c4c7992b301956feb6a8f1b0536262c4c697212b7e3ffc0ef82a5054e581404a818d03b207dcbe797d7264e26042c98989130e0bec01c8241215661ec9d883b12a863aa48f3832b2cae0d14aee930d2a1542ae993898111de5b5478d829b13162634b908593131e205c855893124126b8486d86bd26ad482617d8989048202549938fff2e425b5478d82a90536262c15282a72c0a077c904898d26ee26044c790ab12625fc417190b9102e00e4a2c97d70b26528417d8989048202549938fff2e425b5478d82a90536262c15282a72c0a077c4c693771302263c85589312fe20b8c85c803928b256fc0c683a120625a643d49204a94352847679a972036481433594e935f552864c5898f12622634a5090351472) (ReplayFast.packedGroup 3 0x263468a8fbb35e224fc8a98d3f310251147828cc51dc642e459296df211a4cd4a638f8931f2309c5fe9ad528c26224c1693af21ca52acbae9341289e60a4c2d966b1a3a6744c31513bb12610ec222898f2276261c4c48241264e2604c498445087e10ec4c888ef131e6cdc4bf803925ee20a44c68d1522a61654b5c8cc530ca60e289dc98b22762632b49d893087626444149693088a6bc44c65839a64e0254c49843f088a10ec4c08f75130e3eec4c8882935e21d144c59445164a60e49839acd23ae4cd417d875f0eba580c4778f8d20e653a4afe8d01196234fc49f8435085a2eac4c78d8f11a2697c8bd9a0133e6))) (q (ReplayFast.packedGroup 2 0x264441484452276248cb3b898ca27744ec4c49049130e0904c49843b132220a4993898111de11144c58d0135862f944bf857f35966decbe68fa1a64e2eac7d09ac3172e561c4c0897f23f26c5ccd79893087e1114a3c8d9108762644d3c88d50afe20a4c9388ef2d4a42dc4c391d704826b3417d8cb1012a) (q (ReplayFast.packedGroup 1 0x1114b49898508762644414894122f6263cbe2898b0bde5b3c68091d517ca3e844c45693b12610ec9938981087e1114b498f7513195a4eb4998930876) (ReplayFast.packedGroup 0 0x130625f499389813126111421d843f2d263dd44c65693b126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000004000000000009000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000004000000000009000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000004000000000009000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 156, 159, 206, 231, 235] 0x88000004000000000009000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
