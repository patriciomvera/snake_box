import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe619c31823) (leaf 0x138840))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac738e3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe7dc8250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61bc3582b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122814)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1318b2)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6604c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf75e725a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc32863)) (.fork (leaf 0x16224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x116a2b)) (.fork (leaf 0x1ca19422825) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb7d68236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea1d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b826)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21a432849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1322240c809)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe37a)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec568ab)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x115623444)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea1a432825) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c5b877)) (.fork (leaf 0xea1cc32835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeb5cf252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xee19c1b827)) (.fork (leaf 0x19226444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0xd219c32829) (leaf 0x13065927a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfb5ef25c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d6394718a3)) (.fork (leaf 0xde1a433847) (leaf 0x128649276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbcd722e2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7)) (.fork (leaf 0xee1cc33857) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12c8a8)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x114a27)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdb5af24a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10de14266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1021fc3d83f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x101dfc260)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3546685d)) (.fork (leaf 0xca18c22825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d439835) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe95cb252)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c1081f)) (.fork (leaf 0x18628c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106605262)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39471865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc2d7e23c)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x79072)) (.fork (leaf 0x1021e43a839) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf95eb25a)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e638c69873)) (.fork (leaf 0x1021c436851) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b434)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ce394718c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x126645274))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb9d6c236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c460881)) (.fork (leaf 0xf21dc33857) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf15db256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xee19c2b847)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ce12266)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21e434865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc9d8c240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1021f43a83d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61cc31833) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe3dc037e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc5b8b3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11762726c)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ca1a432825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5d64234)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x110a1f)) (.fork (leaf 0xf21d42a835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xed5d3254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1b435865) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xee1cc1b833)) (.fork (leaf 0x13623c45883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x109e0c416)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12620c09803)) (.fork (leaf 0xfe1ec3986b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61d439833) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12781e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c4e89b)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x114621440)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11d88a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5602c)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xdc5b1360)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xee1cc2b853)) (.fork (leaf 0x11518f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2022043c861) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x102dfe3fa)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe61ac31843) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb0d5a2b2)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x129822)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd0d9a244)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14624c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04262)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11e80c)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6a054)) (.fork (leaf 0x1021e43b859) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021c437869) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc35863)) (.fork (leaf 0x1a22c448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x110e1a432)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d639c728e3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643484))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb8d6a236)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023e478881)) (.fork (leaf 0xf21dc39857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc35867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2b44680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1338b6)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21a432849) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120810)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x19222424809)) (.fork (leaf 0x104a07) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf37c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1368bc)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 4 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219422825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xb4d62234)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12a8a4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xe21b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x11e23445883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10960b414)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea39462865)) (.fork (leaf 0xe21a433849) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf025c)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722644a889) (leaf 0x63e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x113e2043e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1a433827) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf45e1258)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4778ed)) (.fork (leaf 0xfe1bc3582f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdbdb035e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb215c2a853)) (.fork (leaf 0x10d18f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10e615266)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf61b43584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1025fd3f8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe65c5250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac678cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1a432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea5cd252)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd259d338)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15224444809) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239462865)) (.fork (leaf 0xf21a433865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc357f2fc)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1021e434839) (leaf 0x14c868))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12e8ac)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0x1021c434831) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b846))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbbd702de)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0xfe1dc39857) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf25dd256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xe21bc2782f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xda1ac2684b)) (.fork (leaf 0x10f18d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x130830)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf61cc29833) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe45c1380)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394668c5)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x117e2826c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ca1b432845) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb6d66234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xea1942a835) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee5d53a8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1b43584d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x19a2744888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d418)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc758723e)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61dc39833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe25bd24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x114e22442)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c71863)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbfd782ee)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5b036)) (.fork (leaf 0xee19c2b837) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xde19c2782f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb2362)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238440861)) (.fork (leaf 0x16224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10fe18268)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1d61b43582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xced96242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x20220438841) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x103e003fe)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe75c7250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728e3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1c61cc33863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe7dc838e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x140850))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122894)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc157b2f4)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1de1bc2782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12681c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb8569236)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023f478881)) (.fork (leaf 0xf21dc39867) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744680d) (leaf 0x154878))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x133836)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21c434865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc8589310)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15222414809)) (.fork (leaf 0x10317b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xee1cc29833) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf24e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac568ab)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13683c)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ca1d434865) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12a824)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x123896)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x1922a444809) (leaf 0x152874))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da39452865)) (.fork (leaf 0x1d21a433865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc4d82302)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1ec3986b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef3dc)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1a433827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbd5732e4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x87)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf3de0258)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1161ef)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c2884f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14426)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d61b435863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1025fd260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe5dc4250)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac668cb)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3544e85d)) (.fork (leaf 0xea1b434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d439865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61ac2582b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea1941a825)) (.fork (leaf 0x13224444809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc357f23c)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2102202402803004)) (.fork (leaf 0x1021e434859) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e82c)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e638c59873)) (.fork (leaf 0x1021c434851) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1aa2744a815) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x111e1c268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba56d236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20238460881)) (.fork (leaf 0xfe1dc39867) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf1ddc256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xa213c2684b)) (.fork (leaf 0x10e18d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d21a432849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xca58d240)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1021f43685d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1005f93f0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11762744c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xda19422825) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfa1d432835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeddd4254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xda1ac3284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd5da4246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2b44688b) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10a60d264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc6d8623e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14620c11803)) (.fork (leaf 0xfe1ec3985b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf225c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61dc39853) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12789e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x114e2226a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbf57723a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5702e)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdcdb224a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x12223c46889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1348b8)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xce595242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe15c0f817)) (.fork (leaf 0x2022043c841) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb155b2b4)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf21d439865) (leaf 0x14785e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1298a2)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd159b244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1422741081d)) (.fork (leaf 0x18624c41803) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11e88c)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x73066)) (.fork (leaf 0x1021e43b839) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf8dea25a)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c437851) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11161b268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125e44274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb956b236)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e460881)) (.fork (leaf 0xf21dc39837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0xe21bc3584f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xde19c27847)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a432829) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x120890)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xba1340e80d)) (.fork (leaf 0x1021f43d83d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc024e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x116e2626c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12263d272))) (.fork (.fork (leaf 0x10413f) (leaf 0xb5563234)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0xf21d432835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21b43584d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd4da2246)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1cc1a833)) (.fork (leaf 0x13623445883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x109e0c264)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca31452865)) (.fork (leaf 0xe21a433829) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11f88e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf03de)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61d439853) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2ec4e89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11462126a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce19c31827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x4f01e)) (.fork (leaf 0xfe1dc33857) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf4de2258)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdc5b124a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x11018f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615428)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf61b43582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1541a815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x102dfe260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e61cc29833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe65c5388)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1a432825) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb355f2bc)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xeadce252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd2d9e33a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde19c17827)) (.fork (leaf 0x15226444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1328b4)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xd219c32849) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc3d802fe)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x1021e42c839) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfadee25c)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021c428831) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13583a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbc5712e0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x85)) (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c828)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1101ef)) (.fork (leaf 0xfe1bc35867) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xde1ac2784b)) (.fork (leaf 0x19e27c4780f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61bc3686b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde13c1780f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1308b0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1e61ec39853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ca1b432825) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023fc78881)) (.fork (leaf 0x1ea1d432855) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xba15426845)) (.fork (leaf 0x19a2b44888d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d21a433829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758730c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12222408809)) (.fork (leaf 0xf61cc3585b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfe5f525e)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe24e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11562326a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d8aa)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdd5b324a)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd219c32863)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x110619268)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61bc3584b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcf597242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x131832)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2caa7c9cf3116513e467988b269f1f3cc45924f359e6a2c427c6cf35161d3e2e79a8b0c9f133cd45854f879e6a2c227c2cf4b16013e0e7998aaa9f033ccc5544f7f9e662a9a7becf3315493dee79f8a889e733ce453c4f799e7229da79dcf3b14d53cbe79d8a689e8b296c7a28f2f14993dde7a28a489eeb24cc2d94f73926616c27b8c92f0b513dbe49785a69edb1c2c4314f6b926e023c7b4c3cf01e13d9e1838f009ecb250c2588f6384be0aea7b0c0f5126d3d7e6168c2f1ebb1c3413089429eb7303c7878c109eb305cc49d4f57926e03c46fc80f69eab229449d8f538092250a7a8c06f00cd3d3e42188451e053d364a082a91c060ac275ec9390cb2273c32b4f2b95022a0c792c5cb00fa2512793c5d3012624f279acb051e1a2c1a798cb2116463cb649d8147029224f431189469e532cbc78a8b309e6f179449f4f4995e22bbc561898715893d0e56c80e515b53d2e7a58aeb15b22b6c79e8f4b1e823ccc5758f4315362aac55d8f4b1e663cfc5758f4315da2b445698ac3158a2adc5548f4915313cf64c28aae9e872b6c56c8a9112fa2a4a7a5cf4b1e863ccc5568f41153e3cf45478f3914fe3cdc7948f2d1e623cd47938f251ba637445074f259e4a2872793cf2714553cd679a8a349e633cc45214f2d9e5a294a794cf2914c53cde79b8a709e873ccc7a08f3f1e723cec55f8ac1155e2aac54d8a9d15222a4c5458a7914d63d0c7978f2b149629345238a3b1d7a28e27a1ca5b14aa295c0758f429e973ccc7a08f3f15aa2b5c5618ac51e8e2aec5558a9d1e932a24540897515053d1e5628ac313062aba7a2cf45146e3c2451c4f459e5628ea7a1c5fd126d3cce5508f1315453d0679f8f3d15193cfe79f8f411e663cbc7958a5d14be295c5258a4d148e28ec75d8a389e833cec5364f3f9e7229ea79ecf3d1e763cdc5374f3d9e7229f279dca651e22299a79cca731e1629d279bcf291e662982794cf2d1e522942796cf311e5a2902798cf351e6228ca79acf351e6e37446e78a0c9e6f3c9450d4f359e4e28a2799cf291e5e293a794cf2d1e5228fa796cf311e5a28c2798cf311e66373c6e68a0a9e673c9450c4f319e4e289a797cf291e5628f2794cf2d1e5228ba796cf2d1e5e37346e58a089e5f3c9450b4f2d9e4e2892795cf29145a3cac7968dc91b8e2812796cf2514253cae7938a209e533ca47958dcb1b92281a795cf2514293ca65118f279262287a792c92d14213c8e00489cd00153c8600489cb00153c7e00489c900153c7600489c700153c6e00489bd00153c66004899d00153c5e0028965000d3c560028963000d3c4e0028961000d3c46002895f000d3c3e000895d00053c36000895b00053c2e000895900053c26000895700053c1e499892f12a13c16498892d129d3c0e497893312993c06496893112953bfe005892b00113bf6005892900113bee005892700113be6005892500113bde005892300113bd6005892100113bce005891f00113bc6489800a9ddf22e40054eed916e002a775c8b500153ba638880069dcf1c3c0034ee58dd2000a771c6e700053b86372800a9dbf18c40034edd8c5e001a76dc62d000d3b6631580069daf18a40034ed58c16000a769c60900053b462ec80069d9f175c0034ecd8baa001a765c5c5000d3b262e180069d8f17040034ec58b7e001a761c5bd000d3b062dd80069d7f16640014ebd8b2e000a75dc59500053ae6003859300093ade003859100093ad6003858f00093ace003858d00093ac6003858b00093abe001858900013ab6001858700013aae001858500013aa6001858300013a9e001858100013a96001857f00013a8e004857d00153a86004857b00153a7e004857900153a762ba80089d3715cc0044e998ae2002274bc56f00113a562b580089d2715a40044e918ace0022747c54f00113a362a680089d17152c0044e898a920022743c54700113a162a280089d07133c0044e81899a002273fc4cb001139f626480089cf7131c0044e79898a002273bc3e1001139d61ef80089ce70f740044e7187b60022737c3d9001139b613b80049cd709d40024e6984e60012733c2710009399613780049cc709b40024e6184d6001272fc2690009397613380049cb709940024e598466000272bc2310001395611780009ca708b40004e5184560002727c2290001393611380009c97088c0044e4984420022723c21f0011391610e80089c87086c0044e418432002271fc15d000938f60ad80049c7705640024e3982ae001271bc155000938d60a980049c6705440024e31829e0012717c14d000938b60a580049c5704940004e2982460002713c1210001389608f80009c4704740004e218236000270fc0a70009387605280049c37028c0024e198142001270bc09f0009385604e80049c27026c0024e1181320012707c0970009383604a80049c1701940004e0980c20012703c05f0009381602e80049c07016c0024e0180b200126ffc057000937f602a80049bf7014c0024df980a200126fbc04f000937d601580009be700a40004df1804e00026f7c025000137b60028023000d37ae0028021000d37a6002801f000d379e002801d000d3796002801b000d378e0028019000d378600080170005377e00080150005377600080130005376e000801100053766000800f0005375e000800d0005) (ReplayFast.packedGroup 6 0x2b6c57e8af113122bba79cd13f159e2b347a391439efe2aca89fcf7f1f022ae27bfcf7f227e450c79c8f3b22823d128a1cf2b150d44fe8938a96a283450489f893714aa16bc52b5141928624ec52b804d14a944fe52a90d114ad44f66008f19180544ee61d8f17187944e66248733189544de89b89371a120f5468351379a0e411c68451359ad242b46b55029a05236542898d92a05340a44a44f7b9b6a3c846db51339b7a3c8c6df4f839f022af47c191271e822a6a7c0cf8122663cac7bd5133a24e2a62795ca811e5624d403d8a82a2632cf449f8643167d3d7e6178f5f128e098c616512f83a624f2896c3e51fc544ae5dc81ff177544a67fc88cea24f2a447938a92a24b01c403350159292235446b879f2029448e49d81731c5e05da890c9410b421ffc812511f9e0e3c4c782511d84b20a3c11a511b8dee1d0a88cc8051006255288bc6ad0d563f0a889cf0f0506444a88ac88d10f5444e11e8234a22322044fa887aa21f35342318d4ea21b0bac3bb8940a217251c1f38453088144264a2910913ee1efa884c7b91289441e17682e31e09441649e90bd010e3c12881ccd319aa41943ee8944a203252446789f711a93d9e1818f66a1ff077449e50fd9c1a38440e050fb9c3e38640e050f989fe252287bc9431f523c1401f8ff4a1eb25244838837119d43ce1ac8e5f06bd43c649b88a51eaa3da44a150ef84be10f2876c82f10623c0a875c655127143a64a183cf008a0aea873c63b127d435e4a081e103c6079c78282df21ae254a872c18f03223c02870c94105623d3421684251cd64382871c03301b1438671c8f04a1bf125c24e8952a1bb036c3678938a1b73ecc782803301c1436628c81e70385435e4a0849705c20ac286ac19100cd434e393872d1e054346025893aa19f113c2288f04a19b101c2028f00a1971df43c08f06a193251437d87f50f16239c86050c79e2e3a3c7468278a18b3ea415550c3808e0b02860c7bb128942fe28783ef0a0942f60e981d91c6242ee0f28f04a173223c4498247055142de6a6886d1a9d42d63ed87df1e0d42ce85983ed10f142ce43c883d128d42c6444871d10f542be0e08971038942b62518891128142ae49b808b017203da854c94704ae113c853c447131e110281dc2f320754296408881912a9428e12b837706b542864a288cf05e640c2813c535204d427e07d8f071e2e3eca84ec6670cca255284dc93b1286412c25b902f057605cc72e8e2f1e093fe63d08ff8a1331a0433f90978e363c0a84acd9b0a863672814cd931b2a40a44768944a10312c484050938e3a210c43d50918de6147418e508f931a05e2846c6bb12a9422e41d88391e05422638e873aa10f0afc4a1508596e62e12841cbb903d22eea840c25f058d41fe37787bea0fb03e449b5077805e41da83dc7c1128941e61f79000a0830f9c82050779fd624fa80bc8fd202d41d62348952a0e724ec807898f1f9d41c64a389091f8a41be43289ef10d141b6319906b8c2a1832834cd7d1e3a35fa833c3ef0a054196669836f19a9418e49b820b01f5418607d8936a0bf0bcc27e505d91fa2414806505b926e25e407a4f2781223c9c49b5059994e32ea82bcd131e363452824cd9f209141561fc84f8a0a726dc28050518d4e24f2827c3ef09f541362f1893ea097250c25b82bea047408c6d45049a046369a818d0311289411e40f83d11285411648088f912a9410e38f873aa083143c281503f8a06265c27c503d90ce251a76ec9390caa3b74329503b8a1e13f281cc943096e0b0281bc515032613fa81ac51509fd40ce4a48533200140c619089a3064540be49d84b71f9d40ae78e902aa05b35342298d4ea057125422584a509a140a66c9851f1b29409e0c98504a04b250439d89f10e71408e6d18f1f1b4940862588946a03f223c38b863910f94076346868b1e05406e7e288cea0231e74808501992821dcc44a873ca02f24144aa50158d121a1c7814fdf9e5a073c7ef50138e2a3ff2808c79b1e05403e0be893aa01b1dc43b98954a0173d744a34fdf9fbe24f2804c429134610aa800c94903264002803cf4f110940164a1876513e21d8a801c93f0c721b12800c5110a013ffe22189a908893ff63cb88130fdd3fee49e868312121a727fcc79f1e053fde38b887c9feb250c7f989a7057d3fce16189429fe31a0c4a44fef9e3e15427efc6831fbd3fa649c86cf0c723fa27f6c4fd12913fae2f189349fd324e42d0888f0ca53f9e140827b1e013f964a18f071f861bfc3b54fe3884a10b471c844f1e093f8649d814509663d627dac28b1f693f7e49e890b0d393f76786867d0c2618327edc14508793f664a4867d1faf23ac4684fd58cbe19947db4fd39e1a184c31a860c9fa30db41b48f049f9f05dc49d4fcd91ca226c48d4fcb9e4622ac480891c9f931d9c4f7876a9f8f23544a44fc5907e21047814fc38eea1dbc7834fc187ce14127dfc53309f13ef6407881512a93ede3e88fb69f771fdc3f889549f730c3c1888f009f6f1f547834fb5850a3c027d9c0ff02023c127d8c4f91f5f0c341858f009f5b1da44a14fab86020bfc7804fa985920b3c7824fa79b8a37527adcf5b18353e967ad8c189f473d6c60b4fa19eb630527cfcf5b18253ca67948b3a9f3b3ca459c4f9b9e522cda7cccf2916693e5e7948b329e633cc45964f959e62)) (q (ReplayFast.packedGroup 6 0x35ec89a8d70a0d341a46c25141a28235e489a8d6ea28341a46c14f779eee35dc89a8d6c9eef41a46c04f2f9e5e44dc6884f2fa0ae34727bccf79226e343a7bcd0571a353cae79591371a153cae82b8d169f133e247958f5f18713cae89d8c469f1344e462a4f919f223e247af8c369f1344ec6224f91a272314a7c9cf931f223d7c61a4f91a276310a7c9d13918a13e6e7cd8f931ebe30ca7c9d13b18813e6e89c8c4e9eb73d6c7cd917d17fd3e6e89e8c0c9f4b3e947cd917d17f93e6e89e8c0a9f473e8c7cd917d17f53e6e89e8c089f433e847cd917d17f13e6e89e8c069f333e647cd8f8b16363e4a7ccd1311689449e8938f991f223e2458c5127a2622d0a7becf7d224e3cac7bc8f2f1eee4502939c5a3232624d2938c8350c2e19f48f0526f99fa33ec9378cfb076233f2937c7fb1289411e82383d5126d427e2e889371e4e173484f50bda17a24f27d8c9490a623ec286acf0b01124352936cf0d02c204fc093517799a633548819176a4d73c3c39287030dd549a6790891aa4cf3c2c03680669fef223c7fb516391d223bc4759163085945b64a3853122d94476787911ca4cb3c2c055808900cd498e2f5893ea2ab23a48aa50679292143c833503ba0762522835cf0d20d54986785808d00cd497e78590d4a4bb3c3c11e83e904693c8e791891ca4b73e1436f52599f0a085292bc35f13520d8292ace0f1c3a0d72929c36312f60d72928c9dd0fdd493e4a48501137613f282dd05b20f9493678980a8a49714044a4524989f22522923c5031291491621e8946a4871a9449e52418d4224f291fc6a3127948f634f893ca477196c49c5239863a251291bcf0f0dd548d678e88baa46721ac4a3523190ca251a78fcf1f122948be4318946a45b1d8c4a1522b9e4215b2914c0db1269489e3df8944a44b1ef44a24fcb90323f2a911cf0f0469488678d8822a43f1d0c4a0521d8e82250290dc76d128548663b58942a42f3c34093521586362512909c31f128948461908944a41f0c944a2520d9e360f8a905c323128948267858066a40f035449a520581be24d2901c0d71269480606c8934a3ff037449a51fd855225028fdcf09005947e60bc893aa3ef0a9c4a051f59e2e09e28f9c43f128d47c62238946a3df11144a351ed8886251a8f5cf1502bd47a678e84d0a3cf05d449d51e59e22018a8f1cf2d126618928f0cf0d0c19477e0eb893ca3bb076449e51db83aa24f278ccf19044947660ed893ca3af0af44a151d5856225028e9c2af128147461558940a39f195c49c51cd8ca224e28e5c659127147263298938a38f1cec4a051c59e42246a8e1c73f128147061628942a37f0aec4a151bd91aa25228ddcf23123946e64678948a36f1b1449f51b591ae25228d9c8d3129146c64688948a35b03cc49b51af81e224da79ec4fb1291450e79185769e73115422c8952a32700d44a085a512713e2e7c5919315f22bec5788aef1e923ce48c98af91e922bbc5788afb0c062b6c56f8ac922863cdc5574f39926a041c49b8ad915be2b248a185ed155d464e8c98f3915b62b6479e8f3915b246bc8c991ad22862b2c5588f7d224e3cac7bc8f2f22823ddc5228969148d46be79c8ad9232624d45628ac9235a450a79ecac315923cf48a151ad81622aba8d5c28f052a3c028d4c94912121a0c88051a7928e14f44a381451f01469605d80b71e01468e49d8161027e3d628d0c9370416010c078519f85de3f44193519d87e63c028cdc0f7126d46664a182bb057e094c7038f04a32f22044f98878a283450452c4f399e722b8a814d0291b3146568148d96a3273ce45724f2b9e562a12893d1271529464644e8880a1af07940f189411e0a090c86b82b0a31f24f4047820b225d463639e8940a317221c4469016a313070c4c581c6a30f35cc4538d74a30b320c1688c84a24b3c2c17e9124a3072ee43588bbaa303334c3eb8cd4a2ff1d0c44c8938a2fb2fd47c28bf2a2f72f1c5e48bb917762eb44cd8ba4a2f3320c3bb8c84a2ef1f644aa51758d3a24f28b9c94910e623428b8c2ad128145be49a80d7130203528b6c25f088d45ae0a28444a2d325048b3c2b112ce0ab28b2ce231c423d628b1c2471289458649e81db225e111470890cea1a343442d78936a2bf222c8884fc992863f2422289a90885446e7e1911b1e0d45760bd893aa2b73e1436c893b126e12f40248f58a2b3050449d515791ca237c4aa515591d623bc4a282470849454e123851d084945463e987cf12a93efe7df8948a29f090c2278428a29b24d406f896701b5452e123850f084945262cd873aa28f18d431e8f02a28b245c2d54f85927e3e14109893a9f0b1b7449b503fa07e25227a1c131215d3d1e30a89389e670b044a14f418c7e19047814f3f87de126c2124f4b8882251a7c0c4bd21dd3e0e22690089e6b1e343c48f029e6324dc7b0897b01f53ca61b5836712a53d1664182dd190944fe89f8f451e523cc47c68b1f1e6a3e0c7c08f4b1e7e3d047998b0115de2c0c5578f471e862abc5788aef15022a0c05e85f512693d0e5448a9d1e862abc5788aef15222a4c07185f9126d3d0e5558a9915522af45688f4315cd3e067c08ab71f0a3d245664f839f0a3d247c18ad115d23d2c5814f45a2622d2289fcb4b16b53cee8988b469f1b3e3479d8f3915d244fc7c18ad29e772bfc79c8ae315b2) (q (ReplayFast.packedGroup 6 0x4ebe4a38f4b134e47ba9a5c59f26964d4a9d6c9390c32198c8e553ab9a5e35029d4c937011e46ba9d3c07303e646229d2cf2722e94e8e29f853123654e865c78b96a73f3d741b1539d8a2214129cdc77526a54e6683e90f31f654e5e0808936a72b451c9bd539390864e2a9c8cbb90d7a2eea85accd3216a335276cd23f1db245d2791c8a91e454e3e447887a9d9f41ec76790c0a71b0974922538b8dde48da9c4c4bf12754e1e041924ca70b00f48f35383983a093460f5381920e15044a3537f99f64bac67e537d983a4b6c60f535b889a4d6a9bdc60f23c14dae354936aa6e34dc44a353799e0e446c37b937793a648729bacaf115de044c08c8f04a6e74784781537184ba429a9b7c4bb22854db60c491e8a6d71abc4aa5369999633829b3c06924114d9673c89529d8f472476391caa6c7221c4468954a6c3451c43d535f8e16229490d535d9ae612fc6ba535b8896254a9acc7010de220bc91b53578d5a3c1a9a6d34d128d4d565cb8baca6a725042cf9351911e4d3e8c689eb23854d3622584ab23dd4d2e76590ea9d931bec8e38ec9243d4d2628a8f3ca68f25042d08899238d4d162538492a6873a044a95341a31e4cfc796922ea67f24f429e8145231d4cf605980b51e014cee96d8249128947768ef898d23b94ce6298853f237146ee45491baa617143c9855337928a09141b4920ea66b252429a903ea5c33f0c35b92e0a66706640cb92e8a1ff24f40f1813921fd42468488944a6630f1c05783a0a0df41bc4a3532f8c6e18cc781532d87d60fa4780532b908e2524994c403107a251a993c141242d4bc618380b325e14c968e889a123a54c8e49e81e5010e477a98fc9450b8e23dc98f52f5a34a4bd2990c63320d54c7e4a286fb25ad4c76414882b1e054c6e3789236a237446c4a05319a0a2277c91f53178dde49aa983c829260d4c5628f850f23654c4e7008e0523fd4c460bf81851fa14c3e78090e524d93c967928934a1ff24f48ec897f21fd423e49d908f1f9d4c3628a930b8a3e46c2984c63911162212983c6f524d546761f8919ca60b251c484893ca60708ec911530184ba488a820d041129140de81b8948a5ff06740cd8f00a5fb08fc91152fb827e485a97cc40107fe3c0297bc07924714bd61e383a0a5e718e44479110a14f429c4a352f1811a01b492f515f8c72457a977c94911ce20b48d852ed8062058c8fd52eb876a20244a252e9852e0a6478052e793a224d48c992dd0fea480c972c07912894b8e41988351e054b8680686b31f854b7e3809236a5bb4b743fd83b112894b764008940a5b7092c37e8940a5b333846719065198e32a465952d7928a1fd48604fcd928e113429491f09e431ff479086d31f994b5649a920512e64802969c9470a7a050c92252d180ea48a2967cd2d1a854b366968d3e9e57348c67f8f2aa597336467552c9a5023322963ccaf19914b166578cc2a587322464f5139a27231ca960cc5d18e544ee62e8c78a27b44f489d4f51977e2f4a93bcbbf17b149fe93a8ba89f3f2e4c5d44f9b97262eba7c3cf8717093e865a88b66a26344c45b0528396a22d82944d287251233b2943d285250e336a942d281250a3312940d281250632c2940d17d250232828becf5f22fa322a7afd1391ebe31d289cd1391f423e6c7cf8c24a27344e462f4fa1a4fa3e8493f8beaa4fb49ec93e8bd4a4f749e493d8bc0a4f349d493c8baaa4eb49d493b8b94a4eb3e1c93a8b869f0f3e3c7c38b749f1f44c47c78b629e173c2c6ee8fab1ea144c67cb913116a54afe6ec8dd71e1201147f3802ca23f0bb43bc877b05c6447a836cf0d106a1a2c8364fdf9e4e3e147ef52bd904216e295dc8b10c4d40a648c88ae9ef724642db5135922e19ba7bfc565042d3e2e7c58f7ea24f3e2c56f9127226a2bda7cbcf8b1f2e3dec5705069a0d240a2947d069251d4a2e945928ea57335246ad52b79a96356295acd491ab14ace6948d38a56334a469b52af99ee3cba956ccd119cd4aae6678ce6a553334467252a7999e3392952cca719794a8e63f8c94a543320464a529f9902325a94ecf8918d13d6e5ef8f5aa5372f847ad5299976e2f2a94bcbb517954a565db8bcc9f1b2e345cf513fa27e2df27bfcadf1f2d3e2e7c58f7f15693e2e5588aca9f4f36b47d34f959b563e9a7cecdad1b613cee6d58db0a5274a4c5b4513fa52644fc5b54f999f322d52949d2931e763e747ca8f8b1f1a2c72949cf9916b14a467cc8b569f4f36bc7d350239b42408a814cd9120514a3e6c79028a32b36348ca528d9b164652834cd6720d14a2e6b29068a283358c8a051379ac245027bbcd5f1eed3cbe6828f2e9ef3340c7bc50579a02415c89b8d0ca0af415c68c528999ae4a1e6609285995a4a0e64e9281990e45f66388f5fa272316a7c4cc2b1f113e466148f909f27309c7c9513b98463e6a89ccf9f227244ec6108f5f186144ee89d8c3ea27344e46264f5b97e23d6a7d2cbef1f493e8e5f68fa2a27b2fa47d04f9fa4fe3e7c89e8be722fa2fda89ed13d180949fe5e8927d977a49ee5d39279972249de5c1927596e23e1e5af8f8fa2622d3a7cbcaf5224d44c689a91311f2e3e3c58b8af31f0d44c68988b40a26b2b747bdcab1158d3df65238f7ca26729147be4fa79f4e44cc7bd8dbaa26744cc6e14fa79f4e44d47bd8db8a26b44cc6e05069a0d2) (ReplayFast.packedGroup 6 0x485c71a85eb127647e48ae896b126d532e024909aa99304b421254c7a6761bd491c54bd8e364c6aa52c93500660ebc8ff54958e124912722c3af2905531649f94c51c423914341893d24da24ea722ce211c4e24fc2f189351c8a52544a38939127e17c478685ef1e061cbc42185eb126e178c49a85f306d218e4a5090031fa23ecc7c294a51e6252f47aa94c2a98b53140b0893aa98b04b490b54c3911e2212a60cdf71e613916710893f297e1b2c49c54bf840a06faa5ec94105d20ebc01991d0a96f24fc2a9855909d613c423b846f296e485c1b594bd1d46178c2f985eb126a24dca3d94bf1c6a39147e88dfb1e6152fe8ae8209127552f624a8f28a94f38046fb91f89cfb39d473e8952a96f52847e894b7092a529aa5dc7070e1247c2a5cc0331e0952de7f5893ea96b4b743fa9238a96717c42f79096a9633c0c7e28707295f1c6c91b54ad8bc617cc98954a1826624eaa4fc93f0cf63884474949f11b23f4409b94a0a957178c2f9939724094c16710926d02824c12a54c03d04163d62a53cf29022a529649f85f30bd624dc79494a5007a24eaa52cf31041224eaa51c5eb126d528609a9304a93f485c4138947026e3f42a4ec90b120e52729cbc5e30bd64e5c49a549d928e515449e549b9e623904794549982563cfaa4bd49700f224d2a4bc5e3127d52566ec8ddd29124be490b54938be23fe2a48d4851eae43cc782548f816217b449b548d920e404446c548b98da250c6468c8f22f231649605489828224eaa43c9092371521649b80ff010a466a9a2c4952689520e4a08247093647f2a40c94912124052a3fc1bf1c6e070aa3ec94104824752a3dc103020a254a981c2f104ba4c0aa3cce6d1e0951de49c861b11164722827c9490a1e413a868c04d21a2250aa3ac49b22a5406e4a48909203551ce1d283af076a1fbc38a8940a8e33e2c7cb93f715b14f5628893d4a8df25048fb89ad23a551ae4a2946b242951b64a2807928621474a35c9b5247151a628a9238a8cf4b74823838b0fdd51967248e411f9d3dde78a8f069e574b8c98d52afa67625029bfd45b26fe48da9efd3df255d44ce89993df1e55461e8c38f76a0af4f7c82b5291a6ba4a4289ed37d22793e4e9be8f92a4f74d747be927b17b13e469be8f90a53b4df494e4f99a6ba3e62949d35d25254a067be937d26ba4a046614f5fa6ba4df47be8f5ea2733df49ae937d227149fe9ae8f7d24fd49e69ae8f7d24f14a167be937d26ba4a128becf7d26ba4df48be8c9ea2633df49ae9130a4fb4d747be927ca8c73df49ae927b17a53e1e9ae8f7d1f0d3e3e9ae8f7d1f1d3e5e9ae8f7d1f2d3e2e9ae8f7d1f1549d69ae8f7d24ea2eba7c6d4111f194b269ae937d1efa4b22945d187251541a68c39068a51f461c9475141a30e450289bd187226d4ace89992b2a56344cc9584f79a7be3de2797d3df19f23cbaa30d1331a49517e8998d26a8bb177c2f08f02a8b74b6c1268944a8b314e425783cb041e15748a154578bbe17847a754558286485aa29cf05219e09142135451928e05148ec544fa1062f1aa26c937079e466c7b0808b008a3c02805c2632015512e381938aa8931e443c98f02a88f12cc0a08f58a88b24dc057919aa88750d4a20ce651e0950fe8f38993201d50f64a282ef1fa240c288fcc83223e3212a1dc94100624c92a1ccbb903fa2eeaa1bc683200550d61b8837912a550ce14182891e0150c64a280790a3a4852a17c9490d06242c8dc542da67214f4a15c683127950a64a283a52061509e578860315dd449e4a28cab20ca449aa12c93d0a7a05148ed54239efa4d745ae8f86a8430b2c1668952a83f01e403d90c0a83b24d4900897123fd506e63789431922324ca0cd18518ee315c6305417a0464a348249412a82b3d0443c537f8e261c647815361911e4d82937c71710fd4e0e436845f128d44fe3678079126950469ae8b4b282244fa899cd1f265634829aecb1302622c528c3d187128e4d7449d4f7d92723df49399132a6fb4df49c18944a7bf33f467d93df24de4dfc4a053dfa7be24d2a09cdb31f4d50467cc9292a81f383c70692289f8f252448488371f8d50364a3825f281712c49225409807641dc8fd4f819f02251aa03c9490a624102a02c4bf096621f2a01c3ab0766254aa00c3b907414ffe9d993371e094ff6484883711b14fee25f84b311054fe612b836924a54fde578810715dd4fd649a8451089e433c7d9907725a94fce1d283a09fa73c0c84586211fa54fc641688d8a7df24e478191470c263b1a9f6c949121646ca9f5c90b0a7e0d8a9f4d077007247ea9f3c4b309253a5621384251d2a4d6a9f2c941112246329f1c23f27c13b9e8c68ee7238d4f8612d9222a7bf4f7c40683b112814f7e4058944a7bb433c7ff53dba48a47bc12b8e3d1e094de64a08fc326f14f664a08fc31e0e1be490f5377a6ee487a9ebc2d31e094f562998504a7a702049b353d1892a254a791c9031e454f3e198832f214d4f366aa8d57205a34ec6a053cb8dda48da9e4c32f20614f1e5b6818b16dd4f164a3813b08a23ffa9e1cbb90d722eea9e0cb5d2505449e6598f49998e33727c5cf8b1e92449a9dfd1930b42480a9decc8d2777318463b53b996da198c5b753b7a452480c92a8dff1e094ed69148dff24054ece4a2807506da40c29d8ccd306fa33529afd35f1285)))) (q (q (ReplayFast.packedGroup 6 0x25141228e40a68713ac2788f0d127e24ec9938947107e4d0c2f88f029e4b01e479292d6a68717bc49f51ada35e26048d6532782c24c9aa6ed2dd0fea4842a5bc5f1127d539e0c2935aa46304b49188161127548c691884eb09e2539c41b8946a463525c786893f09aa13ac26f84f109de524c2f585f10bde24dc78194e52056250c91884ef09be525c49f8f0d292617ac49b85f10bde3c0c27584d529ca40ac4a194b70e5e48da918d25329b6538c12f808f128e24f4484893b24620584a6e8f2d242d43de4a18e671c7e3a347d48fb31e0a43dc01f803307824d0c8f254df9c96254aa5bd0210e0e45644a354998d064cee48588d8a2e3250449e814328aa47649d7924508ee38fc7308fa922e23c12a6ecf0d1e0640ac4a18e2120421cbc91b5021a9c652543839020a9c7402c929502b8e4a48dc380870524a553962f88f0d0bde3c0c2f1893528b6390437a812d25b5536e1af89a506b939064a2920f12e6484a8b3c67b0d06459a9cfc707273d47464a283af00f24842a4dc3cf12854426024904aa1af435c4a0507f811e0d7aa65c93b29963d764a1893b008212dc8438e09205d430601f905aa2cf459c49e4f2580f63c92864d18f1275435e992803321ad4c5e33d88eb11b152a6a54893aa2e300cc8b84e718d06242446c54899e220ddc78254e7a2b2485a862c94104fe4312a4bd497128a1e2c786893f09aa137c27884ef0bc617cc2f585f10bde24d449b8f0329ce52247e28e71262e250c8648f2d1c4242bc71890c1127a1a0c48488d911ce1cbc96d92370e0e3d741e7893b06b2012479391d71ff639a47c2907ea19313c4275812d242e058449d507f9f663cc296dc6ef25b63cfc4a051678252078c85753439c964d0a98bd30724d64c5c96d8941025a3cfa738c9370f1624fc33d88eb11b2242449e90c1231e24ea860c13f1275527e01f907ca913539ca4b85530ab2135427584df09e213bc4a3948908ee527c0a0893aa93f47bc2079216a913251c49f85f11e1a17bc781948925c6527c0a0893aa913251c49f85e3126a522403d90c1028224ea860c93f0bd6251c49b91ef1d16433c22590c11c4624eca6794ad030a39c2860d21702c224eaa44c947127e17c478685ef1e0617ac49b85e3126a17cc4a2878b025a10ac2128e6d1d16433c22592db291211447d98e27248a430447590af22ce41fc8649108a913522490b549f928a1bd43c59245281a402c4a18725246d39c67388952a44b050492251678fae0dcc19b832f12a6390ca4850c1926a430496b90c9a5ba2504795c0332839539e49f85e3126a525c2a9855909aa13ac26f84f109de120423f846f29ce01ec79585f11e1a17bc78185eb0bc624d42f989450f16432497186f511ce25048b390c1244a4b743f2923720160dec1b9949f24d6526aa4fc941126e24d44a3949f094a3c147d98953006648048e88e4129b53cae79585e3126a01ec2f88f0d0bde3c0c4a2878b1f8a53942f885ef1f8a3c3478189450f1640aca7189450f1617ac2f88f0d0bde3c0c1bb837306f63f142f189350be624ec49b84b70952250ca3d895324d60824a6e933b0dea5262a6ed4dd1e61539683f894129ca4b7487092db24d6250c25b893a9e57251c0968f2aa9cf24fc2f885ef0bd624dc4a2878b29ce52dc4a2878b127e17c42f785eb29be24daa5bc93f0bd624dc2f785f1128a1e2ca5b94cd0cf623aca6289471f8a2364484893d026a023c90b8e3723bd52de49f85e3126a459c2f88f0d0bde3c0c2f589370be625143c58f051f6600cc8a691ff1ce24b74a5b837b26ca129c73d84a51286251c7e2926b267645c29b2c20112a552de49f85e3126a00cc2f88f0d0bde3c0c2f58937128a1e2ca5b936511d641ec99d842d084a45c47458e791c4238248078952a9cf537c4a054e5a44e4cec0968424a0ff25143fa907ea9c7250438d938aa9bb00f4782502b8e06250c25b893aa937250c25b893aa9b737f47984f2ba42e10cc21554e19e223c1aa4fc947026e485c71c8f4aa98b12cc49d536584024d92a5bc9450dea239c83d5365825a07042158e8f26c9459e7328e6922cd525e786893f0aa6156426a84eb09e213bca4b94b7298a1204a49949f127e17c478685ef0bd624dca4994dea93f2504a6b8fd1299a527c0959216a9ab250412390e0a9b31c1c91b549f9c423f44a4f8e330855537e7868f030e3624ec25b84a90966250c4a387031f8a534ca25937f085a48e42128e6d1d1639c47108e3912a63c140c2900f927600f4104900ea94323a446c54c5a96e525c2af893f0aa6156426a84eb09be13c427794c5091652847e894df29423f4449f94d90bc65352a6cd4c512725284a6c8fd10e663c3449f94930be217bc78194e10bd624dc2f189351fa24e5c2f785f10be60da444c86f11e56402ca6d94ad276e47fc8c98df71c06471ca4d87f523d2105ca3554e1a9c20c4ca2d85eb126e4e5c2f785f10be6178ca5693b523fe37dc701949b2056251c7e2926b246e250c80594dca9c304b421254dfa9ae2502a6ec3cf23ad536e96e94670fde487c3a38943007e0b748eb54d99fa224fc19f83330be617ac9cb8f57126e41f44b5893aa9af178ca6ac5f3272e5292a69c833297952563839494a3b324f48ec897923bd53460248936a99f24ec8fc896b22b9533609492171c620702a50c93f2942) (ReplayFast.packedGroup 6 0x565e44189e310f13d5e49b83c71ead3e064a38f81097a097c4df91f2ab2b332c6a28ce12ab243daac9c6ef1e6a48daac8d5312b1f337466f9181197e4b12a8fc2f70f162512a24d4492a3d56366a89140ab0b1e2cac2558b830206247e85589977207e45dd5587928a482c4bb920eab0b239c7c9529592921444a865329928e14c49948f80a5334a6494a8bb917762ec45d2899b17454ace6ed8de11ece09641e183589f2725248d889e92369517e2f385e91e9d45868b089469e5f3cbca2f52b19e5e4ac27d1cfa31f254a4e9498b7aa8bf517c9594f89a8be34d282bd05719b233c2944d13326fa3df49ae92889f233e449be8f8918d5560e7c88c66a8c33e446325057a0ae51827bcccf51ef15606261893aa13724e410286d512694f6e9ed89469ebb3d7484d53e19bbe4f82a8fcead2a3d4abe757884321a64dfc9579236a70f37ac9c3557f926a040491891fe9cf346ac780919d1cf151461e785dd126d4c5e3c59316aabb4b74aae4f6d9eda251a97bc9450a3a4bda8e8c52123a14b6e37a92daa60b38a49825381921624f4483938128a150dea1b893ea8971c4ca25544782c2511a9c9c71d27254d6638e9358aafb126c85689390c724442848c6ef212155ee4a488e7104e234292fc2f50d06497c046893ca4bf1a0c49e807124bd4bb614592ecaaf30fa412e92fca2d7251c299916aa2ff45fc4a04f0b9bae3c2a7e9ceaf1fa5537e1ff94dea6070a141fd9302aaef1de4883877b1eed534e3cf94d2a9c311b4a70557587e20bc411f911ca64f0ff4993543fa87e24ea791c81d1e454d3e9a78940a2270fa4181825d222555ce4a38e5d1cd610faab8c6770c2618cc8f05325a64a2502983c789260d3e869488fa0aadf0bbc1e1825f06c14b469688934aadb24dc041919aaad71cc43978f02aad3241c8da556791d646caab2c90b2365558e1fd83fd1e01558633d91b0aabf1c2c4a3555d8fea1fe4aaa8940aab71bec4a0555999e63de27ecc949108a3f62aabc04723f5555649a803123fd554e7a791b8a7c34be49f053eda7da2522aa8c941111e16848e353ed8f0e23ac33a93ecaa971e1caa5554f8c2e4782aa6c8f52389552e7a788eb0cea4ceaaa4cfd31e05551e1fa83f71e0155161e483a09fa73aac75386731fa53cde79b85e3127d3cde4ee8937291e24ec8238deb1bd224d47d980852a85523ea478f3712694d1e37d9346aa8724dc8cd896b20f94f7e9ef92b0aa831c7c4a0553fa16e251aa9ed51b2a42254aa9dcfb324514346868893aaa7324dc8cd896d20c138367068e11038554de49a8073229954d641288a5261154ce66e9531a8c233bc82b51dd9bd6378c49e90bb01064772a97cb6d031a2dbaa96d1dd127954ae70c8e1f0385385670a8e1b038554a62598946aa4f1a0433f8f029dbf3b7c78355259bd637a46f190bb270d548e6f58de915e22bbc9ba8109126a509c49b552199064434642551fa1da547637a92369dbb3b747e14e979d323a5c8cd551b990a320c16b82e72a33250c8bc8940aa2f320c4d98c84a21b443416d8942a5974b2c8995515926e0f3c024907caa271e3c1798944aa231cbc7a050978e42425aa87c049127554364a48f3d1372492aa85c5f10bde422aa84c93f13ae46daa83c94708a204f49d74f6d914a3db2a82d35b0222045c86755039cd23c12a80c1bf1c2e0712a7fc93d1746460ca7ecbad178553ee4a384b323da26a471b5471926a2b14a3854f98fea2502a7bc9d90fdd53d67a794f38e5e48da9c3cfb3270d42ee0f190baa9e3145428254efa48a39848f750d7929214cc0c9924ea2b71e543cc8f02a2b345648ad54df85fe08ec13d93e0a91b00c48fe512d8a3a091489651678206041479c8fb2a7a312649e8517b979245ec5d18baca0430bcc29a90bea9cb250c79989a5210d39e612c82f125f945c61fd9300a0eb4f0c9c88f06a21f35346a7910f20e9403e23b846f1f9d43164a0849b21894d960459208a46302ac0568f00a92f04b427784f109be13ac26a85590aa624fca4b923126ca403c8b88e7929ca40842f589370bde3c342f88f0322ce126c79f842b2296090c229846d08c611a44a28f051f66251c0198fc52056250ca468fa9007e431447591e5075a537c85754e188a611ac4a38f0510de53828b3c49b119619ec3419167205624f44a1812d04fe3ea421590af21ae118c23481e129db0eb44a94e799e1a524c49f51719e1a24fca49882d09de13c426f84eb09aa24fca4b923126ca403c8b88e791c423c34a0689430bd617c42f794e5126e40ac7814e799cf224fc4fd94ed1ce253bc710918f127553be49b85eb127d53b63c58945075e01e490854eb99e635147bc90f7a8be34ca8b8c4ef09aa525c9b2900f246224fc27884eb127639e49369327127a251c4fd8e710f1625141d78079242152364a1827f1e1a2364a468947096253a4a4e890b1c4e45c48ec90f7275d53a612f9252a91b39c4a46893d011e536a807d02112814d0e36688972389408627784d5292e40849729364a043157c49f85ef1e1a17c4781871b0bd624dc27784df09d61354a4b94e529261fbc810812d26854086823902b246e250c810939f22b2251a972c7f525ca537273cc8e723a139ee4cf9210a6cb24fc2f18934a3bf251c25992449c6f251c25991eea98b11744368946a99b17c42f78f02a5af)) (q (ReplayFast.packedGroup 6 0x1bd43819236ad872ee4b438bbaa50f0c1481f535d921e3db29a4c94905f64d227becf131e0d41ae310906aad6341dcb58537d99a60dcc66a51338ef23c1a944d2cb2b6e5a0e8328ca8a23b3ebc88e50b7928e34ec6a090b6a51b4a3482454139292141c293924aa8e314844738424ac97592ca385095a12a504aadad5b52c965a0c94455b7ab6a592cb4195b722664df47be935d250e33aaa11d6832c96508a961d5b5258549eeb25968324f54a96ada92a4a0b356d482c5281ab6a592cb4195b7250144e6b259683227149feb25968324fd49e6b25968324f14a16ada96832c9656dc9425131ac9644c293ed64b2d0649f2a31d64b2d06518a7c3d64b2d063e1a7c7d64b1f1d3e2eb258f8aa10b5a0c8425275ad06592c93a4f8dad063e32a08d68328222e345d052c9ab6a5a0cb2595b72591408e84a9022a093425482456c1ab6a328ab5fd68317155af6b418b88ad7756d465256b98a4214448d856b79e822212b5ac9490a0e149492356b38e1648cab58c03723f55abe4a4924713323cf29abc6ab26ad45f609a92169ebf5a0cada964b1ebe4b0cac5917ca82f42549479416ad5b420c5d156ab8a425a84a3556a9929240fc0cb8faead4f2f145c78f9ead4b37dc16356a3911618e443d56a191ce01e44a2569f92921e2c977569d8a7a575a9c4d389096621e2b4dd6832c962d2c7c35277a4ee3e8ab4cc81b2bd55a5e41b91a8a41725244749560a70704b49c1560dac1a1e2c9055695911220b443d5693abd62502b48ce6d1c7e3c126fccdf91c0a41cab47ce1d1c0e540ab46c3cd22855a2e4a4878b2acd562e636951718dd425684a958b128e366c4888d9ca12b425449e558b9b3614fc6ce517b976645ea865cfc32196250c258829104be0f0c8e05109a212250a988d3112b163ca2b44c6b103de24f2b43c1fd2d0b07e4782568396fe5a045c0544f927a2e945d8944ead0324fc3428195127959fe4a483050a6a59064a49641249159f6216898b085159ee9758940acf338147825677998e58966a08cdd2c4959d629a9642ace743dc6a256718e4a1cac781566dacda2522b37c9490a223fb4215812d1f5d59b61f7966b929214d481d548d875e5232b34cfd12425597e1d7965eaccf091c79f56659ea244f2862c9411e0a00cc8625663848e143c2165661848e4752b2fc0330565597696292caacb73f441798326acb3091c2115657875e51b2b2ad64b126e2b6c9fb8f8eac9f250c1e780492c9d594e781915b246d594629a918eac9f250c25b827f237d5936096926c9f2f592c7cb9470ac97523c55755ef97322eb4af756499e6a4942b23d46118f552be3ca94aeac8b1c743918f02a06f14d417985151fda271481b564387de157c182939cac83270487c563f8cee19e4781563d87de4a52a13cfa903e650827cbcf971f16509c56d563b928a1fd483d5639a03a24fab1bc94725f2097c91256358c7e47827dcc16102c63ee2a36c945048e51b28a7c243229e262c2164f7786ee1f6c7bb56339e0a09147f1563186da021492b562f9906441c642562d811e588ab15cfa317862f5aabbcc832aee3212b14c2f11e01589e179961eac4b54c4697562386b226d41ad4e1b9c363c12b10c3e72295587e7e893f906be58760428f04ac3748e470c920e9f4756dc7d15289ab6e4a2289ed5b722793e96adb8fa4a53756dc94d4f5bab6e3d6a7afd5b71ebd44e6adb9138a2fb56dc8be4f779eee3c12b0cc2512445585e1d78944ac2b467424d8492ac2702ec02191faac23251c12f916d1c664912b07cfaf1fd9583617b878f128942663909098a6771e5c99d560b8c423cb48ef893aac130d8c7098358ac0f14c429f91bcac0b3fe47868e789faf25243c58fd6ac0725243cb91b8ac0320c4aa755ff83320c340459266abfb04bc228842aa82732cc66692ad27be4ad494590232826412494691371aaa351487b955919c24b64afdd181197d4e865e3917b23064e82afcc83122bd57de1829246abeb24dc0248f30a23725047e1911b0b3e4d3a9c1c51d037d5316a6293831e0957ce5b6866916dd57c6641877b190957be8418bc29dbf3b1c76f91caabdb143491555eb8fea1c543f750b79aa2354c85b8d2b259953866a68d4f10e253827a2cc83190a3d149eb523ba476274c8e555e98d921b444aa55e79e2e3c1aaf2ce152a6d578e4a3940b0962578671991f0abbf3cfc24d95dd9c7210b2aedd09b28fd54960399524a817502c4a355d9906a41aaaebc947028a477aaeac1e703c2254aae9c0832a71574649e81e3027a4762ae7c943238225b479955cd9906432c64255cb928612f402491beab930f5ca1055c7926a03fca9b54ed876e53b2ae2c62123c14ff633a93fcab8357044a355c39e5a188449d8947097a4912ae0c4bd2b3956fe4a4951f237156f6290850f237956ee04783c706b156e63579240ab6f2f9484d8be2a5274a4c5ae8b64ab6b326c64c82f70f1e2512a70cd4d29c2353aac0d5812712250cad9c8a5128d4dce9719372ab6314844739210ab5f18143038f06ab5b06fc72381c0a5cf25048e192e7243d56ae1d083a90746254aad4ce5b1cbe482aad3ce6d1cce482aad2c7f525ba5374ad1ce652471568649c86cb28ed567e4a0849b047a47f2acec9470a663f6a785d2311e1541e683c8948ab37179c2f48f02ab33250c02483c9237d) (q (ReplayFast.packedGroup 6 0x21f2be5c08520f95f267e28e70a8030e8ca0057c7a0161c2cadd57c599ba3de2aa2c0af2a895f0eac18c7aa4cb067493257c19f5e4d92bdfc5ef21d94c7698e94bd1e055ef647397a0af7714541799026a0ff14d483f57b98a4a43ca96fc5f10bde4b8c96f8f02af3b24dc055979caf6f523c2f595c7126d4d5e33893570d213e564738e70ad67251c48396b29e773cec7ca57b591ce4cea7d8c5312d523ec2a7fd4ff2e2156be57895af15dd5ece0989634a06b4d244e19034af6320bc96f57af9f164a0abd6cc7b2f573244b5f57a5860a5e9281ac2fb20695ea628a807903855b8629196e0ae9f5d3c6aa57a7906219fc308861d2c695e962989248af4757fc88e5591a58e5642bd0c8271ce15e7e40995eaaf3b022c83e579b807e4792ba5cb8f172e3e6cba55799999a3382bcbc03d219d5e561e39790af27402c8535791811e550abb6d1a523414f3687b8d2f1a8a4f346a0976ca1af0f9c28890d6af1f2e3c93c96652d5a518a8ddc90d2375489e28a90d6ac771fd4b1d89d5244d5e362918509249d5cc6aea82e52e61509ea1381f128414a966f5808321793e4648593f0ac6f37746ec96369e1737746ef8f0aa8933aa47579448ab271c6c7579592a9eb3aa475694f4a5374a6c7c84f5b9eb63e4294ed29b25393e767ad929ca047408c7ce4f3ba0463ceab5dd6bb25495e2eb5d8cb8ad7f5aec65b5293a5265afa7d2cbdd1f495af65bc96bcaf1314fc4a389110a8624f28cfc3a5233d5c0e0c99702ab37566c49f50dda1364372bc3c5eb127d417e82f8948ade32294b7856c590525b1296fc78525bd5946b28893ca91b52344a0569dad3a251a81bd037129159d60c99674a9a3204c4a19047102e534484353e19bb64f82ac2d58512914abe75692aea70f37a49c3512d9bd6379c896537f9d5a3abc9bf53058bb624fab7bc82b2ded4afe05692beabff02acaff4fff9ffe251a715ce2b2609511ea23893aa7271e449c956a78cfe20ac3109320aaf30bc4abc4f73a1a23dcabacd7592d4d5a0eb419126ad23387cb48578588ca119c7d956ed926e51ecb768952a88b24dca3d9444a18324dc08090c0af0701b493257819f0a3d82bbfc5111e795df61279222aef73ecc7b050d580e243529aec9470c424d72904c07f241144f6371925aa8c7518c89e577980ee4932b92d7251a993e8e3948878abdf2f0c93b5759aeb257bab98d731217549ee93d8fa2aeef204c9af57758a6a43fabb9c50f2a195dc68428f9aaedf1fd438f87eeaedb3544834d13720d15dae49b948529223cc4782808b006e3c027a4cf491ef15d1eba3973aaed3082478c56c1991e5b02ba3c8890c7e1904b229746aecf3e148db57659f66550abb1c9491e9e5582bb0d32b07ce5582824c5ef2ad55d66bac8bc2a32b2b6c7c5570584be5c128c3caf1021a2bba834d069230e408c8ca8f9d20923e9abafc3cf2e715d763f888110fdd4e2e31f8f412c8a4e2abadc9111212252418296409ed73dac49b5759a3062e92babc82511013d467a8913caeab46b449b56e9add224da8d6c08f041646b2ba9cf05007a3d82ba8cf891a893dd68688f749ea35c7c7a856f78ce65bda899cc591282250c63791852dbd57c66418c852be244caba7cd451ef243daa45c5251fd9545eb60951729155d3663b9736ae975a9c8418bc2ae9313c426a81beada75b4c49b5747a1da220ab95c3c72e555d166698cd506e60dec4a95287929214c49435743822a5412ba0cbdb1f493dde1be8f76ac97592c941573f9c12540ab9ecb772d795cee43e89fd10f151f6164947cae730c34b95505f8a2a417ab9bcc8d2d813dae1058f6aae6b01cc7d45733926e14941a8947b2a855cc616f95d4a33f01e48cf572f832e066478054db9c22387ca6d572da08e0e5c3f7570b832e13b4b85572b81160d62b94c99523b55c9e49e818f027e463ab92d6ff1a9d5c8e3419508ae4342145cc571fa10a3e7a961ccd319aa4ec47bb5697ad2e2522b81c5352e0555de960957725855c766318c769eef1f7c7bb571b998e5c6664696c119655c5e4a1825305923fca78bd6c31e2e41d2b53cb992d4d5c567d18b9917ae5a9e5d194ff175a5a9ab89ccc72a655c465eb8fa2a41301ac904570f86c65824a3c570d811e4682b85c19909d23c04b84c25924455c1e73a8952ae0b58247d453bda77a5b02b81d547273949f693e913cae03064cb2856ff88d611b478256fd8b3a4632b7dc82d261145c61859170ad0732d4663958f2d063372b7cc1ab035e1092b7bc6212a9d5bd60429542ade7010c05692ecade320dcb77c63929855bb61048f609ef73dec2d6511da23a3c029fec8eb27f95bae78794cca57f00c495f56e9811e46b2b73c8130e521fbaaf6c203076e57b2a64c51129915b9647a88f112a944e689c8f5f25865b8e8c28c56a4570ea491556e18a12492ab6fd2c125855b7637794d8a20b46b449b5561929223acab052858e3e2212adbd5b7250a32fc8c092caa1ff43fc88256db91f246d2b6cc12d242d5b5e18283a72661530e38b94c2adab209498456d3a8f63cc29decc6f1286250462c918527794d769ae8946a5bf1bd496f558da56a43dcac656d1a282505ab67ce1d1e095b369d88f052d97334c1bb8cd4ad93222438b8884ab1b35146978d551a825634a0b548999a633549d8948921695b1e734835aad8b) (ReplayFast.packedGroup 6 0x2148628f0505424792c23c93512821c7c25b89410bd624dcaff945b00920f3c3fa98611c9a6014447825f128e402c8e3927323f63c04786950b308d60160b19804b0c325048df82c70e2a1ddc9bb585f9c6638f4a675377a6ee2502c2ecf2d1eb1616e8f09321026210aac2cc6cb297d615e36591b6b0ab0a6c14e941cb0a70a8c152941cb0a304bc7d94e73926a24dcb76947b1ce65072c27c1fb03ee3c12c26c66122a1612e3fa871f0fdd5b861fc96e0b09324f41059266a7832d2c9e0510d926e012488682d72dd958464a385312c21611e2f885ef299a3cd4ab59236add324dc024820b2dd160dec1b89409e33509c78c9420b08b57a4c21c6d7236d6106082920ca1bb24d47d9941d24e600cc8e48f0500e64372c1fc13b1c6d60f609d983b830650fac1cd6a71e05427684e90eaa47b48f492089e7127960de8df82c70e2a1ddc90f58358be217bc98e57e1a0165f848df55358e5254d2c19c52d12a560c60c985351fd95a36296968cb05f065c0cc91aa9e67402c3858f32a4cf24f42999685828a44babbad775127953f65cb94fd2e2157b624e95eca7833e849e096bc9e3305fc78c580b83261444b26960f8a6a583ac16c3ef0c7260b2bbdc93722465deac0ec7f52c2b425cb965815926e607cbbd582db05a178cc0a8941126a17ac13f9614b05304bc8578e3f08556056c0a85eb126e1e2c3fa98290e661fbc823981d1f0a082cc05581db02a1fd43c598290e661fbc82385eb0bc624d449b8049291e3d843c584b72bfe46ac7868161299a58dcc019123303960860b0819702825b62c05c5e3126a24dc25b95ff235605840cb96371e1a53342f18935291e24dc024878b3006609cb6c8f2d02663fec7d98f272a2958de4a385312c6d6076c138fb2b05360543fa85eb126e01243c5945b096e0f3cc1498150bd624dc1e7981d0d06602c7c291b70d921b443fa85ef0be201243c5945b096e3f1473888dd3042402cac994cd0e3e223cc0795c50c9e1d12c14c9471eca097caf58715058e1d3c14f888f243d602e2f18935291e17ac49b8049096e0f3caff94852bea607c7d984b7278a448c0b096f13015607e72d8e63058d60762f189350bd624dc024893d04165ba2ae9c93701fe574ab0ac9372de612dcaff9614b05b17ac49b85e3291e24d4c16981d0d0660542f18935291e13c426a84ef0bd624dc024878b096e1fd4c0f8f85236e426c36586d10d9260a4bcf9685126e03fc70695430e3e5cb2b42d4972d0a1ccc24591ab2e5a01b4933982728fe3f7c0738f05294e4812c16c9412de608f4c15c9372bfe3c04a4b80ff010a5452c12d825128d60a62f1893509e2135426f84ef0bd624dcaff9829292e46acb425829a9b601cc07f80852a564932b42d8150bc624d42f589372bfe0f3cc0f820b1f0a1fd4c0e84f109aa137c024945b096e525cb42894722da58447b2825f1cce3c1438a82c705ba223c14f921ead0b1a0c2f785f10f1612dc7e289091ce22374c108e5b0bc624d42f8948f20163934ac98f01299a058c31095c52812490cb428f42b0431fd43c5945b237e0b1caf587151f96403414f90a5112a487ac0fd815303a178c49a85ef0be2523c2f5893700921e2c25b981f2f3e6082c13ce5b1cc6475ac12c13b08a24ebabdac68325c65ed2c11c1e31dd9608649b83cf2bfe4414a428355292e46ac8df581f89e2135426f84ef0aa6156449b8049096e3dac1e795ff2bea4414a4281011e4e525cc0f91ab079e1a0c024878b096e3f144849317301657acc0187610eb2533431095c5245e49047a194e91cca5a1ac0fc94722da58448b3581d8bc624d42f58937009224f410596e8a6f7187c9bd581b9cb6398cae75819810a3ea2c05d80b237d5ba649b83cf2dd1605e02082cf29c96056c0a85e312694ace49b80490a6a3dac04792b32349585611e9615300b05847805815860a60544a083a70522157caa285eb126d3bb609790aeb02b0c141f79675127a1fd4148855f0f16516c25b888f0e3e523cc0a9675127a18e438f888f0fea0a442af878b28b617ac49b83c92a8a0124151921f1dda251c7b28753300a2114442581587860e84151921f301e251c9e2916d04be14c4b87804105ba0b1ac09c049079256643bb82c6b02324dc28290af1d0e5bb41088f61019e03240df580f8e3e17ac49b8eed911e18e441b8e712de2221447188dd22123bb4451877f301b2554af486d7286d602e7268f0102c63d72c04c17f030a3c12c03c67b0d965ff2b5bc889104a5adac02d4cd1d521c044219592b00720fca255801a366280c8d8556d926e03fcab657ff926e02bc49b820b011e0f1ca4857fd93b646dabfdcbc31f494c167c58f9715b64c14562548b8a12522abfcd23313be40f2bd6d4612f595fde7bd8f74afeb07c48f55319a63224f2bf9c935158a5952bf8cc912d755fbe65492c4a51359948c1978ea5034a0494457ed92920f9c2988fecafd35e3c93f97e8afd745e462c57e9a3065992aadd55b238d5f9e37d8744a32b465494157e59092471abf1c28d2e115f864a087150e96487abefc94318da45e4b6f57dd850e5b5abedcf451e265732becc3a326b55f5e75890b4afab173c3e653a79e8a4e9ca9e57d3928631bc8c2974cafa3482478057cfa5c63e4a7d3d0751e225b0a92bc08b24ad48ae28d922aa047408c7d357cd8e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x45262f5893707de60b40b181612f455cce7e295c4afc7103c74690aeb02324dcae3909b1dbd4826b97923124113ba62f58937009218e41e480af1dd21b2c76f98110bd624dc31c83c91dd21b2c1f78049305a5f8cc365811b0e2039c18283ef0abe12dc249849b128212649a28937020603fc05783c9009260b4aa280cd31765a34ad598b92d6a5bc47ae53ada75a3f3a9abc61926ad3ba6182855f096e3ba41f784930936250438f87f5093242b49a285eb126e02bc1e48049305a5514b74893d3022584c93980cd231a3d84c09821104be5ccc3f58947301e40fac08c3ef2fc60e8c2888937015e0f242af80492f465cbc09698109dd317ac49b83ef305a058c0b097a2b17f21048f04edf926e0124bb38f60a7c339748df53478c724d1ac5ec5ef31794d1ec1684b7268e1b2c8db97fd0bc624dc49a804927c2617476f84b7268e1b2cc5f97fd126e01248db93e130ba157c2f794b721da3ba276fc941093645a4b0082c9299a3c3cc354ee98bde4c8479a98bdb17a53329f0d3470bc624d436597fd126e0fbcc16816102c65e8ac5fd8bf268e186c25b83ef11161b2c8e488f70bd64f84c1683ef0bd624dc0b081632f454f86249849b12821bec3fa859b0e3e487c9f08ec71dd23b7c2e493572dd224f29f0c8590bde43b2c5fc5e312694d1e9a3882f106253329a3c88b0a220fbcc1685eb126e4d1c2ac8553317e13c42f1893527c224dc1f7982d2dd2452449e96f32f7a62e29f0c94109365bcc8b49427215e04b4bd158bfa68e157c2a985590bd624dc0248511305a12dcc5f93e1268e154c2ac85eb126e1444c16909b0d9e24d4b9a86cf126a426c9a3855f0aa615642f589370a221fd486e871f110a50843c784ed30965cb43b097b71dda442286ec6cf126a17ac8a457359282126cb79970b2e694f86a4791b71f0a178c2f785f1126a617499094cd1e6a62f4397894109365bcc8b493e10592509cbbd8f432246519c86e58bd8fea425ca5e87ef2e5a3c968058759237d61767c2985c9ddb3ea4a138eeca84324dcb7985530ab201241f7982d096e5c2cc5c948b2a6a5084a7251498df61fd48a48937009212dc1e796e9306e5f8449e825f2b26251cb5394ccb17f60b41f785eb126e058c0b085e32f4624d29f0c19309da5cbc49e8f0f27c25334b538946ae6b25048b49427215e46240979734a68f17ac49b80490a220fbcc1684b7268e239c3c588d9317e1e2c47380490a220fbcc1684b721361b3c49a8f2511ce2364bc4851107de058c0b098bd1f5e1412792c4930936107c4a086fb0fea1c7c792955b037e49cc0cb98bb317962fec5f84930936250437d87f50e3e61f4aad893524e662ec8db8f851eb238acbd153478bd624dc02483ef305a12dc9a383ef305a12dc0b198a925294d1e249849b12821fd438f93472ab624d493998bb31524a52c5fc8e711b25e240b18161317a3ebc28258bd83324472c54c1932e5e24f478794cd26425a9c79689473152096c2719244b17702b48fd58b9928e24dc02484b7079e45b4b089637223a459cbce583b827260eabf1c3032fc562ae16498aab033064c5d157bd8f165ef278cd059254d50861668937079e0124a10947b0402082478c9819220957b62a995eca84f0b241679426b16f08448a158b58a2a01e41d78fab064d62ce12a82c9058d62c609c8f04b06f01241e79836b0f71b44c3d58af914a5bbac56c6cb0c36472aa13d84f284d62ae12991c0b15325249f098a4a347082c8d154f98e6609fca7c87eeb14f1e9c3d493769d933b244a04fb78fa63edac52d72f2efd4d1e4a08807268e2502b0ec5db1589431637790c5246d618e3109570b05b12dca2d982d1292618c399829104fe25043c587f50bc649443f79377126a523c2f885ef126e411c3a78049304e5ba449e86832036251c12f83e5278a475c7d982dd2c3a5452c51c9370092082cc4c9105011246aac31d82d30c64cac2f5893700920f944a391a9127a523c7b558a18272078c8ed589f926e012499583e507e6251c8d291a91ed624f2c4ec9490cf63f5ac4dc1611ecd62560699894a63b25043fa889922924c72c31d8630bd65ba42f18934b133063cb26589780e64932c4ac0d10379624e78090e52c99616ec2d861510c22162c48c8070b424092be7c94911ce5f3ac31d82d129224f4bc39863106e46a2c47cf852749618e25b8937079e0124c0f945b128e097c2f18935278a3eccc319867010a523ca8a588d82823d9ac45c20b127955964a486832ac962264a381451c6d621e0c18f04b103399cc4058858be24b8ac3dc80530f5620e08881171e0942760b3816f23c93ede3e78fb70b3e4272c40ce5b23e5559e4a4867b2acd5c6ea98971b19b961fea048f04b0fb25042d0888f0e3e471ac3dc8e3238945264a08721229161e64a995d50402070ac3bce39037961d60fb90aeb0e704ec7d95871aece46baaedd5db236d61be067947e9c5338a48d5586d926e46dcc028f8501164412c35c937079e012436584b70bc646dca4789351f0a441404598052ef561a64438884b0cf3c14c32cfa900820b1ac31c9410fea61827f0c20b1fc14316a6c900b2b81611e9e8842ab05b178ca4783ef305a611cc17848d2529611e2f58937126a57fc1e783ef009212dcc0f9847047a5bccc02972f1e025b6409998151f6605a4a8a985330aa) (ReplayFast.packedGroup 6 0x42647e298a3127a1a0cbde91a92d725cbcbd1982b1e1a04b4a6494cd25b6109c24c926b246e4ddcbf1900b23ae4434108968ca13357b414894570f1653e482385eb126e01242f189350be217bca47827f12821fd414a8733305a12dc4a398a3127a1a0c84c825f31323f349f285e3126a17ac49b948f2f3a022c9cb80ff020604148d790cf04223ba29f2d1ab1e1a04b40a094cd281a1bbc29f853726ee46cca3884990e9e4f92ae4c08b2355515eaf682910bd624dc02485e3126a17c4a47827f12821fd414782950e6660b425b89492e5e515ca7c90472b92144494a97a308ea15642a98f0d025a5324a66983525b610bc85796c520164ddc74693e5a21a475ac09c08d22095726af6982d052a17ac49b85e3126a252484cc4b72c6e5e8a7b2c5331fd9515e79a8f0d2f45604686797cf84aa47c2a07c12f08a2109aaf6c5eb126e0124af6948f281e4cac1f2894723523dac49e540fa91e17ac49b80491ed6503c24d86390bc624d42f885ef291e17ac49b95ed12921e2cc16893d0d065f3c80d967d128e113c22684511f666044a2b85e3126a17ac49b95ed0be225243c5893d0bde1a0c80d8947281e126cc1697cf2cfa11442278fb3096e18e4a478f652bd6411c12f90989ecb57b42f889490f1624f42f786832036251c2f5893700923d92c08d1691f52571cc088201040657227b2c3cf1ec9503ea4785eb126e01247b5940eb13325244739898a81f17ac49b9457128217c42f780492bda25243c5893d0d06406c4a383cf1eca57ac3b0989f9e9e5bba915c4990aae080c9155457abda515c1f885eb313d56ae06380cb025e06f2a2bd48f0bd624dc0248f6b2bda252449e9457106e46a284cd81130cd515e2f589472bda252449e8683126e0f24024948f096e18e4a2b8639128e57b44a4893d0d0624dc1e48049291e60b425b909925de56aca07948f2bda252449e9813108a210ca665813926e0f2424d89410fea126424a95ed12921a0c31c8947009212dc880853f304a42a47b2825f1f661c5c7e69813058e3b7c7b093e50d9e08449398e72a81f124cb3e85570aba112c2278451089a459cb768edf2a860e8c84d86cf281e3c1416a825f058d515e49a86cf28ae61c476f91011c1e14fcc1290a904be3c1470382c6ab5724dc1e48049291e058c0b0848f08fa59f4225844f08a211347d98f61041208447b395aaa13357b43c58948b1334b8c8d855eda68e178c49a548b8f1e1e2cc185347a68e17aca4586712dd224f2a45c5eb29165ba449e548b8bd624dc288948b268e5a041f7982d096e57b49a3867f0d06626428885eb126e0124b4083ef305a12dc3fa9099306e1e3c3f7948f299a1bbca1085590aa661d424d96f31f5e62e4a64950b317961d68238511126e012479b93770e9e421c9eb910d025e61d2a10c3ef2a1960de9a386830a2217ac49b968107de60b479e983709365bcca1094c92f4560de9a396810d061444bf689470bd60fbc79e85591fda223c340867f126e0f3c3fa8049305a12dca4785f1299a3cd437798372fc24c741298351312d57b64a0849b2de657b48b484930ab2509c857812d2f454ace09690aeb13314442f589370092522c9a3968107de12dc2af80af07924d14249849b09322504c4c855f07de14449a396810d065432c4cc93d31324acc82d8783020604142f89639249e504c2978952a7af0b749eb56398d161a3446596392c8a4312976c12d1e01522e0b0816307de60b42f597a3126d4d1e9a385e31269452649b8fb31e0a01fca9c55ddabba1092774d3d12cf95b1e08181051f6643760978425084e119c9e853478bd624dc9a383ef305a144486e96c7291e3ba425b914907de223c86e948b0bd624dc0249347305a0d1c8df82c70e2a1ddc97687f507de12dc78694c9299a126c3779836a5db5e8c976934f31755b1e4a0849b2bbe18e48b48fa90bc603fca479810a69f49cc9a74ee9a1ba522c2f589370a223ba4024934707de60b425b91050422523cc4b93e11dda26e412996c7058d43762f583cf126d522e2f58937268e0fbcc16948b229217ac49b85111dd24d1c1f7982d21ba5ee42ac96b51dda61fc7938085291e1c543fa84b707de223c49b85110092603ca0492ed317649cc8c68777058e094c782812f08f21092b5ad48f2d69522e4a0849b2de65324bd15209a4123c02c07c3ef2e125ba42a985590a2224dc02497a32e1660acc0794c92db2522cbc484951e5a51ecbc09174b0ff24dc02484b7291e625c12983611cd20b1ab5ac4b70bd624dc02490dd27c25ee42ac91490a224d1c1f7982d312e5ad4b3e8425299238e4042987f2f455ad623c97b8b01f5c24c15970b1fd9625e49b91052a86082408281011f6604bc2128427312e4f42bdcd0dd0fea12dc8a483ef111e3ba42f5893700924d1cc168639268a124c38f849b09325ee4a47980f2e125ad43c5984b0bde17c43b09006ad6b24dc02498a5207e5ad4c5d852d06a25bb493982c705ae4632c07c4b70bd624dc02490dd237e60b49a38ee907de45249a2849309325ee424d871f0fea1444b7497091eca0d4449e89470a0a40fcb97878b3176603c93993e4af7324dc28883ef220a0844a479543020251ecc4b8427025e3ecc9f097b91ddb1e0cbcf53e1a7c2442286ec5eb079e24dab9ac385064d625e2338e8d1d1611947d998971e09)) (q (ReplayFast.packedGroup 6 0x24fc4e285f10bd617bca6689371e1e407499791e11e5a24ecba98621231d5d4e4a3825d23bd4326bde90c8a3ab37846ed9619126e24d403c8fb323aa24dcaf58eed208e504cba951d592820ebc24d914d316a598ca6a91d504023a2c1c08e7f12a541be4a3906f245e3bc44508954b0d70cdcaa1511d9bc2376c6ef911ca8db08fc21258f38f162514c798941127e178c49a83af28d963ce49f8939119a1e7c3d0932f0bc624d43c58945127601e43cb84ef09aa137c27898f3128612dcc3585eb127d61ae49b8049079e401ca0994972356606c8df8259246261acc028f012ef650247c295db1e0963ce49d893f127223343cf87a1265e178c49a878b128a232427784df09e2154c2ac89c500f263cca5b86cb300e3fe48db948f126e3c3430995711f0a4d94796918f2b8a582c4a38e3708a209748b398e0b1e724fc49c88cd0f3e1e8499785e3126a1e2c4a280791276232427784d509be13c42a98559138a63cc24a98ef0bd624fac77c937200e63bc49f85e3126a1e2c4a28079127604c4097841b31d239047e89311007a403ac77c1bf2b5a52fc79491b72926484c9088f851e1a63c2c79c93f31e624fc2f1893509aa63b449d98ef2642614449d932131d624ec990812f026224dc49f8939119a1e7c3d0932f0bc624d43c5894500f21c5427784d509e2154c2ac8419084248e4a2b8e4125ba0ebc7d98fd1262200f4c72909b2f52639c7218f29295612a4701936cb1d727142ac855309be24e446488cd127624fc3cf87a1265e178c49a878b128a01e449b8131025e63a409684f1200e13bc26a98e1047e10b47208fd1007a6394c758937127610547209691007a523c79858f38bd624dac78c23f019e6382c77c5eb127d63b63c58945048a515ac75d09b0385638649b923131c163a649f879f0f424cbc2f189350f1625147c2820b041246dca47893d2926426cae291e1128e42a47968fb31c6e633491458e7927624dc01e8899287e3cc479680c126e647942cd8777231963968db948f1f0a3cc2990c4f10f16251449f8939119a1e7c3d0932f0bc624d449b900700f2232426a84df0aa615644e295ad297e46dca4794931f0a3c34c7188990c2a4c848e48f2d2326463cb5389471c6e11448b3935b075647fac71c937305210ac2128e67047e3eccc70cf0100863cc2b98c1e32e61637e71894ceae630794b9882e105d23c12c0dd81b1c8239a4c6ece5f2b9d636e23794ceb1b313bc26f893f315240aca6658d7828a082c0ef58d5a1a248b2c69c5f10bde63467e28f031ff249aac67ce5b24a552c63cb94b0b19b0eac9ad58cb8bd624dac64cf8527c25dea9b3c07f26cd631e47492e311b16316042808b2f014e669cc8936af9724dc07f97cab187022c78558c1927e17c42f792e30bd624dc3c584ef09be3c34a4b94cd1c3e1bd481558a989e2401c1b69780b0fb402c3809622af3f1fd4bcf972d20d1401e0458f0aa1c3586c8705781a92e3c029c3d38703d607b44a9580fa4a653748095069926e24f4047820b2d1a524285bcd3b1a62350485b8d5720d161fe0189231075e1fe4aae957f1f660904b2d4f659eca2522a45c78b291625228d1c93b096e01248d156b5928656047aa91bf2f7326ac8eb504392822224821534f940221ea88dc9410e2a446a707ce1d1c1e0d7ab24d56b2c9139ee4a28e7b242543165cb944f17664e82a09cde91bc602147e8835eac73250c40987290e1648b270bce1f1c2e484ac4bc18312754c76178825d24a55f861b6808501fe4932c5ec247064d62e629e8364aeb33cb434189372dea3ecc7829543007a3c9c7988f85236e45d447e89052bd224e293acf9725222d94b9e8b9924ea5d64842569d928e09741fd969cb0eb3554a0bd137282d50862af9100b06f25243c591b0aa8b0e94aa24e73911621ea939d2f131255bd649b80ff2de9518e5d29462ac273c049749612ad8b010c7805131926e2b6c9fb9130b1274674c4958358d6a4b82befcc572fbd3ba64a191d7135e3fca98fc9450f1a4c7a8f4c2d923d1621e381931aa78f2db45b7893b278e621a9f2cf270c0246bab46c93d0272463aa43c9490d06521abf1ce2d1c6a533a879c9092f1224f404790f2b0571a0c8dc50f592921e5c87a52f585de4bd284cc935126e48c496a909b079e24dc0248edf20b650aac36c949120e580aa2bd51f06d23902a7ccfd11c815726823922c9c5f38bc71d91da9c8b39144a0582d928e4cb48535277926e433c9ad803d0412042c7b056ad8fde49ee39294ccae972b1449a893715b64fdcbc750859f2e4a445b2973d25064214ba58b8f24f249ecb569276abdb57b413f982d052225047f587330fea572492896e9127a0a3c36594f9291e19c4a2b86ef26ee18e43a796e9127a19c449b8049208e12dc76f986d30e203fc07391232ef64f5c84c57a391d65f22c51c6490c8e471a84cc25323ad57267f595c92bda1e24c1686cb0ce2515aae4c93d0bd65ba2a2bc5eb28ae17ac49b80490bde523c99794cd30e23c34ae45457879e24dac09c9411132556ac16d5ed05220a542f585e3126e24d4024982d26560f944a398132bda178c49a85eb126e0a54aff90ccb02725248d4878b127a53e4105904730264672c16d5ed052217ac49b80490bc624d42f885ef291e09fc4a087f5051e0a54399982d096e515c3c594f9208e) (q (ReplayFast.packedGroup 6 0x42bc49e8f0f2c9a608c10592310bd642629c0d55d126a59c44a08939113247248c998f3127e5ff48db948f1f0a4e0407f91ff2fc238448cd9539301d4e068db8f850abe24fc2f7948f2ffa59c44a08939113247242cd893b2aba24d4c2d98f309de135426f84f10aa615644e2949727023e142f78939113247242cd89352326472c9b9893b0e36534c80590991c7e38ec71890a7287e621c7a953739f0a17bc49d94cd26e63cb47788f2d12761a5c8c74ef1927a5a9c778960b128e38dc2188e3f1e0a00f4c665381838223a4a5098c3270262d434a97a126e6251c78784b327f24f147715099a9a6402c38d8f0f126a52c44a390a722ce4b548ff8e4725ba0eaca3390991e721fbc4a188132ed552c6a69900b0de21c6c7878eaf310e52c44a194e300920f3ca26968f1dd163360c591e6aaff24d478090772e6255fcc66842aae6341dc01b847708ea62eab38d55d126a137c2789671318601e4b9897e1292e5dd449d98b5927a023ca965731aaba24d41d784d509de5cc470f98bcae6313c4aae89352ce2630c27785530ab22714a4b8fb52eea24f40f081e303ce5cc4aed8ddb0476488cc5a8e5f2176126cb2f54a5926a08ec12092311e0a3ecca5255db9f6a24d41d792311e02555401881051f66437c12082b2aeeb24244a393031e025bcc49d5671aaba24d41d784d530b6599cc7984ef09e224fca5090af00f24d1cad689432ce22364473923904765dd449d5671926a01e427784d5127e154c2ac868d0d161a0cb38893d24ca078cb9881e5292e3ed4aed92df30fe0c5c7e88f29092e597ac3fc4ef24ca0ebcc7984d520fe0c9cb96823b30fe3c029a3c4f1126a135449f98f32cce528485783af09de137c03c934721f60794a6d95b1293224f29a3d497126a01e413f84d5127213bc49f9347126a01e41d784d52cce63cc277893f0d062364473923904765dd449d5347927a078caed93471275528633d94a0abb724d41d792390476576aaaec5e3127d42de95b8d45216d63a612283691c81576e932921124723c047328f0520ee55fac07d04728e6250aa41c20b2ba5487649a807531e613bc26a947306da4842aafc9430966557ac67d0071e025ac47e88f05319e3902ba9c2472bbd54ee49e893b23464774c028f0123565ac4782585bb0b654ecba9893f12764874bba85e3126945967168e35287d5dd627784d500f25bccc548e7aa43b616cba98941243a24ec6f1949709e224fc2f1948f126a401cc028f01091a4fa290ed7532a76616c90e9775127663cc49c84ef09aa137c278893f0abe154c2ac89c522ca08244b585e3291e24d403c9007300a520c49d8fd11e5212a4bf15483a4264844a41945b0bc624d42f7948f0d061c54c0794671cb640acb7a94cd265e3c14ae28e2d1c7238daa41c943079e12dcb7a97e3304d459649f893b31e613bc26a85530ab2459438a85e3126a01e4a41972d29ba4c447e898a91c5a010ca1f548389e224fc2f18935200e24eca41893b09e2157c49f85e3126a401cc0284ef09aa137c2a98559010a6314a4b804331c2040caed847f095262ec79480cd2421576e056893b00865f8cbbd8fd12426396cc075483a20a010c7809497291e5212c13d8271e09459649d8943079e12dc02491652b260214045980523563d72ac9c9430092523c8d75775927613bc26a84df09e224fc2af893d2d1a023c105952d036a5dd449d893d04165c9cb468de70bc624d4bc18ee2aeeb5dd47e892131cb6603ca4d83649dc73eccc70521d8bd624fac2dc93f0bd624daa9dd753127224fca9d985b128657b449d585b927e1a0c34588c3299a24f4277893f0bc624d42f5893700f2499426f84f11d52616c90e81b3040247647718e212b263c044a0803105160ebca41553baea663cc49c84ef09aa137c278893f0abe2714a9d89352bb63aa4c7485eb0e4a24dc03c985b243a0804aae85eb126e1c9475787b50f6248dc81596ad062a0c5c3a3812f26ee535cb2d555db1863b8cac9923712821bd43d783af1ffa5cb4096849b28265572c74c939127e250caf6893aaabb3ed4a6a4ee3927e63cc2f5893709de137c2a98559138a402c771870331de40ac4a380ad06de0da479487c3094a55749228e2d1f65487649f98f30abe17ac49b87251d5e24e43d987b72d5a48dc3a398d926ee5bcc49d585b927e63cc2af85eb126e1c9449a893909de137cc2d8ee331de40ac056916f062a25049df87f52bd61d1c90e585b927e63cc2f589370e4a3aa449a84ef09aa564c91b894128b60ebc8b798a9064d63be49f98f30bd624dc7578ee331b143669da8fd0aa77178c49f55db9272137c278893f0bc6523c2f585ef299a24dc99791e11e5a576c3659317236e1a547c2893d011e44baaedd1e11e5a3c3449b89352ea663cc49c84d509be13c449f85530ab2157c4e295ff1e02576c84d81b3236e476449d95c5300a010c4a384b330b9576e49a8079126e51fc8b789412bb60914a9d55db926a01e40e1947f23c23cb449b95db126a01e48f08f2d126e3bc449e90d931de0414081987927a2118421688e70df6226446c985b128e1294a7758efa40a37bc82d90472edd576e7d99205245241dc1d590bb1e0a613c49e81f32b8a254c9a6893aaa770c64a9d516f926a0ebc018916e9de3478479695c52c1624ec7308e36aea724e478784df09e2) (ReplayFast.packedGroup 6 0x178c49a553b8bd624fab38c93f2aba17ac49b555daaba24d403c96711282557449a98f309de137c278893f0abe271449d953b292a523c886847508de442438a985b262e1fd477698c32e5a504c83494971212251c9e295792c3e5cc4780585bace225048848715127e13c426a893930b6557449a98592702443424a846f08ee523cc799495127613bc2a98559138a4c4c26a84ef12724434237953b127e19ecaae893531d259c44a091090e2a42b423b85ef291e5254278985b30b224ec11f840d316a516c49f85ef31e624e426f89c51f0a25ac8db98ef265e634cbc9937eb16b62d401e804331524cbca6691cb1e1a47847808f2d26ce625ca6758b588de11dca4784d5127663cc27785530ab25dec7e7946726224842989c4271c8248e474583ab28ce5bb401e93111fa238cca675897b12e3c12c54d8f32c9a4dfa884d10d08de11d423b893f0bde523c49c98f32ce22504a9d867b292a13c426a985b2aba24d4c2c9381127613bc2a98559138a250caf6804931d263bca669097079e46fcbbd91092016082491b945b2c2a109c7458e7cb1df24fc31991e130ba46da886d48f127224fca9d867b292a13c426a985b2aba24d4c2c938112762714212842b048a08fc88692dd31de250c25b8049315218cc8f091b71e5a3e14c2e91e7300a38f498958a9927663bc4a184b72ce2250427784d5221a53743f2893f09e224e4c2d955d126a61649c089c5084a08fca2d98f3299a48dc805894331520a548745313a62645229dbd19323fd63beb38894109de135488694dd25ba24fc278893930b6557449a985927022714212823f048a516c215948f127663cc26f85530ab263bcb38894109de135488694dd0fc21fd496e893f09e224e4c2d955d126a61649c089c5084a08fc122842b291e54ec33d893b09be18cc8f091b71e5a3e149db8f0d007a010cb488f0123b24d9cc3198b4a76f50fc71e9313243a3c12c77d4cd31a64dfc4a3900b2c9a1c04c7784b3089611449db816328ca3ca2c5ad0cf128d61f671e8fb2a21b24fc27884d51272616caae893530b24e044e28425047e516c215855f0bde523cc799671128254ec33d9495127613bc26f85530ab2443438a90132e5a1fbc9bb94130e8e401c8349497246e3c0499794cd00865714c72987d128d443649f84f109aa24e4c2d955d126a61649c089c5084a516c215948f31e659c44a0953b0cf6525449d84ef09be154c2ac8943096e0124886863323c246dc7968f8530ba479c2458e3d316a6052886c9430bde523c4a094cd212e48dcb96937720163ba48868f831d164e7c4a3587d82065412708c93b1286564c0248e131eb9636e71f8e3b1c62636c215553b89aa616c27895ad2aba24d4857893f127261649c0893b2ce22504c7984ef09be154c2ac89c5291e17aca9d893f291e1354c2d84f12b5a557449a90af127261649c0893b2ce225042a98559138a3844c3e984731be603c2128313047e47fc83b98a8b0fb616caae89352ce2250449d8e1109aa13c4ad69749215e24fc49c9859270213bc2ac89c530fa040408280cf064e0914782984f27a260a2c3ed671128224fc27884d51272616caae89350bde13bca6e98b512763844a4b85eb291e56b485798f330fa18cc99790972c2a48dcb268fdf1ec161f649d893f0abe17aca479671128213c426a893930b6557449a985909de5374c5a95430d06137c8db8edf1f0a250c7b0901300866314787931d299a57144a3553b927a49940f3946d2a7610949e883ab301e0c9a746c425084e48e424a8e8d0756254aa9dc93d03c624ec10591dd048a08fc85d8fb32a7600f44a1905b0e2a52b2a36c47728da6012c07c4951e51637eb4884270856091423b846f1e0a38ecc6f58479d1e04040829691308d5856a2d92db1c8162d6c7998b49c2324fc2f5948f09e21354c7984ef01fe43ec87e94dd2a8662d6b968715079e250a9c0d671128224e449d955d126a63cc27784d5127e4e0431998b501fe5f8470f8e1129ba5254a4785ef2c2a550ac5ac93f12724e0431996711282226449d985b31e6135426f84f1138a62d4a4b893f12724e0431996711282226449d955d126a63cc26f84f1138a603c47498c330fa5254a50820b127a5334bd086f129a652c44a354a1a94223a449d948f299a3cc437894d302022164805885f2989603e49f85ef09aa616c27895ad292e24fc49c93810c6618dc87396711282226449d955d126a63cc27784df0aa615644e2932f212e3c3c37894d324625934c0785eb127d603ec078fdf01de03a4a33972d303a3c2c90891ff2b4a3c047478e6f232641dc4a991cd1e0a12a40c698deb01f52b484c58b5838223a4c5a97a1128e533437894d3296321648058453214d52562f5893ea98b5314853587d8c66010c7808f0f29993f7eb26900b1e1e63cc27784df09e224fc2a98559138a3f7cc69987d205663bc8ef90a701ce05a4b488f2920ee39fc8f24fdfa016250c25b91bf23563c2cbaf8fdf292952b649d94672e5a5374ad28e8f1cde254c2548fcf224652b47825099a9a6402c787923112763d8484c8ded2962251c8b390a6a1333d84080893b2ef6613c254947aac9b3c3c024804331de250a9c0d671128224e444c893b2aba24d4c2d98f309de135426f84f1127e157c2a98559138a47248c9859b270219ec3468683203a)))) (q (q (ReplayFast.packedGroup 6 0x4b94823986aa2e30a144739170af0304c4724c23d1e7d4d9649f85e3126a5bcc27784df09e217c4a4793651c921a0c80e91dd1e1e5e02724c4f109de60744a289c5127224fca4793650bc624d4b7984d509be156472488c111ce23ac9b3948f0bde24d47878285047a4cbca6692231e7e397c09896c723c2453479681b323b257149808946a6cf3c04a4b812d21f5392627884ef31e6271449f948f26ca178c49a96f309be154c2ac8e49127e17bc2f5948f0be224d4b7980ff26ce387c709914d2a8654b473797c9128e3a048868f009c93525c7808fb522e317bc2f5948f0be208f49119171065e0ce44a397c920d1443611e910c9d03251c2598161028238dca678e8b1d0239244a9510d9e023ed48b8581d89de135449f89c5303a250488685f10bc617bc49a92e3075e01e4ba994d71fa262f2c0ed81d09e224fc2f190071269607649f981d292e5e7c07f85f10bc6523c2f585ef1fbe04b449f867b292e0584c7984f1138a49b49939217127a251c7968e2b1f8a5f24b3893170d1e490c9208f851e4e54e4aa18943208e48727efcf0d212e24fca4b8fdf31e613bc26a84f121f9607649f981d00f23faa87ec12d21fa43ecaa194dd2e595e7e7f5893e9fbf01d47f5581db1e624e427784df09e224fc2af89c5303a3f7caf687f525ca250c2f885e3291e17ac2f788130fd224d4bcf86832a5224e449f96712c2a636c30a96eb300954a67e295292826178c49a85ef0bd6523c2f895ed128623044628fc5128e4fe49e2983f1f663c44a6b803d2a863d8482d8f271f0a45d476c923f1daa4de4a668ed11d9a3b943e14fdf927e3f7caae85f10bde3d3a7efcfdf2da551b603c8feaada75b4c098981d127213bc26a84df09e224fc4e296152cce51b44658ed3292a55fc49f80791fd555feabf937f127d55fe78080432afe204c2f19413126a616491898a3319e3cc41228fb3318611bc2158e33287e61f47b0557f9e02010ca4a893f128646ac25b93e11fd6630e098893f30b2630cc51ced3127e3e148db87e10fd2533477298a2ada704c4c0e98f309de135426f893f0abe154c2ac89c50be2178ca4785eb0bde24d47ef96151da63f14a6690971e1e1fbc78080432da601e44a394dd2b4a55fcc1f8e1d1c26550ac1fc9471e0a433cc1f4fdf927e178c49a85ef0bd617c4098981d31e624e427784d509be13c42a98559138a185430d92e31fbe5334a6d8f0f29a66014b269098b03b63cc49c893f0abe411cc0e92e5128a4f3c422981ca79f59c430a9614a5cb57b4af58942b03b24fcc7985e3126a17bc2f5948f09de13542a98559138a533484b8f0f2e5a3c04021981d107e251cb6992e51cde4d6c9e7581d927e63cca668f0f300a17bcc0e894531b60f3c4a156d39d463a8410496d2b1b71354b38813129b613c449c96150c3656b40e08615221a2504c7984ef09be24fc2af85530ab2271438a85e3126a636c82394672bd617bc90892390be2523ca6690fb28b6634478794d331523c0480594ad214e03a4a139690b1b759c449c96150c2a24fcc6d80431e023c3ca6658dbac2a63cc49f910d1282178c49a8fdf1272536cb3886150c3604c427884d5292a13bc26f85530ab2271484c5427a0ee50727efc4d52ce204c4a6d84f11272186cad681c10c2a44344a0893f299a1bc47ef94d2a13307042f885ef21325332b0ad4db221a2504b38813131e613bc26a84df09e224fc2a98559138a51b4b0a89c509aa59c4098946d29b663cc49c84ef09be13c449f855f0aa615642f585e3126a6164a13868b0c66184ca4791b71e8656b47c298db1d1a271426a9671026251b4278893f0bc624d449c94270c26536cc2c868b0c6646dc7c29749291e17ac02198e531c6032c8fd4e8d9e0208fc2128e8d08ea4752b0ac94323560124b0a904d0cf61a343458683038256b484b893d23ba082ca568f5ca09b250c49c893f2bda536cb38813109de135427889c5209a24e4a4a893f29b613bc26a86cb1c223e148014e11928624fcaf68e11048a564c4a184b70092448c0428f051eba03b49f45593879e564a826c1c12e92636c4a1948f209a4fa4aab893501a64ffa708c94324260f3c70856159cf2250a8fdc47523f5509ec79893f0bc624d426a9671026213bc26f94272c2a0db42af893f09aa13bcc79910d12824dfc78089c52ce204c4a3694a50bc624d49a394cca94b24fc2f18935015a63cc49f85e3126a59c409884ef09aa137c4e28ddb294a109421398cf08de5cc4c2f94cd25b63f448155615ac2a40aaa13d4cd127d4dfe78794cca94b63cc27784df127e516ca52804331e624fc886894109be154c2ac89c506ce4c44a66945b26fe49ac8058947214e509c83954a5a0565332a13c20926b5536e49f80791fd5633ea4b84ef09aa137c27889c5084a109c23a846f30be633a9a3c93b268e1c0423a937f0849630e9188f0100865dea9a3ceed291e533478787011e024dfc9f48425084e3904237985f28f154ee66f9530a21b24fc2f1910d128654ec49b89392ce2135409896670c3613bc26f84f1126a4d1c03c8f43318656b4a6d85590aa6509c2788935318601e44e281e703ca078ca4b94a5223a576aa6dc93d12165dd4a6d9496a21b4434a9d8937127e135449c96710262599c30a98f309de24ec2f194cd126a3c3c1d796f3298e6362886c93f00f2) (q (ReplayFast.packedGroup 6 0x25248299248aa5b25248de89f9236146be46b8948a4cb0c0493257e180ea5f829f2cf8527c961ee44d987a9e4b411c79257fdaffa24fabc1c1912f05435e86b8948a9eb1e7ca7a576980ee39eaab4d569129159fe6f38de3278d39666f68de9278d4cd61cd93351cb259faa8ec6411e8218fc79a951cacb3251412083692b0d4cd699a85eb127d455629088eb22aa25144df9658a66b24fc1ce839512763d5c99a894104fa250c72c976907360e6439991af2a5a3954bb49335128209f44a197071271395672a932b221a42ea72ac93b126e023c4a3952d1eae051472a8639127139569c48e55217546be29e89472e0e24e272ac94704ae47cc7368364a66b1ccc49d97691cb24cd41ce83951caa24fc49b8f572f22082c04791af0092250c7fb8938aa5b24dc105808f2a5a077cc6b8f2d128e43c4be388372eb648ba7fbc08f2e0e18e49c78ff7128e4cacac0853d1c35395672c839b2cfd4cd62f5893e9cb30e541ce8e5912765c342f5893e9cb30e6c1cc90e51cb24cd4bb490e51caa0a341418941072a0e641ce8943305a24fab86d70d126d3f6eac088a5128e14f47ed582d927660b46ef893b0bd624dc7ab808f31724bcc49c582d8bd65e46bc88936b17320dc4a3853d317260b470e90ceaed35da449f4f57926e082c7ab510d928e14f4854576985320a5c49d97691bba624a740c20b29455da697492f11fd558eeb1d89449c3742a4c6b93c51c3537f68e08dfd237d3d5e49b808f1ead482e416920a9e9b126c7a65743ae862512a0fd45b283d60aec1589489ef3563c7bc573fab022202aefcfa91fe7250c7f9896f23816006c008948a6932524b979348ada335446c396d0a2e3251c8f8899123d9438e70f8e1323b5386633d88e9237963064a2824725ed477603a90cf2cf95d0e11d9238ab33250c1489598aa0b5414ba1810f219d5c8eb91893eab3312dcacc511b87ca4d6c80455a3ab464842968c0ff25a156a6a2d9376ab4f569cad491eca0df25141d2806f24714e5630e93949d7b3c140c58ebca0ff08fc2134ffb928a145417d9238b163176c49f5803b006251a847d08f22ba0104c58586b9c3e384c0ef5759914a2094acb5707906e5422bb5d15d1bf63d62937c8a52a163e8a9a7d34f10f956ce99583ef07ce56cc937560b86da484292ec25d24b95ee64a184bd00925ee4ae55253905a5a8ac23d5ed260e250a9bdc9490f2e55944ff942ea08b405c822933f128d43264739836a4cb01bc93256619282126cb30580384aa570298cc93d26d619c498c538f8c724e3a878c937011e43c2a84c8a50e52565aa15cf85041624fca159508abc357849225165a2ca06f471d8e31287d631637894d8a92f24dc08283bf23355f3e7d991672f9d62fe31998beb1e724fcc7985eb126d538ea2d9212b023251cc088f04b1e763cc49d5069927a42ec78290af1c5a47629b3ce6506c9607678282431fc5480649a80330202480293ad2752e2163cec79893909de135426f84f1127e157c2a98559138a60744a295ed1286178c49a936712824b94b4c8eed291e411c83496f529c6525cc628683208e17bca4785f1128257b44a197bd2f923f14c0188eb299a4cbcae281311e864324310894130064cbc793808f26f5432686495430206611ac62c9470966095c9e2983f1f6600f4aa1979d318a601424693e8a92f27142af85590aa613c426f84d509de24e4c79981d128a4d9ca71893f1282523caf689431dda5a642f1893525ca411cb7a949720d217bc2f883591e4e6314047925330065334997960b26f5494e0219253128e477c853813b1cda3a2c8b3970f2ed641dc104816923ca39fcb8354e3927e2504a4795ed12863bb4b4c85e3126a4b9482396f520d220442f785f10e2a1fd478794cd265e538cbac95ed12865a6472f8e4d04ba61ac4a3810502063eccbde90dcaeb30d64b058f27011e4dec4a391df214e42a4c1f92770276459c01e8e751ec25d640b48ffb2031538e34188111032411c86494e324a641fc793825d128e5f247e286211212238c8ba86d720dd3fee8c991e4a6f71a0c4a087f52f923f14c3189092e664dec7fd88dd11c649047a186d7214a1af444a911aa193411c409835ead8f5d2cb329365a8724f1a9b3c93f138a24e42f1893509de135426f84f10ab24d9c787828526ca5b1cc0e894512724d9c49f89c509be13c486456c79c92126c11e812f085a488c73096c7291e17ac2f7932f23ba3c3ca6685ef0be208f409897332602251a8eec93d23ba082c782803d1e614d9634594cca1933c3ca66906d1e5a43244a3825d23bd4d9ec0e894526ce24fc49c95ed1286178c49a96f326ca57fc780949701fe01ccc6298c124994d9e49f85e3126a5bcc26a9367127e27142f189352de613bc70c90e31c32516c49f981d128a24e4af689430bc624d4b7984ef24123c34c6950e3928e608490453679e7e04b4aff8f009c33525c49f85e3126a5bccaff8f00a6cb24fc2f189352de64d9470c949726ce08f44e284ef050a488c9b28e190abe24fcc0e89451272178c49a98f309aa137c27885530ab225c487183ad019202fc2f591711c92577c24d81b5085a3a2cc3591691cfe5cfcbb48952a1c74d9449f981d128a27142f1893512e213bc14292231cbe3864c7984d509be13c42ac948f22e2577cb6390e31e094d9e0368f00b0d7) (ReplayFast.packedGroup 6 0x250c1e18f62a0971934322887a9cbb250cacc82910792012472e904ab203250c12c828f237d63fe8629740a11322243789088b1fb5e2426f91b8b1f74cd4b6b50f9a1f227147f65797926e113c2288fb3078e3cc4a4297969d274dac74991bab1f312942578952a253242433a88371fa644a2c7bd04710364412838d1e10262402486796ff20e15da67e897691e0963d629088e92a195bf6c0b8f04a7233d0443c52e1ae1e47c2b29c7072ca54a8628883e724954a7e94f92a12b1631eab13c5312c4d60665e398191761423602484b7237d45fe4a2823722fd4a0e7cb9282b06b1dcc3b89835211a4b829e1c9410ffe1c544a093c327225bf29b6cfb322ce095c85353d981fe021407e56fd9f865bf49ec504185f641028bfcded1bce53e44a258d9b1b245fab9ecb652e79639e79a95eab1d72f3cba0571583262f3cb8a5851928a3ca47205223850a488a990d3352661403e4a0828b29193a4e36d936aa4f717bc2f8927b1d25398eb478fb31cc64852a4cc945128e3c147e88257241e399c85353dbaed64f6c8ae55b190f64d3c99455df928637ac6f695deb0ff1e3c1829250a5bf24dc8b39542a89b2b6c2ee8ac49e730ebcb5557d987525f62771cf2120196336a928f04a88b081ca22518fa31e24ea7a6cf4d1281463e05980b52d3a624a778c3391c813d4e8a790baac6f251c25e9636b10f2ec45e35373a1da39ca785c94318da45e4ba6540792920bcca0354c58dae2552b55c8e72d5552b6af994ac9cf7251417985151cf5577e1e195dea9631ccc39495caa9434344399825f078612f43ab91beb01f3ea4163549b914a526cb5a51f5ad465a9cab556b78e3e5ada883d10723e94a164449284a9e314c4a785055a0aa2522829c9490a62414ac6fcfe912814e7e9cf893aa4373b1490d539f897a3d62bbec2372ef96346781909731a140ae164902aae87251403c85152e853e0e4a18c6f1e8a4a8ac0ad0d12b023d62a32c8792b023d62766c61b0cb95bde31f96f6a9b7536c4a450d3a1a63b32aefc94304fa577ac4bc7291d995e4e290851130015dcebb98948b1c7223cc7158ef8a1e3f02c5ac49b27cd63a670091d2a93b5e24a4e924aa6271484287952ca11f4c44847584d893612dc2495337928a0bbc99b55699f8a55a27eacfd53099586611c9618a2fb04ac8be53818c7224e2a2ac12d28a9459e8b3845708b651eac2dc77705c62502a72d581114a5392884c9450a1e4ffab05c94500ea582ac6cc9ed2319531e38f9694a71b4e344a355db8c3643f2b28c93d027e594288ec9450a42091ca355073827a47bac36d86d128d61d66a292b730e940ae12091d2a39b27848e652db8f1655ea7f0c93b02c6010c7f05171928e12942259170ae6317ac49f5501825a3784b9785112a01595eb2b8944a68f42a478254a5928e12c41fc916cab27551c7808faf2e1308f4b844fc18a623f027edc8a5128e24ec12e8fdaa0ab14c482a4e1187ce4d6c215504d874a4efa8eac1411ffd6246c488940b027166cc0951fb8a42147428889450f166002a65d4cb12855b7641c96dcb1c71c7c74656799c7a59e2c72c5cd0faa1f32719c9431276084471957498bd624fa746c639269d509e8a3908b1101615e3389856abef25242ad95f6a95b4ee47be93c69c6724ec260804907ae421c7d48e3d1c66479abfcd7f9128d5e16bc2947a9d273c0c38096529f7f5a0433d8fbe9d1343b498454db905a536a723ce471d123a4c4a9543d928a0e94a1e58a990261e0cbb758d1a2b663129e7cfc530d959a6a3f9668a13314c417993f8ac9b0bcc8d854db91d254b2b64d0ed2d915596290850f2ac961f64a383e509664f1449b90a9307e3eccc61c03d1e614c5698a825727d5633e25484b512a5436686c9210b14724f431095c50d1e490ac2cc9490f1662629bfd0bb31ad55fe29084d52379572e4a183cf04be572aa4ac9410fea556a9eec94707ca4f72769c9490a1e0f9c7b25507928e14cc1f39506ada742b424d934ead67251c45296b2aabb57b449c4ee5815e5072766c837114a21e2b94d729225d505641b88a5282955a6483956913ca46e2768d5812459504ea9896eba0ca33729f9c2ef27e5636e2af82911c555de60439778af631c9cbd85615958a031456155299e5a05148ba57019e5a188449e9701127543f649c932f239148767a7938eace34cb4b6c4e2b85f655127efce651cda108abcfc94907f2157c94350078aba0f148a158338a4a60cac5cd6f51e0960b69f48f009c3724d491895c6a45f57f44d0940eaeff5dfc4a455af9d6e3ad49fb95af126d5d6e841939112795f1e72085e3126942fec7990bea4eb4a4c5a58f989edf24d48c98f6e9ee324d48c98f709f6f3edc49c551daa225472847d08f1275602ec058948a7ab064c9ea53959d564e52b99cea72e65584ec029612a8af1e2ca2b4f879f0e49d2c52d8a512915176a2e893eac1f583c4a44f958f163e527d8cfb112913e463cb8f90a1e7241c87958359dea60d2c5fc68b317d3f867f0893aa907520c49b58c590526312b5ac8a52d6962aec558942b00f601c49f583bb07624ea878c5e3127d60c6c188948adc35b844a44ff78bb624fa72ac5e3127d60862009820b02f605c4a15035a06a2522bdbc5e32f6d5e96bd28948af1b5e344a45227a44e2522b6ec7852db94926ac088aca0a7))) (q (ReplayFast.packedGroup 6 0x2514c6994cd0c423c34aae80792bfe14542f785f11f8a17acba189410d0664ac4a191ab12765bd47b58049096e4f84c808f01300a4fa449c8f0530c6532cbf1909b0d7e06f40fc9242b1a75574b288945291e01e4aff85150bde17c47e285e32e86250417997270d0664ac787879f0e36634c850948f2ca25d0c4a089450bd617bc2f88fc52aba634c4a1871b0f3e3c3caff851505e64b741d283ab0fde24ecb7a9805009212dc7ae948f32565c9cb289743128263cc4a285eb0bde17c4aae98d3128624ec25b80491e1e57fcc0296f507660eac3cf80790a2a0bcc34184e109ce149429696ed1d463a0c9cb80cf2cd2631c9e893452356485cc1394c89d07250c25b80491ed65454afa8f2706a23e148ba8ee91e5a3a0ca674f5da17e13d4b97982f1eba4fa49f08f2504120844782931b246e516c86e50a1a1424244b058369246e402c49d8943300a012425b8ee9237e46acc1792171e0a3ecc701941cacd32514b34947f304d634eb788938aabb5d0c4a08939079e5bc44a154cb8086058c6ec8dd7079e46acb7a96f10c72532c76f80e730e139ee104821127a1470e4a091c3231a516ca5a5743aca224ecb798945075e0bccaff80792e865cbcc028f0129ae39ec90b8fd0aca3178c49a893b2ca25c9caff878b2de65ef42f785f12f924334290955d093624e44a198d31e1a1884c5f97811e01634ea6698d3324f3c3ca2d94c91e01450e25a9142aca324e4b2889412de224e2b28c9432bda24eabddd2c72b1d5e8e2f785f12f455c9eb93893aa6430e949905727ae4e24f4047992b291e17ac2f785e30be23f1449a97bb2ca2649cb4997272f7624f429a82f3217d5a4e4a2878b2bfe3c048d083c72d25649e49e85350be263cc6ef8f0f1bb60c2c202901d0a0a148446c878b2fa22512bddc1931279505601e9062ae4f24ecb938943114a20dc49e8535325617bc39494150e06064c9a057278bd6523c49e8f6b127564aec9585e312693dae49b80491ed564ae49c893b0bd624dcaff8909127a064cc9597892dd25c9c4a194cd1e1e3c04bdd97072de62502bddc909127a231c50192f3289640844a2592b8bd6242449e863f3256523c484893d0bd6231c78698f307de5eecc9383051f5e5a4c49d5927921224f4bc49926af770fbcc798909127a5eec4a2592ba4de250cb74893ab25324dc7828fb3006e416ab49c9372dd25c34b7996931285649e0c9939cad27411cb4959259276062c9c259238c72601a9c2c93b04164e1290bc1290266101c90b54f9928a0bcca7c50b7a3264722adbc93524623ecc03a9554a1df14c48775785860a3f02719d0ad0936487ab75ccab128a4b1cb75521ba43648b27ebc9491e9e3f5aa8bc5db127d3b967728934afa75f4ca8b9736aef307941b69778a04363cc810591f92920c142af9246afa363cc8668515204d566649b89432b3201247b5825923493d9e7b397d09c1f24dc0428e0f2a8553064a48553280d37fe6ff94c0aa27544c84ed51f12915c564a4851107ce064c7b259059086444295fc5152581564e3c196e6a58343e4c7983f90a095b06b9b96c12b164b02a88c3d70972450ac8dc93f0bde646ac83d9071289646e3f6871f0e621ca449f8bcf323633a4b4087332ad63d3ca889787126e24ecac98939257e1854c8252bf926a24dc4a0893b2de635745a58939257e02b40188ddb1bae2b147cb93f715b64f045ae969b2e2a3c3427b84f509b25a04695909d2b9624da84ec9472b8a3f4c098819331822e8c84e8ca900f20ebc123991f22a655542138de9093e12847199784ab2755ac38f873312823c340cc9592a13b24d449b93f7158a2b6cb4d8b8f1f3e34ec9de8f9725224a4c9e08b9d173245ecba0941b2f1631bc4a0918518b2504494c8f9d25465aec0248cb3199a4ab49ef83cf2e2e5bd4b6393c722664274963958f1bca562467195312e4a56dcaac90b6a13b24dc7d98fa91e0a4274c7050b79f1242dac90d6651e2f59fcaf98f16b23f24d44a0803100f20ebcc5e91ff2d1e50eac60c945075e6302c8ec945320e5cbac8dc5e3127d4e7e796939eb23341dc78055c1928e096cae056fdabda24eac14c9490a225fb28e7c5210a1e46ba8e6d1cd239d62ae143855f092537de2f1893eaf471e2cbd1570f92926274501968aae0b0a5cabc57cf928e04f42288f4ab0cf24fcab89492a1fb251cab1940c9d4b24e47548ea51132166c87e5421848e126c1f295dd1fc63ea4b2f59178bd624dc2f189350fda1fac2f785f1073e09f41e18683322e508412f86830fd663f42f589370bc624d43f6827d0786619c228825f0d061facc7e85eb126e17bc2f883c3127612f4bdc813b1f02112480d83f9312d619ec33825f126a0e441cf827d0786157c2ae855709620f94a43942f2f9e47c4b82941d2e1e37dc840586790f25604a4d950f285e0f9c49d99132152619aa10c9471212406cbd197bd284213ac278887910f6625cac08f55215a24ecc5597cb30525bf2c8bc52109aa60daa87d7052a1e0b1ac8ac84510865332c89c937078e523cb7a59118d7207a449e590f99a61f6466a54f185e653c2a0dcc6f28355ceeac084b32e75559e4a487872acd64366378943253e4a8cb719460a837560c63d941ab0eb43dcc3a590b8a2260c2c84c20f2285641e1d79742b20b52c4ab59733128d640e7fc901a9ec7) (q (ReplayFast.packedGroup 6 0x6422a35c94930425f1e7d79828abb7166caed4f6980923da2bd1c6d130695a1e37d87f5243d3f3e49d915d1f9e04ec01e8fd0a7cb2e8cb8f54f58bd624fac8dc42b1342109aa5fd651127d473e196833b1fd951e6b3195dd28f14f365d697faa10f421c4a353a1928e05147ff576f8f165dba812c85310ae4092bb4d72f2c795a6e3c589490a22522a7c5cf8b2d7a2d74bd758b1a55a4a4456d98b1158963fe7c698fead7f324cb5f578b99265e2ab5dcc932d754a7e648978aab07560c94f544fab0631f2a30d461253d4f06a308c7c9f4b2f147d25711978a5c4293ad2751735504693a9410a5274a4c5cd566da5262e727cdd2932821508ea118f9a9f3f508c7cf4fa1a8462e627cbcf971f414a467cb92909f173e2c7d0542184fe50827b3d1a51ecd3bf631c89389de705948db4ef79dee3bcc77e8941201a1c549bb57179bbe5c5aab4d56912914f3e9e78948b16b0f94c5a5857b0ae24fab38cddd2ce14c16982893ea62f20e498b50efa1de251a810d0212cd95d5e4529756b1b363644a052a1a5422522990c2ef2641432686489489c3338644a4511d91d64472a2ac18f28a951f6a3e8940ae1309ecb8458ef85e663ba968d2d112694d0e4799342ac7b58f44a452dba5b625229caceaf27294f561f393d4a417482c4a457c9af92252286ac0b721a9648ec91893ea11342244a050f9a1f22522a80cdd92a015b7638e96dca3a3178c56291d10bc62b147cb93c1179e178c5628f9725224a4ca27867112721b2c31c97fca3a32f3c7cb929125264f048e88f5b2e825a6cbb458c58e361e54c62544fa3a2513abeec55f2fb94c165e792751f2e4f048e88f5b2e825da42f5969aac3b587456d55db92721b2caed569b96ba24dc56d93f72d3563f65e79275127a2e8cc7e93051eb64f049d051ad878e46b2c7fd29931fd513e7ad944f2e8163fec7f8f5aab1f223cac753a1a7425d02ac7c71f10f5513e5ce944e9ce73f6442194cca55b3e2c948577586064cc2bb4cb9d173245eaa87c82d22bd52665e78f9d24ea4744bc38adb1f164f02c32cadb1f164f02b08c93d174a420cc435087828a3e02b76c93d1746460cc4357338ce23aac31986132e653d561219168a3a350445ce9298af9320dca4353a1973a2ec49d0572b9f660382c8bd275171e50445cd9298b1fb2e8c49e9411252e4a648c18b8f1735506e4a282fb318147368e68938a35f148428891aeae2f4be49805289928e14c4c3e5279a4f24a22befd7df1281435617e90d4a47748ec49c567b926a4534b3d9228b11f411caa153178e4e5362b59d0cf2dfe5aca7efc2451fbe484a7cac5ef299a55aca6c57d18e6a1cdc3f7592b8326608a846d08d1285613613f980530995916b22938ea9930fdca6457278e663f9ca31d38f12814a269449462b0df3ecc064986eae872504123948ca323221c8c858d39f763ef43f753198dae4c62b28d6510bd624da8f4c4ad23d159462f1965131a6250c1e78c6f2e8620dc6ae97270d0664aca478935158a4fdc49d8f9700924a4494994112fa2251465485eb0bde53347ca931715b63dacb7a8f411e1a18846958b8f1746623caff8b9b27825c9494c90c5172e2eb4b8b89430fda506c2f18935291e0c1413e83a707420e4413e83c30d06178c2f587eb0fda24d449b98fd322e2514b959917128a17ac49b85e3126a1fb43f585ef0be20e7c13e83c30d06406cbe498f30ab615548e88879312e0dac1b395811eaa24ecb7682cd210d5cae4a3825f2e56251c12f827d078613acc7984d510f2582cac0893b2c226194a4c572ba36260aca1785212e5658249fc950f09625084b5094d72ed257841fe9774aa1f14844a3827d10f221ecac090ad2a1e4ab47398938a55b091c22884231c5a47caa0dc87b1282223c49c571799d25c5cc718938ae2f250462c91851fce5c5c94e92a32b965b0c82c8d3b17862f3c5a58fa52e22508ca0d93bd1f3e5afc6599665199a44cc95692c72b1e4f7c6719531256a55649e657d1b1a6250cba1893b2ca20f3c41b97270d0664aca4785eb0bde53347b58f411e1a1884b1a988f2fa204c44a18049106e3e5498b878b239e57fca5f84f5323653d443d54bf80f204c44a183cf0d063d0ca5f8939286e638c9f2894124823f9cb8b9686afa3595c4a0871f26c224e2a7ad0ad229625044478938aca3594431c89389ce347947825651ae8620dcb288ead1d5e59149c78938aca324ecb28958131a6250c0248ead1d5e0f3cba188372e4e1a0ca4789412936402c12985eb0bc6524cab58e7129ea24d443d852128b6213cb7a90ad2fa25e8c4a282f3075e5f1ca35833730e244fc49c57d1928657fcbe895dd025e13d4aae8422afa33c14c0b82811fce551ca64555d9c7e42bab28cead1d5e55acba188372b2e24e2b62d6c51289634eba18837114a634c3939650b1a75d0c41b88a50bde1ca49c85651ab2e24e2ba1d7430bc624d2ba1c93b2e865c9ca479651128a634ca6686212aba57fc28a85ef0be23f142f582f30d0664acbe8893930c65a9c1f7932f317e623cb628131128a57fcbe896f51e1a01e428a82f331e641c47828499092a490c7a181bd09ce426c10091b71f0a450c794985131e24842b62c36925ad623e2f5948f272e00f4aa1988f1e61490e0fc8e3f2486490483f96c527c95f46179970d2fa15d0eb93948f2ca2) (ReplayFast.packedGroup 6 0x6546452908b1109653e31c888f10f9653644490ed10f547de7048e0123ed61a631c9868b04b6094c084f9191d23e42924c52b079662da777ceef2491652e123850f2c3565264a283af00de64d2ca3d7c3283144fe630913e9e9b4fa478253178f0a4c5ab30c9451282091c90796611e9a586ca815771ae425dc2ca2cb972799421e4a3853d210d518e1489462a7fb1e2c9fe52478a620f9c923513fa89e44faca1cfc5235165067fc97a0b27f227c443887cb27b062c8f257b99286097cbdc593b929214c41fc92469c3325244138e18a41f2514123850f241d64e64a48e1923661e8497159379286097c1e797b8aa9f20acaa75037832640dac9ac945048e143c91c4fdf9fbe2512b72c6db0dae5b92c99c94708a20f9c09e85331e9564c649b808301fe4182c97d2dd074a1fbac96d86b2a494a9649e8de3254950566f38de5126e3ecc0579414b217642c4a45693a65611cc8569110aed35da44a45685927a082cb425781a19e423a848c78b11b13d4649e8ba521063d42a0cd7ab28325afaa7ed08329f961d6841962aa12b34f494f9095199641949548ce127be5564c3a57bbaf7654c286ec81328e54c6e295852312a53c960b1893ab04f411c1e395eab0db4cac1f2986caadf460465f8cc6ac6757f4b19546980f251a2c94c937015a64a2719c94709664f728efd1b330025e24c3e5639914a58e299ec94707ce42a2aadc935229a4814b3d91932ab54ffe31f887aa24312f449d53c198c24f02754c9492e5e40d2a5ecf0322b61c1ca5e4feb86b626e41b057859e063d04ae256799c7a59e4782503b90a2215490f50bf85e60fbc85f903aa6db4db44a350118a224e944a3893b12864044c7997851fd606647544feba74a40444a18feb2242251c1fc893b09664f141828945074a4ffcc7989472f0a24ec787933d31e6251c9999784a67b0664c029821267a5cba890c93528b6250449c888f22413fae18290a11fd53aa64a087f512823c3cc0286ef128e0fe425985310e2663cc7548ead2726402c8ef814125d2124c49c8e330e92627c49f533da67a4fa2a8cc937078e5d927f5d3a5128e3c3cc799785266624d44a2894707f224ec25993c51fd63f441b698f32f0a24e4a8c81991272251c49d84b307f26014ab7948f27d155beb40893b128e14c4780900302823e149ed4feb860a39047f5893eaa331b3c49f50a1a1422512808d3a5128e126c14383f931e63c3c49d901127ce05842889518a4db376497f926ca277318c89d53a5aca224fa808c28b02c662d2a8cd72f1f5e3f02b75cfb5316944761d7911caf775eecb75562985ea58a2b17c5230a124b02815d02b128149860c89260b0ef38fcc3b58b3897a01241e498b29bf7059449d5679acf237ec83e55f1856e5f2c9eb55cdab9a57c44a0918512853d167a2962f2a3157664a08f051f52568a90bc94708a2485a869c93b0d86523c341893d0d1a1a2cb4085eb126e3dac99f894321a6251aad1c3a72b45485e09e91f2ac5b097c29e83cf2c59454e780932d025a454a931d4ad2e3d44febd596bf31e3562c63b4f5592820b247aa56a59c065a92c06d04707861fbaabfd57f301a24faabfc93d2afe24fac06c27f128622944a3848d301a4154143827f128621d42f58937114a251c439893b113e22a4bae85e3126a63c489f95ff30423ed289fc9491f262374af48938b1e309fc4a1828710ea5d744398877113e22a4c78827f1286178c49a85eb126e22944a3893b2bfe60847da58f192923e4c34188dd11c6255436b91b6a0ab1e2ca899054b01b0a1c13f894310ea21cc44f88a9050a0a2cb40972f129260dc3c588dd11c65d74c068938aaff0a1414590e504fe250c45289470a7a24ec24395810bd624dc248814504164f6c04781e531ad39764a481932c793d4e0f290cf1ea5630e49b81013185423e1f2967c9fef1d543a9921eab333e4c8d89681267d509649e808f267e2654a125199ab02448c8cc54638e6609f4a314f979f2e5af45ae9282a12b32a44a28d3d2129631e31c8938ab4700cc992504d80f241328e0d1c12b46157c2ae85570906123cc6395991f0a2514177893f2de2250c1e18079074a3fdc49e908f2061470649f85e31269423e847893a9fef3e1449d8943127e123c24189090db23fdc49f8639128a157c4a4868323823a9c754959b126e397449d51c1a38220dcabf98f1126e545c89f97fca383120c4a1894704aa12148e091ed128a498c90b81d10906250c4a38255090a47048f68f2d127e157c4a486830c72251441695d930564044c78893706d21b649d2956ea42f11e489652639bd637b46f398109fef523c49b80492ef5566649f88372b3224fcb788ff7126a24ec4a192632dd1566649e87eb290d3fde49d8943127e18e4b918ff7127a24dc8d19598b18f568c49f96f1128657b449d55a3ab4618e449f5669acca4f1cb8f4e83aee258acb888f5da1064f92850c3a525ed532e5a58f8aa11f0db41b4908ea7c32d2c7cf55879e0a060c91d55a3906e563a89fc935227e0e94ad151c192860954241848d1cda39ac73391c10712561ac78ce5d12756146ac084b71101502e1fd825b2815450e4a191ab2b95612649e92ff3091604ec098940aebf14c412f975ea4870bcc298972f257d576e49c88992bb5417e4a4853120bd62b6c568938a0e35d04c86590987a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c4c7b8f052f9e4f148058ed0a12b24f484a8939329e17ac6fb8939128e24dca589095127a24d476494b70bde4874b2b8940b29f653c41b85eb126e0124c4b9651290d653e6fb8934a3ab47544a34ec98d964cdc764893700920f3c8828085128e12f4a4798c3219e3f1cca74ec99bee24d28eac3eb23a9653e475867b296e60dc2f78f4e9f8f251c1f3916cac9b544cb2650959286425441b88a512721ca4acb4df9807a37e479850959bee17ac84a53a3860a0c247c95095927242544a189410c72223c9799093108a5332be9cc6318ee5f4a84ac9352cae24d449b9095015e0f1cb7a8943127a24e4365933731864e8aadec511245d4e8e31c88eb128e19ec394878b296e17bc9d197611e9e42a49c493c51e09628e28895fca12b24d4b2b89430e5224f433d88eb0f165d7449c94b70bde3d3c88ad1152121610e3639842a22b1b2c31c9115327e50dc36b9016ac3f0bbc1e3961eae9b5d3484a4fc19f8224e431c9806a6c3251c12b844f23e53f068688fc126c224e4c4b85e31269625e31c88372a3e24dc33d878b0f42625cc718945128625041e796e9127a628c4848fd3220a55acacb95bd048e5ad419b8e40b14724f4484879f0f423d0441b867b1f0a52fca4998a31f8d4d8633d8fc10bc624e43659361265624dc49a90d10f162514ca795811ee21474c76594f928e52c4ca7965712814d867e0879f0f42178c49a8937128e24e4a58878b26c2595c4a04fc18bc63f02c88cbbb32222ee275ccded1bd63d12ae6ceb11d66573275bceb71d7257327b9cde31bca3d1298ac94505de4c5299bcf85286d4c561b49315266d5a564a383e7267a3dc27e0c5eb127218e47e0958f108a210ca664fc1926a3f04b4a965712815a5633d88eb306e3f6442194cc9f8319ec49a90d112721b2c7e0863931ea625c9fe96949f832514179850f2d8a594431c8937128e52c41f38f712712211442194ccad2b250cb74893cb1eb19ec3658639126e43444a394b10a625d8499e8f712712211442194cca57b4ecc9ee4f75af565fac89f54db929219eca6d5767aece3cc270cc9491212386275dcb4b1f2d5a1eb438940abcf579c9e35721ae422f3ca7f591d928a065c7d5991c9ff35a9c7fc56d5afbe4b12b2ec94519564194b2e5641ac825b542f58939111618e4365861b1d8e568475d8f75257a22ccc7a96951f8224d48e5964121a21c7c7b9948f1d9217bc87698631d1224e436596811dde1b6c8db58f58bd663d2b6ac19312793b2649b86391d925b54714c937079e12dcc8096812dea3b7cc388e0b01ce60147ac8e2923313f062f58fc09ef71c7c7bd4fc19f8263d27bdc6390bde6532b4ad6410326250c49e8f73927218e4ad08ebb2c825a042f5872931ea3dccb4a85ef329a3dec49c85eb31ea18e4ad08ebb126a17bc49b8729329a5f74a4a4f7b927254d44a38f9107f23b044a25695926a24e43658f73111618e430d8ec72b423aec2f58f750b6a44d4c7a89372a6a251c39491cb2c825a048688531060a5a54bee8f7b128a426476156958c725a8cb4a932b207d3dce49c85eb31ea54d44a396412d023dcc1fc8ecd1f2262a476089449d9b24e42f5888b0c721b2c30d8ec72b423aec7ba85b5226a54d44a398f5126e472cb209681126a434476685eb1ee663d4b648eab1d5a5332b64c9392a6a251c29883f90c72568475d96c90ebe612cbb7878f207d3b364a290991d853b0629882f3207d3b0e49b8639236e3e1436b948f0bde3cc4b648fb3113e65527b8c9370c72523c9e28fb31e623e148db4f738e5224e431c98f52b423aec2f7994ca6871ff49a15819acda6064c754ec99286251cbaf9637228552564a0871f1112525475d87f51d923dec4a18f730b6a45147b886392bda17bcca64f7b92821c7c44486fb0fea487c3a88f7b106220bca664f7b92821c7c44494951d761bec3fa93091ef563d649c86cb0c36222c31c8ec731e95906b208ec31d823b3449c5641ac8224e4365863928ee17acbfb58f5afee4722766c88b1d995ddebbb8942af7b4c0c78057f79d765fdc7b75641ac82251cbde98e312715ef6b2089472f7a63d4983994120424c7cb5b57bdb1ea250caf68938b28359044a3994131ea4c1cbde931f2d6f2294b5b57bdac8263d449e89472f7a0bcc8275941b1ea250caf68938b1eb63d48108944b1eb24f44a29641128e24e4365861b2d4e3a941f798f532820bcc28a8f3cac83590482a871f29423afcc77931f2e8e6534876875b2a395286a5090552c823afc2f7871f128622243fa86fb329a18e431f96491e6a24dc7bd980d2f714156a50964107f224e4365861b2bda3a944a1871520aa57ac3af96fb20a64c7c7445641b1de2512a5ec7150c7217bcca65863b0c652f27e0c9390c361b2c752871f0c7217bcca64ecd8d9618e4766554585225512a50c8890a620c14a5083e71f825904209882d27f64e9418285312c8220b444493fb31de25143c58fc108260f9c9fe91f123de402c7969449263e4e2c93895db1e054e9649e93a522d53dee76491c71eea3dec7b853579d663ae49ab595787ce3ee4c55c4b3093662aaa50c7172942250a8d6d1ad126d3db6b608cb2a75324dc10593a89db7251c38588a524663b6c7b657a196963e82ad1c94104fa0b3cad158e99c1263a27fccff911d25e82caacf15030619b2ca9d7372f15) (ReplayFast.packedGroup 6 0x3e1431c91b6abcf5634ca88d3cb2174f1c5a5990aa3eb17ac4a4940f07de47d4af385352001579e8fa940f2bce252472a8937128e24e4bb4964f1272251c49e9769308e503ab27c94505e60ebca12920f066a54d4b275769a81e579c72a89372de647d44a4963d0a225da40d68e48a3eb503caf389491caa24dcb7983ef30162524a0795e71caa47d44a38939127a6324a0b940f1272251caf389491caa24dc49e9847319252dcb79849b07de57fc7e98f35299a649c9de5417928a0bcca9a8949128a0ebc287824709360fbc24690e0a77b542c93594ccb08f611cb5394ccaee752dcca84e29926e4fdc56d93e0a3eb47d449c8947296e65428fad1f51292503c1f7894712721b2c72a89432bda25142f58e292ee547d62f591f5281e25241f78e552bce24dcb79980aa3eb251c49c893d296e6544c64d40f12725cc449b8e5512860f3cc645749b2926012af3c5eb1272251c4a095e71caa5ba44a194b732a1579e2f589472bce5d2449c8941128e52dcca855e79286250449c94b732a156a64a282f30a1e5b14b3f8e592b520ecc88457499caa252449c97492bce2514a0783ef2ee625044a386cb1c51498e93196649c5324dc0248639111e1c7c7145865aa162212af3c9391282251ca0795ed128652dcca85749ae92251c49c94b732a22502ba4c943126e0f3ca07893d1272632472a55a992821c544a282f316da59fc72c94ad278e4c44a7c876f00ea5374ad458c9891e6322c2bcc611e1538a6a47950b1c522212ca8c71532a1632649b8943009212dc31c848d291e6324c2b59518bde654294bd6a7308e5332c20c3bf3081425663095311e16449ac5bc3d3316d5536402954ca84b25241799066b2175fa4c858ba29f0f2d747c3588bb1165092ca8c639111e654272ac5e3126962c67b48936a81f503cc588e55212a421c49e4e559caa24d284ac939281e42544a48671128e14c425e86cb2f0e24dc0249694b163503cc5892972e925ba2af9d3b92be6579a94bc5e3126962c649c893d1fa662c43388ba3179e2d7431c86cb281e42546c48d5d197e638c94b8df70bd646dcc7e894118b231bc49a8ac5126e2b6ca47950b0bde41247c2918530ca630c02483cf27ee4f64c9b91f52b2e3da4951966d2f4234ec695949b2dda53fcb928253066e5d049de97c318c24f1c66992d92fe24a9c5a592b12fd24ad489994172d065d3a96cccbf25b142c641790b0a5b34b6494f8ccab1e332fc95592a719964194654913ea53f4a7cc78978aa48f25242aa850b248d4e36412915ea81f178ca07938d212a25244a38535267a5c5449a85eb126e4e341059095129240cc4a3948f3186023c29a84ed26fd503e4a192971271601e4a49807281d40ce49c8943252e251c9c6909512920f9c819576d926e023c1e3976cb1cf17c4c7357078c7222349a7538da71a24e44a192978c7249bac51c511314660729c6c5eb127a4e344a092971272223c31c86cb0ce2425472a8937078e251c4a483e70a624cf44a189410e2e24d4a4796f5236e50147c293c52e0d4a5e6368bcf174624f48c198b11f364a5c9c68c571f3a250c4a09179254624e44a390951b12357465f8ce90bd63954bdf893715b624d45628d2b27ee3aec816966d2f425bb4a7f97412f863184ba6538d9caa4e348819095129224f449c8935281f1b2c338948f128e0f9c298933d0c72250c39485eb236e644c7c298c31e0a4f14a0290ad3145440e4a3938d205a42544a483e71a5624f4c588bcf127218e43658d3d0ce2250c6c48d5d19d21ca42f58e55236e523cc21993f126e2b6c49a8ac51f0a63f49fb98c31d765e84b36917b29fe5d04ac19103075e091c2878079281e596a881c6db0d9632fc4a28ca91eea416466592ab27be4ad4a0b8d551a8a43dcaac8ce12206643c8bb93631f765b948e2538d92725efc4a1580792865efea5b97bf22bd444e4a4830522265cbcc145707b1863c12c82d3712e5d5d36bf8974c9eeb31b44a197c31ee9425684a990512725c1c72a8934ae0f19ec31c86cb2ffa5ba2aefc2532bbd64164a199052e0e24e2c82d905127218e4c03532da65a4e32c82c943127218e4c8290f126c2250c3948939291e18e484a8fc1126a3f5cac08171216663da7ebc9431fae24d484a948f0e52251c7e092d326560f9cc4e9656b20b250444792f3320a2114a6652d3926a0ebc49b820b011e525cc6189470a7a05149a691ef278a63dc8678fd100864b44ab697e100ea0f4c9698e46a6c343c44a389391286543c84a8fd70e5218e49b09389108a210ca665361926a0ebc49b820b011e19ec365948f292e18e44a3853d028a3d64021936125a64f6c99583e7137e4cb4c4e91f300de4f229edc3d3126a0ebc9a6924527b60cbc96897e100ea391a9b0c9370416251c0a2915d0a7a4d8404797912ada3ecc9ed8e2f2fc64cacb4983e722aa50dc8de4e479c8e62f2969c94705ea58a41a0932d25a53f5e2f189450f163f5aa1bc699286d3f5e49c8639300e24d449b9095011e250c49c8945128e5d848868fd7291e54649e29581222a211442194cca22b18e47d14fd7926e250c49c8945128e5d8449a88eb212a3f0433d9849291e1ca4c7b80430bde17c47eb8f4f22296126394975c9faf1ca4047867b0bde17c47eb8f4f30923c3c7ed9390b1ef24dc10598c3221a023c4a3853d1286)) (q (ReplayFast.packedGroup 6 0x3954b76920b096614f480389392e1e6224c919315926e082c04780af2629463ea07920b231e4cac1fc989ca62b0f1c8b3919aa31f5c3cb76920b281e14f4c4489392e6239548c799232f2d65465628f96a00f08348035797926e082cbcb570f9caa5c3cb2b85eb2e6224e4b7689411caa5ba4b788942ae1f5cc433d96512e1d482eb98920b324624e2936c40724d9482e9058e552e6219ec4a399512e1e595aca8d6512e61482eb9889392dda3954b748943128e5bc44a056edae6224e4c919731127a24e433d94b72dda23a49059731127a24e472a893732a2251498a94b72dda3fe436595a9281e14c4c77948f03465f8499b987ca417482cc9c56ed927a24e472a893732a2251498a9731281e56a425983e52dda5bcc981849b2c1a59448fa560da78a58344a2962131de0bccca48e251e015bb6ad4902d1a562f3c56d92ad1caa24dcca88945299659b4b76974131fa4fdc8328cab197e250462b946120b24a9c8948d3d223a14c46c39607079e0f1cbd68ce90bc6332c9ef8ac519c25e84aac94ff2129581ead4911d281e12cc1f29129278a5cc472a893d127219eca5b86cb291e17bcb7a96070a424cdc7a798c3267263b47825095a12a5632b03cf4f2c0d4476ca8894520ca32fc6558e55126e24e4c7e8bcf15b64ab4a65966d2dda5d0462b946120b24a9c4a095a9205a34aca5b93f7223a361cc3383cf078e250cbd68ce90bc6332c9ef8ac519c25e84aac94ff212a579ac33d129281e5cc472a893d12721b2ca4796f5266e61f288ece5532a224e449b8945262a503cad4912931de5cc449e86cb291e4cdcc3e81a32fc144a649c9731296e24f489496512e614c56b98931511d224e4a07893d31e619eca5b920b32714c5672a9951128a4c54a0795a9127a24e4b9898f309660f9424d91f5278a583612394b7075e1b2ca4793370bde630c7a78fd123ba583488e8f92a62b24f449c940f2e6263cc33d94b7262a23a4c9c920b8d9619ec801882d24161a54c335315a62a34f48e08ce932a225148328cbf195624e4c7e8bcf15b64ab4a65966d2dda5d0462b946120b24a9c69593df2b5240b4a0783e512825cc4c798d871caa24dc9fb86cb096619ec23c8df7158a5e84a7f8c61227e332c67095592b1a54c48938f0b009244b47b857ad98ae25044a18c6d22f25eb298ac93d12725cc4a5b940f31e644a28e0ce5532a2503c49e893912825cc436595a9096619ec1f291c0a87b01e4a1e51c1926e02bc1e396f5128a0e948e093370fd64f14c6193151e09654649c9731324624e4a0795ed12865cc433d95a91caa24dcca8878b0e5257acbae968b296e23ac365893d0c72400ca47933727fa17bcc2186db30fa3d3cb7a9091208e23f48c587ef110a227c7dd55ebae623954a07878b2fba39caca8d5a92e6219ecb458e55127a24e4b989951281e57b44a089430f1657ac823948f2dea5ccc365933730f95a2ebc485312d156546ca88937078e395405796f51272503cb9888eb0d9624f433d93370f16477aca8d5a9281e24dc1e38e55015e5bd449c97310d9624f42989651266e61f2739ce732ac14c767e8931ca5c33c1412b92e0ad53022cb1155a9927a5cc44a38939296e44a4b989651128d5cce33d890911d6424441f9733299947d6484867b2d16595ab98c5eb126e5cc4a0791f512923f841fc980aae6317acb9895a9281e25248fa83f90a62395449b96f31f625aa4a8681bb264d5cc64a4973105e6250449c940f128a57b44a1893d060a544c972881b208e19c44a491f50a6224e43658e55281e18e4a4791b7296e5bd47c2995130f95cc6a0791f52b52252429883f9207d56a6a0789492b5247d4b98893709da395496c96f328d54b6665f89492b520bcc6548bcf281e24e4b988adb255a532cb3696ed2e8263f472a893727ee2514af689430bc62b14bd094ff2b0641647ba8ccb255631b4be1855f2a2652dc67485530ab247d41fc8531096636244a08c570e2a1fd49728c61205a523c2f7972d1e164b646599559198e3cbc9be8cdd2a62579c69588992d0e1d34744537dadea24dc669937d2d960ca419692772a8661cc22455a9a81e39548fa9731126e56a4b79894930526084aff972f1f6a4972ad4c93d12725cc433891f51caa56a494b98f11caa24e48fa893d0ce22524a0794b72b524a5c4a289410d965cc449b975f32a2250ac78d40f129247d42988945217e24dc84c83f9096624e43658e5503465f84c1f803d1ee1556e7149664a52f250444c940f12925cc449b85530ab20fe429884b32bda4a5c37d8943278a4db4c488715305206c40d4948f2ab556a68fa902d129224f449c98fd179e503cb988adb255a2d74a65966d2dda5d0462b94611282395449b86710abe52dc67485590d96362465f8d2b2b5234ac8fa902d129224f449c98fd179e503cb988adb255a2d74a65966d2dda5d0462b94611282395449b93f70abe52dc67483f91b1232fcaf6894318da45e4b2385e32fe22b14bd094ff18c263c478593df25b25564af395312d065f7cb908937129242644a48531217e24dc9fb8adb127a0fe40d197e132155c866548cb3198e33749d896cb321556a64a28cab20ca416495393df2ebe250c63691792b52591cbd58ccb19c25564af39531224e3c2c630972116965ebabafc5530ab214c4259975f29d255d498898051f9e) (q (ReplayFast.packedGroup 6 0x251c1ff95c09f233e4449c970f296e1fb42f790ed2d45615e4a08c5730ad3e467c894db281d3e46b8796751f2158e6b1c89429f235c3ca078f910abe536a7c8cf912c8257b449c5641a81e24f47c896411c564f32b20c9491216559a715d40f1c56590475289430e161c5c452881324593a96b8797dd128138ae49e8f911c5624e430d86cb1d4a503c2f797b51dad38aeb8797dd12813e4649e940f2e1e25147c88e2b0bd624da715c2911c564dea7c8d3cd281e24f47c88e192c8240147c8893d2e1e5f7470c50059282250c3858813114a40127c8cf910bd624da7c8cf91127a503c9bd970f128a0bec1d293309f235c3c14b8299128a24f4a0789470ce23e447544ed7928e0fe4943970eac83178cb20594da3264632a88c52b042254428cad1952e3d5c3e49c86cb0c365c3c31c871f1d4a653476b89390d963decb87861b1d4a503c97c98c52c7e3a0431c923b2c0257b44a294772326536c93291a3315a43348d58f011f565df4c1d94cc9daf17ac49b594d8bde653297cc9392e1e1b2c30d8ea50c7248ec7bd96012bda2514a0794db25f217ac49b56018c72503c38f86cb128617bc9ac8e890cee580445491b71dae250ca9a86971dc2478c2f592bb22793dee49c86cb0c365c3c752940f127a3decbd396f7318a5332bd3c939127a1b2c31c8671236e5e9c4a384bd127224f42f589370092503c36586390ce2523cb8788990c363b1c91d871f1d4a4d0c7c286d70db660f49d68939127a5e9c338940f29b63e444a383f92bda25142478ec0a75b40bc9d6985d0cd6427cb0095b922b625547de87f30fdd5e9e49c893d0d9618e433891b7127218e449e8671281e5c3c365861b1d4a250c38f85ef26b2580479697a71e1a536ca5e9535128e0fe42598e891dda251440985eb126e2264763923b1f0a457449e89390ce2503cb8786cb0c363a944a18eed29b652f4a9a894707f225147c8848f1d8145767ac915d2ed66054021818d030e3f947d58f132b0e53bc2958523280651b4ad35359a2b64d64781583b809260eca4784b72a9e3cb4c9297fd29063c12adcc93d11fe56e2c56c04902c60a54c5d52f9928e3f848d1926525f15fa6bf497d2a5f3251c97c95c11e015c3eb878729128662b449e85eb2dd1496e7709193009224f410589412ba6496c3709145226a3dbccaa8ebd1f663ea4738570fae1e24e4b51882f10625332c56d70f127218e444598ad2dee41249a758adae1e37dc49c86cb1116186c31c8ec7315a51dc33897bf296e46dc7b785ef0db616b487690291dde2202b87d40f2e1e536a722d31b29dd5c3eb8789471c8a4c3cb4e9149127a19c449c86cb270217aca47902b22b246da815c941270224e444595ed128a537c49e96f320563c028a4c9392e1e2504a07894322923c3c14297b10f0617bc99795a12dce464c96e959eaf6325044a39303128945268a489412e1e39142f185530ab2251c1fc96f3291e5cbcbd88141264e06dc0dc914d22ce53eabd8d5ff1e0140ae33889390d9646dc7c2902aa293503c4a1930f127a5c3c4a383f912823914b7991490ce23e44bd894cd1e1a3ec28a4d70f128e4c3c49e8945281e0fe43388f911d815a76247969ca057250449c95ed128a0ebc024827f0c361b2c85b98ad205660f48a48fb3059e64f2b4ed30f127a250433881612e1e251c1fc8e452de6503cb4e8e5711ee17bcc428fb09caf25044a3930312895a764a0969d1c8a5bccb97569da61e5c3c4a389411c8a5bccb4e8e57281e24f43388161128e0fe447b85ef310a3ec272bd30312895a76c0281611c8a48c44a096f300da5f02c42d88526754c3eb87894709660fe4299814529de45ac722930f281e5c3c4a383f9096656748b589411c8a05842f5969d0ab2154c245948f1cae02241a792de9caf601472b8e4d26014c3e81381930416251c299814530d65492813d4a930be3c12b4ec94707f25bccb4e8faf204e06ecbc1930e9c8b17ac49b4f958be2456c7ca570f92825c3c49c95ed128a186c365827f111618e485b8e44ae1f5c3c49c5701ae0224dab87d53512854f362f589369f93433c7e44f238db63c8a98cd3191279460e49e8ba323064f32807c941048e403a7b4c93712863da48a156eda8b6109a990c5e312694f661e7804927b13da60458f68a4172b6c5ae97aea81f503c90583e5281e482c25993212dda14f42f5893732125c3c0a294ef2bae3a0472a93c5269a3ecc9c38e550bd624dcb8796ed24160514a0784b30a7a53bc9e28fb3234e250c39497312bae402c33d89390d963a04b4e88eb0f16463c0b08165300a48c4bb390ab30fa4344823834127a648b40ce9172a31f503cb768939231e5cc472a85eb126e5c3c9058145096614f4a7793c51f661e2c80389410936469c4a193210e52575c80593e7291e39ccabf979131ea57229c3d48f292f251449b808f30fa525cbc8836d00ea0d049c39030a643482ca0783e50bd65bb4905853d028a5c3c9a6940f09664f14a778e55126e3ecc9908e55281e482c259970f278a5bb40a2853d29de24dc7d995d70682523cbc85321a6425bb4740970f241614f4a078e55291e24dc047894530fa525c74b93b306da01d49c3c3b3270d4c86b98940f31e61e2c7395007a5ca411ca479790a31f24e4b98918f128a3954b7690072642648c49b5007a81e1214a0797310aae) (ReplayFast.packedGroup 6 0x12490c84b7241e5dcc409904712920fbc4a2850f126e523c96b8de72ef55dce823893d0ce224dc76e804924322514365816302c237eca479871011639e2907c93d281e19c44a489450d96483cbb98f85236e52dc31985ef212e456cc9782f327655dce9078edd126e523c9ec520f92922514179893d0ce21b2c9078f850c7246da907d20f291e4bea907d219129224dc76e8049096e2514287920f128a252428792191dba24dc024940f2ee64864a47816102c63b744a28e791c1662c2bb9d10521f1483e89196c51e094b5e4a291231e0a091496b981b1cda11ec2165105926e0f3c1ab91049f0f2f3c7c34edd92922514179893712923e4490c83ef128a143c76e920f12865dcc715520f92820ebc24d82472cce483cca4994b21c251e423f8fb5091600f40198e2128de38248fc4edda81e250c4098e2b12923e4490c89450a1e413c3948edd12820ebc123961b292d3b7671597731285525e4a2850f2cce3894a4b51d3835a1092a4bc3ef128a143c1d7849b048e483cca48fb528f24d7c176965eb0d7251403a986b24294d3698c90229c5718e471553e3851e4f8a715c949128a0bcc4a48e2b128e24dc90c894507de143cb57948f096656742998145269a082c8b5845129de3ecc2ac94969c57252471582f3128938ae90c8e2b128e252449e89370d9612cc33880492d2938ae49e86710d96523c49b89451292143ca0789430e52204c7158f1300ea474c4a0888f0bc64edc96e992f0f2a533476e945b243e445c7e1861d0f96490276ec949128a37a46f1850f29f138aea07894310261ca449b92190d96251471583af25ba64bc4a08795111e53343098edd28b609148e3921f23261ddc7698fb31e0a00f4a3291e49dbb503c4a2948f1292143cb448e40a4831f2492053b7928203fc03a8f1323fe4edc8c98edca3a725141d79934a8cb062c91d4ed3928e12cc4a483ef278938ae36589492432251c259893d0ce238aa90cc5eb0c7225144a4850f0d9624dc90c98e312820ebc1238ed300ea03fc90a926f1c26250c02490610ce224f4a4790629da7251490c98e312820ebc49b863912923e44769893d24ca49bc4a194650e66474caa3948d287658fc7d450618c72523c7ea9060a3a71cccc718f911282091c1d786390a1e1b2ca6a90ad2c7e3ea48e990b70c264122b1fd0ad0d961cc4397963f291e638c49b86391bda46dc2f7950b2092509c9f791910c26228c8e4925b2395519649b80490416251493298e312820ebc31c850f269e42b4a4694d522963f9c09f8e232a165192769c9452432638c31c89491fa63b4c180926f1286541c8569049269d541e4a28f9112820ebc287948d29aa452c0968fe69da7638cc608940a91b2504123932b07ee551cb93948c9fc7251c1f390cf1fc645ac8569404a43325144a482f3243225044a48945075e652c907940f291e5a264a383e7126e14c419c833f0666429caa18101219d573666395cd2e3148664a4894707ce24dc31c89450a1e223c38f85e3280a4864b4481451da6541c10596af300645acae092ff291e574c86793f532524e1474883d70782539ab44c937128e18e4447871f24320124a0289490d9624f433896949c9f2d2c7c55695928e14c4b4a52198c72251c38f888f280a25241f38937128a4864a0789371286251c409888f0c721c7c43d940512920f9c4a2850f0d964f14b6285312fda5a04b4a94b71c56010c01e947329f23c143e4915b0f96393cbf08ed525fe5a2491e5219a43205142998ed324ca066c105916b29de11447d9957931c148664a1940f128e25144a48813111e18e438f887b280a1b2c49e86710a6238acb4a94b728e643443e4915b0f8e1f2c90c8ed5222e48f2715c94707ce24dc9e28531221200f4b4a574987ce251417d974931553f567c291b6a76f01d407f93b723853ede49c8fb70c323f5491d5889a57243dc8b1d02d1a75477669791dca56f31b44a192a32fd6518282bccdd20ad5af65b296bca59b4b346a94f899f124ada871cf891a8d43de87b92b6a3bb43dc6a3552d999a338a955cccb25554a666658ce29f373e6c94c5411a8224a627c6cf8d25314a2e6c3928aa51f361c947528d9b0e4a32bcbcd8925153bde6c4928ea633362494652e1a5c2251a86cd0d9128956de6ed95b6ac83574cb20534ba696250277acef52631594eb298f02af0b422cbc255f1856a57c2be0cdd72f81650eca18948ae4f46acb9358438ce2610abb6cddb2ed941068208948b297652c4a253578d964d5a924c55b249161b61f7986ca8d351a44a258b384fa62cab8bc30b2e2d3be677c8ef6ace33764b3855dfabbe250a81bd03712915ca6b94893cb21314ecc84540ba816251aa11cfa1284551561f59454b28f651c7ba4fa19f2e3e82989c9490cf64c4c4859796a627251412389490cf64c4cbcb952d2afa5e2486791dd21c64852a96c9490cf654b4abe9162af2f56fc9f35567928e0f9449b80af281e559cbc4979731115906ab69931208e6352b49d69308454f9e4a28247262655f4b0d8fe2a697223c9a5554d911e1b2caa64fb98622251c29983e731123ee420593e6a9b70d3c85352fb926e040401e8f30a1b701b486d53e788224f9c97d92e8b04b251c25e9824a62b17bcab5533f8ab6155449b80af128e14cc1e3933f262a5c34274937125fd5c3e82c92a8ab83)))) (q (q (ReplayFast.packedGroup 6 0x5ca2749d2191286503c88687290f06204ca478939128e644cb7387f70c7264fcc24893d1d2619c4bb086cb236e610c36d96e531a6454447f8f1f08a65bd4b4594daa217251c7398145281e1e0cb7387f70e52612431c86cb10263a4c33889470a661e0c8db98430db61a64b72834f31a645448858f1e9ce7503c3c18e731291644ec89910cb17b143cc5e510da432503c3c1910d313a25244218fd929995b76b6e94cca34f3e148db510da21a5ba48d355498e621cbc2f79548a34f469c49b910d009224e431c86cb2432503c49e86710bde243c7e9948f262a5c1c74688872936594c823880f102a61c49b58f27247a48fc77a96e51f7a454478f885d10b6565ab29d48f121e24dc02487830fde17c4a8594cd2ca61c1c3d287cd079e3c9cc38549b9272469ca078fd3262a18e43658671291e24dc8868049079261c4c71894106aa526ca859596a34f4434a0792190f06251cbb091a7221a251c25e8937009224e4365893d0ce25a52886c9390c72250c937940f2432250c39487831026523c4a39761221a250c90c940f28e63bb44a091d10f0631642f885ef19d250bc6548f91128e5d848168d3d15b64ab45a58f8b2cda24dc9fb85e3158a3e848bd8c6d1aba4604695893d1746460c338954b256e591c82c941525524f7c95a979720464c6489b8d552ce65564bcc8cb32d1642a49e38f86a21b24dc105910d31863c14c9993c520160d3cac098d52ea93e1e5a58bcf1f0e2d74bf45415af5656f47a25473928624e449b9473282a2504c03933f31f5601ea0792190bde17c4aa59806a8e7503c90c8939127a17bc2f8954b300d50be90c8f91281e1e0c4a39761126e250c394948f127218e4c9f86cb0a1e50bca0792190f06250c40994731f22143c4a389370e52523c49c86392aca082c0a294151282091c7f1803d020200cc82d8395217263a499d55659272503c90c893d0bde17c4aa59806a85f3bb4c2496e712821fdc3d887b3048e50bc40986711d261a4403c922f0262535ca29542f927a3f8c01e8101011e418a99dd40523cd50564a38533028a4864a0787832ec21ca449c8639126e223ca0291ef219e023ca0a5923929219ec87a521992724864c9192190cf6503c99d965121e94cee90c867b0d96400c99d8f85285e5ba44a38145281e48643cb8f910cf6251498586392aca250412383af126e250c394957d2712388c90c95651282250c4a386390e524e240a2940f0f2e19ec4a2930b048e0f9c4df96032f1247cc1a48ef09c4710b4711844f2ed6409c98993e70a6613dcc35542f926e486433d8639281e1e5c7c8894526764c2c36589472aca2504123893d285e0f9cc9887292afa4e24aee9695007a53e2c98c9472aca2504c9b89369c47486431c8729271255944a08f912afa0514a0787970cf62514985948f048e0ebc49b8425085a388cc988043007a4c4c7d593e6b26364c48f391f72d65559690c9565281e52dc3cb85ef2ad15596ab296e92126486449e95650d964cdc49b948f27b1424e90c893d0d964cdc90c9093128e503c4a29565126e0124aa293e30cf661b4a23902f1ed23804c5696289ed324f4a07890b0cf66094272933b2c054f8e0b181612c51551649e9219281e242c849867b2a8a63cc99d9602aa8b486449e86cb266e251c84989372aca251490c940f2a8a19ecc3693e30092511c9188f68aa8b503c90c9093126e55944a29545127a404c3f98f22aad35944ab45565a81e48643cb94b72aca59442f79568aacb55944a192192e0a251484992bd1e42251c0a284b30cf63a04a078937291e61b417c839305fa6014ab693a0a57b0bcc4a25565a43252dca0787972aca4af42f79568a57b4864a0789432126251c4a29705028a12cc409879728e64af4740948f25f53c86a0790130fe61e5c33d8f210d9618e4447900326765bbcb0188a9113e23ec4aa8ee110261b2c875923b2fa2184c93d53a1a74252a4867556592864864a07867b2e0a3a044098797291e2514a39909330da59444a384b322d6114497d9108ae0b24f490c940f2e0a19ec4859603267752dc2f78f4eae0b48644a1940f2e0a404c3f9893d1e4718e4791984326755c16b829093126e486480894cd128a1b2ca078797127a55944a188130e2a523cb288947111e178ca3982fb0bde4cbc33d986d31564edc25992192ca2251c33d86cb236e1b6c7c298430bde17c44a18715281e204c7a7989f26763f743b88f2d2ed660547e45705a43224f4b28940f1286424c3cb89452aca204ca47947302c605847d59705047e455ab82d40f2432250c49e909310261e5ca4797052026058c4a281611f565944ab29473300a01bca6e9689128a3eac9d951579c82586cb44533b8bde17c433d8f4f313e4cec44f9156ae0b251490c9651128e250c80887e7299a5c1449e92190cf61b2c77986db02c625140b08fab1bf6610ca0787972aca242c38a9749300a41bca2d93771df23b8c3b8915711b23b540cc91251e4e56e2849d2190c72223cac79093108a533290cc5eb12923e4490c83ef128a143c36589371dba01249078941075e126c12396672ea65bcc13f947d2cc253547d9830105fe3eac03a984d1c42389490a84db1c3e384c830867123b1483e76e96e9241e411cbb9948f2de95dce4a4894505e624f433886cb2ee63e1431c91b6aee73e44a0789371dba) (ReplayFast.packedGroup 6 0x61d49f29710b2af3ae47b996c29e0f10e4ae750ffa58e4ee487f5913a6d24ee48c099129d8b556476257d799525f5a8e9d55926d24a649d891d29db73b6c7834ec59e5e3b1291dcc6d12865e2c95397ebafd64eeaab3cc6d12865c74ace52e5a56a556497253eda7be55648bb52e5ace65e5cbbb9577a632408a762cec52aed552e89d8f6caaef34ac89b570987ea0c2cb8452a9a55257ecb5d51639aa2458c9665177ace643dc8bb4eb599525f4c66392992ab244dcbebd7d71d6a55da89bd1dd31125e5c89b9022afa731b4be95177a5165ddc8bb57d799522514a9997d72aef31b4abb89429f7f220443e8731211544de98c9777226e40b469d93aaa3a744ec7b68cc6ab3b654cbf596c0a69b5cdcbf5903ca62f654cb8c931727724d32c89ccab2e315d8e83292a8a6af35448a05317a0ca5c3a9a6d3df2ab24d32762d75125725e5c81193192a7e5dda9a6d67321ee5b9cbbb934cb2770bccc9d525d86164972adbcde91bb256da9b7c2110a6e4dba947cd57251d3bde6ab8ef6a26f355c89b51419aae4502b73cd551ded5dde6aa9136a55734c46a052cf9a5e4b3aa27cc63289d5e5e6ae9796a517357494557f1afe24aaab5dd6bb2555416682c92aaa54f5fc4953578bad764a9a954d6bb25515b06b60978aa07b5b0465a5737ae6e32d2b76c52110aa5bb27cad50b1f294d2e9a58938af0b549cbc25795af2a24dab91d723127d5b6eb6d8948af8317ac49f4ddd9bba5f02bb6cdd92ed9492625d9248a4db378493657179bb65c5a95bd74131fe4ada831cb4b28453d9628a819307ce3d92897d1f31cda4852933c5e3126955c663696de9c6737a46f28947027638ca7ffc93b128e04ecc2f8ffe9bf324dc6fc893aa80f501c4a35701997e41949b452ff9c9a4bf2a8bd51715b5597665f965ca36725248d991b8a1ff4194be25321a64224fa8d9c9ff2365469675c91a4a30f2b6c49b967f230d640ec818948a4af0bd492b578f928e097c25e91f2a7ff20c49ff4f49997e41947a457dba65620b4412905f128d504e9639412a7734194bcc56dda8725b72b7ed6fd128544e65a5893918ae250489c96df1cb24ee4bed53239bc64c8ac90cb8f16962e8c7cf893d12726484bc75323927a37ac991898d21fd58e631c888d2221454e17c9152a34b3dccc27953c9c1f24dc1e38e0f2c1209748d258b78966157429b98b6aa931d4c8c65351928216849a859239a7a59cab91c6d92e453e4612f85310891590603b81fb070e49327b1c943097a011c1498f62af03126cbc0526991c649a2741c89d30d13e3e5c78b4b1f2e2e5c49c94231f1e58aca1c8b8f1d0658acb6ed75b2be549e66638f732e313e966fb8934af8f5f1c4a456db91ba5b6aa0cd7ab28323ae47b996c32c5559a621a843708554ec65c793b12d9659a4c88958929113d76bfd8f5d1f495f4ebe98cb2a30f461c93c589192821bec44c9890ada33554b6850e39a62438abf2c84b2fc954fe816953eaaef54cca9d93b12aee4b12996c947265a3c02b12d5592e6e59cc6598d55198e5894b68d0f72da14436886893ea89b3e2ca268f96a28f32a4bd6544b914a512c8a394c2aec30b3cb2f58a9926e0f1cb7a5857926e2b6c9fb9422afa75f4cc2b5177a51a408ac72c78331c94d7641d935c9e3b04ec2288448b1cb243cc7254b9a83a54dca5c5745ae8a3c748bb540f96963e5a89bcd5d226d46b66aa9140a737250438b939aa8670e9ca1983a09fa70d1c85358e58e16204cc72536f87a64dba90cc37f070a254a886c5eb221a48647e98939221a24dc90c91ad281e62a44a096f32ec2542c394948f2dba082c38588a52c823e44c9183ef2bda5524b1c90d125fe5c04ab852ffa81e62a44a0950b2afa229438589370416648ca668f951e1e516c97f8535011e499c89790631e5a4e5c81e96ff2cf93f4e4a195ed127146b688696dd281e4864bb089392bda58e486891acadbb4434bb09219127a5b7449c9549a81e243c3c195ed2a923f4c4a197772c725334409870b2dce3b1498b8839279663943d587ad26ae3c1ab6ec939126e5d84a07893d221a648c90c8fd32dba5f744a05761927244344a384b32432503c3c19761126e523c2f785f12ec6644c0a2916b0a665674a7784511f66474ac89d913221a4864af68943281e3efc2f785f1127a552c40989370f06251c97289412de651aa8e9c34f2f21644e88692192bda503c4a188131f221e0c4a397611f7e4b944a085ef0be25d8c24d9913047a14448e95913a21a24dc4a096f32e5d3efe90c940f0f06251cbb0910d1f7e24dca07910d24321e0c31c86cb128e12ccbb0991327da24f4ab381450a665674805923b221a157c49e995727a948ee4a0923b2726435a91dd4cd0c2648ecc92819322c13efe4a396810cf619c44a4893d0abe14cc7df8fb924954fb68869219281e1e0cbb093ed0bde157c2f8954b2f4a4864a07910d2fba4fb2bd2c9412f4a503c90c954d111e18e4365910d2bda250c40991bb1f6e4fb42af8783291e5d8429890412c761bbca668613239206a481f81b1071e4efa8ddc6db237544362f5910d1ce64184a479482a0c339cc49c86cb126e443407f893d0ce201240429060b2271b2c31c91a69ce7250c49c863924de250c49c86390e5264fc49b9219291e443407f89471ce6644c749808304160514299919b2216)) (q (ReplayFast.packedGroup 6 0x2e8c86298750d922b14ba5974127764174ba2944f2a965f7cab396bb25324ddc66392c525621bdcbe2905720ea59ccada8f3aa8bf24fc2f4893f128261ec31c8fb9120a23f44f497fd0bce17ec2ff945f0d92627c7c9905d113e629c91095e8a68f251449f8fb9120a23f44f48733050e2504c3d93470db217a480186c90bce17ec2ff905d313e227caf4911924424ddc3d187a922e54d1e4848fa5015e24ecc54893f128e62dc1e384b32f1218e424384911ffe4d1c6fc8101007a50ac104979d25d20504a5391ef2fb2507292ac07301fe48a28cfc51d048e48bc8cf55c7ab8e5e02973c94120ba22649734fb99f72495439489429f7324247d28fb928a224ec49f948f221225041d388bf118a4e8c92a8943128e5f0449b98a92bfe0f1ca1989390c72457cabe81010066630ca15941ca8673e944a384eb080250ca884d4511f7225047d297dd126e17ac49f5451a8a217ac49f5451927624244a394511f4a3ee449b95ff12825bcc92ed82124ba3c02a28d4511f4a3ee44a0925512862314463890511fa27a449c9597113e24fc31c911131825d748c59845b08a24faa28d25512862314463890511fa27a4179830b09ee0c344a2975d127e17ac49b9451221224ec49c95972c72439c44f98452089514649d925512123e947dc88c7128624fc2f58937291e0bcc4a2975d09e613dc4a0894728a213dcb798faf028259c2a28d451127249544a188c5120a23f4acb92bf266d51467d298c31f72242449b893f24aa250c46289e928a2426c49c95972c72400c44f86d7208951464a389412f6e55f4a878938a213601449d557daafa628a95fc89f2bd13ee6a478fb8a6175bcc981972e9f7324fc92a88c5118e24247d28947120a23f44f497891f722514179930b2d8a24ec49c938f257e38ccbe089371f6644244a289431f4a4e3c96e992f074a2044a285109a8d2442411f972f20ee178ca0e4fb9927e49544a188c51f724bcc49c4fb9927e24244a398f31f723e94bc4890b2c864ccc0cb8199245622fc46293a307ce17ac49b83c726620e8c7078de3127664649b796d49c1f590c0cb894707ce24ec4a390a91c1e60fab6ad27726e14ec665f95332a764ec4b6a4fb9921224fc92a8943118a231c48288fd13d25e24bae87f51f72514449c4fb992864bcc49c54519f4a5bbc31c893b113e5214af491a6a4ab24e44848fa524aa251c12f88c5127e5f0449b95ff079e514449d963700925c9c16391bf1f7224fc4848fa513d25f0449b95ff118a24ecb1b9727079e51444a3825f00920b1c92a9789294a0fe4af195ed0c7239ac4a28f0500f25a94a558f85291e630a7dcd2f312820b3c7dc54ab927e46dc84d94aaa8a324244a384bd1275557671c955ca4ab24e492a8fa513d2426ca7a9003291e24dc49d8f8527b149564848fa5221a01cc4a3890b04be231cbc4948f24aa13dc26b94511c2a54ac70695372cf63fac4a0871f30194956b0483cf2f8224daa28c4d72a563834a288feaaa6f54dcaf284d724a939be7379664ae274a445c792931f4a4fdc72798ff218a5d04ac18cbf2d9a5e2c695894122f2654c9b492b112920fbc288971319d202bcb3a855f2f3e2e8ca868d3b26664ad49f98ca92e32331cbe296732a8e4eac82b92c52fbe39bcb328b4b1f3d5c4e9488b8f25263e949fb8e4f31fe4314ba09583197e5b34bc58d2b128245e4ca9936925625564b8990f71cde59948bc893f12920fbc2888d2b12722d2c7cf8ba3206e60c44a28ca90f1e5c642f78cc72a664774a259576ae27315c63693bb2d9a32fcab393692ab243dcb668cbf12925f7c9a697132359512ea85944a9cdf420c5ae9920ac270624b094e9b9d0a3a6c737577f87de5dfa7a6d85f1e995b9eb3996e6b21312bcc8456e3ae3a5b8a9abd9472b165eaab71d9532dc65b02a57c5ef0be2533487686f1295d5b9eb7393ab26ad551eb739357a6ae551a7ead09b1fa9522663689431a9a353c438846d2912447cb6f92caaaef251c69e902d2aed4b3eb8095ccaf335c3cbcc93df2ab24ad4b3997972eee551a965ccc72a664774c4492c525964b3c77b91632045551e98c9022ab9b4eec65f95cca9ab25041d7849b29a94436886893aae875c74aa596e32e31454e4a29153318141ce4a3845120e539be7378952a1ff2514655971921fd5736ae68eb3253145de4a38d3d205a45da9f6d7ab27d955de9d596e726ae55daa6ac50f29aa5d0caa34fb9a19e3f1a972cce92546651c82c936925c95e6e080979aa2c334ac8169279997e32a467499472776416494c92e5a7be4b9294cccbf195225149b4929924f24b0abcdc033059e5e6a93fc93715b64fdc93f525d850a4972bf3c59f2fcd5736654913f277632a44a293692532573485a5195a32a59929f6d7632e324ee49f6592590261c543fa87830fdd55463ff9550aa5b32fc8329712aadf5e64ab7952cac2706047825485a4a21fbcc3e90472909404e3fa9012a2c74c648b19140b2336464b09523b98da5f0c91d571ba7623adcb8d5263afa65c6475bceb91d6e655c9315393ae32655cb325627a5564ae4947962720453cee95c8f3aafaf32a4be98cc72fad3cee955928f1e76589e94691411aa24f9496651ad997e4774b739023263246b46a893ab259e34ec96596272fdd3c5eb158f1730e94f96a9f8d2aa82349d4a085875aee2) (q (ReplayFast.packedGroup 6 0x2b14a068ce927ba14749e799032036650c7e294811e1a1884a8f87e3079e5d545d189392d525a9cc5f8d3b284204c409d825f07ca1144b7698092c661124c308495093214dc8d58f2924ad4f764a3813b096e37a46f293dcad532e3c95692931c9e43147cd958926aa5fec94d9065195632fc72c8de91bca24e45a596a71f3e34acaf797253182560c62b8f19227e4f7cb8095592ce65b449d5952d2a962d7493e540d8fd6406c719534789a6139ca3f57ef9c6a5fbaac2c93b2b0a24244a393472b965f0449b5585927624244a3934712865614bc4890b07ca503449f825f028246ac49c95ed2f822514b548936ab0b56148868fa4ab0b56144858909268e250c49d908717462e3c5ae9275179e24fc6958f6319d23ee465f8fa5128e4c144858909268e5fd449f97892f8224ec4a389431f02050412f89372d525c9c49c5305928a32a42f18ac5260a503c86293552e826434be089371c5244c4c9b971118ae474aac2c93b12165fd47dc9585128a4d1c48497891286251c12f94c7244a46acb549787126d5aa61e796a8a98f5fd47dc95851f4a595c4a094c71dfa24fa7b1c93b127e5e24484894712164d1c4a1825f07863d8cb0493eb2fea12f47c0813b28c63fcc6fe9502a8c7518c49c4f63a68e2424bc4893b1286251c7b1988d1f01593684d900312715fd649f8843108a53329b2d293218a621c9b2973cb28b3e2cca258099bda37a4c0497f4ad5725141d782412cb25aacb264f5d9f664c72b0fc94707ca38cc854961eafdf38ec0de531db1c2630c98e54e39282251483b888f1fa2538c8e3536da6da3e92912c94709660ff49125911b2225d6c9bc57e791321dd4bf3553baa7654b4bf756dd971e5fecb6e8f5cac3f587c78251d3a7824d5c82c93df23a645da9a3c939127e4d1cbe08937121224ec4a394b12b3632ac3c5975d202e227cc8a9868ab37242449d893f268e5f0449b89472962566c3c5975d202e227cc8a9868ab37566c4848fa5221a2e3c5e78b5d24ea4d1ca8b98ff218a5d04be0893727ee37dc5628adb1f1e560c4858cbf20b233a47dc8d3d128e2514b8095591e5e4fe4a2e894122f258b448489e912163ee49a38ce9127e5f046fb959b128a5c04aac8fa5127644345c78bcf16ba49d4a8b98ff218a5d0449b93f7158a2b6c7c79583197e4164797945d128245e49fc8947296234f4aad8945126e4fdc8868adb1f1e2e3ca1c80ff010a5de45d18e292cca552ca9697512c4e5974bef948f2a29556eaad890b1212251c49d893f2f8224dca58882d2612543c31c888f280a5e2412f83cf00921d74b1185ef0be2534c0458f031e1a41b4b938f2d2b864204bc790fd291e1224ab98f4caab731b49dd97192a5a5d44b13965d2dbe556c801909b0d921b44a4792e70de25334836869b324158b6695902d2ce65b449d5952d2a965c649dd8c6d2c5a6482a2ed6571f494fe67d2965718ad535ea6b893eab3724247d297c1126e4fdc6fb8ac5221a2f3c56d8b5d1f1e2e3c93a9517218a5d044a3890b2b36242449f93472f8224dc49d894729621e2cbae9017113e6454c34559b928a32ac9ab8f75289e58b4c905017927e18e448288fd13d2405a9a3cdf70e5224fc9a38639327e566c4848fa5221a2e3c5e792752a2e63fc86297412f8224dc9fb8ac515b63e3cac1890b197e4fe46549059128a5174a878d2b1f72241447e89e92096552c663956f256245dcbe2990f202f57a4c22901723163eec93453f9ab3624247d2893b221a2e3c5e79275127e4d1ca8b98ff218a5d04be0893727ee2b1456d8f8f2b06517431c948f121662a4a878d2b1f7232fc4a3978920ca01e41d282ef0a3a1ca49fc9701305a3c14867813b025e412c7c0913b24764ac48bb8f49269a5f7c1239693233d566e5e789091f4a24ec8868b8f24ea4d1ca8b90c52e825f0449b93f7158a2b6c7c7945d2782523c48598a9128e5e249ab8ca900f20e94177872927f260b4782813b20963e04ab3545d98b2315c38b89091f4a0e9c49f9347291e24ecbc4901f271e5604995884510864f14854945d2b3624dcc548fb31e0a00cc772504b927e27a48788ac52f823e948868b5d179e556c80185f10bde3d3c8258b6f16965d2aaadd10d171e1a643498ba31776556aa8bd40f2996545c5625347a68e5f0449b561f8532058c9f4534792123e9449d890b015e4d1cbe089472f120e9403c8df7305a38ccb0f582d9f4a630c9da909b266d4d1ebc389091f4a24ec4a384b312164d1c24784851ffe5e2449f90a91f6618e4c168557136262dc1e380af120a23f4c5491d530fa4b8478d83a3266e50acaf48ee529621f9c8c98033203160b649d8909128e12cc24784851ffe3e940579789060e0c0c1c690a9305a24247d28fb3015e24ec4a384b313d25c8cbfe8ee52136495478299190282529ac16d8a91e0a0c0c18383c71f4a02bc4a384b302026464aa18141068e49128eacfa521523ecc1e380af128e62a4aa1927725c2022c9b891d530594d1e4848fa5268e24ec4a392ef074e62d4b79989b26614bbe49d8909128e25147d280af0f1624fc7dc89e925de2d2c4858e3307ca5e248548fb3221a48ac69587290c7257b46368ca9316e4fdc5ae8b8f24ea50445e78cbf1a7a24144a08c57273645e4c3d87f51f3a4a8ca2f8adb315261f4bca94cb2f5e4f1c10493372856) (ReplayFast.packedGroup 6 0x1484bc497930a3a251c4a28ecf20f6432c3e28eb31e2a428c7bb98cca34324dc04791a124e556ae49b97cb317641f4ad58f04a79f24dc04783c72b760d949e7986d128e5f3c8b899091d46510a9b3ce5b26cd389e4a497891e4a3c048ce92b31c4e42ec72d8e6721e63d2ac4cc5ef127d5f763f597dd3132251cc00852112924ccc9989585127a0a1c24d96572af623acc6d95dd0486109409696191ef1577624d87eb2fba62644a398010a42252499993312b0a24f485d92b31ef208f418195dd21aa17ac49f50d5afba25249999899128e241cac2893d2f125ffc49d561986065862959c18f25653ce62f1893eb1b7523cc6d8f571275636e2f5893eb13362644a2824731322514a4783a731b624dcbee8949127e178c79585f10bde1fac79c98db126e4cccbee89492b0a24f4c4c894521aa24fc2f185f10bde51641d387eb291e24e46f580ff25a2020ca9295b707020804b2090df0c72454c7ea92e307264c34b0d4f39af024b8c79c91b0b133523c1d398db126e4cccbee89492b0a24f449f85e31e5617c42f7945926621facc4c849b24565edc10092df26665f744a49585127a636c49b893f0bde17c43f598990936507ca4783a70bc63cac9989789048608f491793332fba2524ac2893d31b624dc49f85ef0be21facc4c823d04865edca4783a70bc63cac998849b1ea6507cbc481a72ba247647d98f05028655547b3522fa45e60747d980832aaa4394b42893aa5bf59f4bc0935b01060eec96f893aaf6f48aca0f948f074e636c49b93332fba2524ac2893d127e178c79593312f125edc8a692012b8e041408191fb0a2e090cc7c90731e09507ea4783a731b624dcbee893f0bc63cac2f885ef26621fac3f3807900e625c44a298992402507cbc058db8bd624fa998d7dd26660fc41f98f799292561449e92f11e023de4b79893a9ef324dc2f5893eafbb24fc2f597dd126d3cae0808f2aa1ff25044a197df22f243fa963d2c71ef155b69dd958a9fab24dc9688fd52ad9527e080949ea6671faca478939127e17ac2f785f1126e554c999855f2662636cbcf97dd078e4fcc4a3894128962512900c5eb126e178ca4783a72f6e4802c6dc939128624fc2f589370fd617bc2f8955331b62514af6893aa6631fac49f85ef0be2554c999933125820c146ec96510abe17ac49b87eb285a25141d292f4a66359442af85eb126e1fac187942d128a0e9499852c18fd624fc2f785f12aa659447a788d90a420c14b9789470a624b02999c7eb127e17bc2f8955312720a1c14c8399052e0e6c14884871282250c99998a52dde22944a39349285a53c44a253498fd64d249ce8944b14b3d3cc525553aaa62522900d201245e498a751cea31d425112a0fc521283d4e764a3979f285b24e449f855f1f4a251c2f5893707f250b49ce93332dae50b43f6893f0abe3e944a393d5127a1a0c91585ef0be23d3c2f5893712821fd4a4783f9273a4ccc49d92492bda250c808939b299a4e549bc8f13304e587ca009277320950b649f89470bde17c47a7942cae372e3cb8d53f191ce56149f857f195b6393a94cd70125314a9e4a0894322f231b462b8cbf2c8e4a9cbf89065228d4de69bc8938a66f01e48cbc3af2cb5431e4a28fab320d557e25b955e9ccb3994a345833a76a51a2aa0c3af2a8264baaf2d48f2bc961064a994ed05be61027f9c51104861ccc394894304a63ea47f983cd077a60cc4a9846506ea431c7f757eb91b62522a20c16902d647b2c27d0ad111e453c4a05945a15a223cca28940a87b3964b3f943d128950d649b8b6f16da061ca978e592cfe4f1c7d996f507a650d2926c9450a2a0bcc908543580e624dcb7a9435010a0efc926984f12a554ae3fa87150fdd498e24d981ca11b250c1e7908cab172e3cac555ef98da4eecb2395ef24c65e629dad211276a54aca2053f18d064fc2af7d13f2f56655caf7558bae323adcba1594584fa3d52c6fd41b31bd3a762ed8ac4aee35dc4b6e4e87aaba04bcc8d4e439c863a1c74e8952b0572524ac2982aa37325243d0868d2371584649e9083174a2e3c95692932c226512b5fd7ab2d7e562cbf552b7a18a4ada7a0c9490d0656143c591b2ab7f4b8c3d091b2aa23439c49d4e2d9c6238b40de50e78d065614a0690e71f4a5444ac084bd128e20dcb2895bf220260ac3cf87a11e82465cc608940aa235034873851d2f8224dc7d293f700922b6c49c951121364cdc6fb8ac523ce17bc2f88f4f281a1a0cac2813b0272251c69d8ba32ca246a487a97c92b7e640c3f58ce92d51479e8f38e3d2b1e59449d78e34aa235f0449b8049281a439c49c86390a3a3e9403c947f2fde54448f3942b268e45ba9d7c4f509ce4ebaac7c6390bde17c47a7958f12823e943419585281545be31c8fa500f2563c4a0916f0c72563c4a08fa50d065614a0594bf2e5e537c4a355119c5a5442a05d5bf220263029a3c843108a5332a88d40d1c6214740de540da21a3e92873d0e7096e5f0449b80490d0601e4a06851531e6523c49c85e32ca2251c09d83f92a224d1c84d82030402502c2738e35287d502e4a383f90276145425b940b1c6e38e471f845b08ae459cc2f90af280650746f9972ea68f61dc9a393aea1cf178c49a4e359c6a38ec857543fa99e50fc87391a6a81b5f0449b93f7096e012456d86831bd237942f185ef0be2))))) (q (q (q (ReplayFast.packedGroup 6 0x82cacc968d31864c8cc498d3b2d9a3d14b92925f2476654c65495cd27be58928dcd5d9237257b449d51b9aca23e9441b95610bd624dcb4b893d2bb25db4880868b299a3c3ca4791b92ad65a048d79823236a250c452870324d64abc3d596ad208e24ecb79820b3116630cb7a989326824ea49198f0500da49841a2832b21a25bfc8838fac9f97594441b890122023f2caec95ed12753f2e4a186c11f9557662f596512d2e24f47d288372a12250cb74893aabbf25044a195df2bb1514e28e9452a67b251c298933ca1b73c0490490daae5748c4b955651aca224fac19c94500f260cab28d65125da404c2f785f1243a24e2b28cfa52ca2595c4a052edaca23e9438f9657128156de6f595b725da43eab28d651128e3d3c4a191212cea24fcb28894707ce523c80990d31e9e250c7e38947126e0f3c7d28101007e4304a4f8f61127a3c9c7c2958522ea3cb489090ee9f8f24dc1e78fa51f8e433cb7a893a9e9f59444a385312cea24dc8098fa5127e17bc2f88f4f0bc6434ca4783e70f161444394893b311642a4ac293f12122237447195fd1dd61ca449b8fa531525bd4c24946724aa24e4b268639327e1b6ca624eeb9e0a630c7c2964d1dd618e449c4eeb9f4a3ecc7a7887b10f2469c77588a912724874af4894129726122afec947278a57f485693faa9730e9ca5c4e1bab0245ac49d5501aa02386ab28d651127d59d62f5893ea027404cbe089369ccb399490850139276404c02484b72cea24f41e7957512724c8449f95ff2bda5f04c0289450a2a439cc0f9013127624fcb289636b03f48c478091ab2dea5024782981f29f155d649c893b202624fcaf695751289404e49d9013128a0bcc7d295ff2c16601449c990712824b847d290131276251417995ff2c1660140b190cd04ba124497e560b9f4a24ec80989450a2a0bccb05917f2cea24f44a198f3266638dc1fc8531096653c498589410e2a53d4a678fb3032e37dcaff893f1ffa3e9449d9013128a1454179960b22fe59d449e98f31c6e0fe429884b329e253d4a678df700f20824a4790d9076659d449e893b202625147d298f31c6e0fe429884b326de53c4b05851505e645fca7a94cf1bee01e449f948f2ca243649b883ab26b53ff6a47894500f217acb3d8ffd263953d612e8f0f127e1a0c84d819f29ea24e4bf08df90276617c2244df99e0a523c2f78df9265e469ab05cfa51c6e24ec809894531e60fe4a7881972bfe24fcb0585eb2132533c0678fff1f0a638284cd0131bee3e9471b893b128a63cc1fc94f12616250c4a093330e2a582c9758ffd127e17ac0cb92312132490c29880792bfe0bcc28a8f5d1f663e147ff92d52326538c49c54cf9c6e24ec09d84b3202625147d2940d00f21454bf794ce9fff59d449e86832c99582e49d8e372026251492198f307f253c40cb8fa5246212cc6fb807905e6145449f960b249a0da4b288fff1f663c1483b91fe9c6f24fcb288946a5c324fc4a396f11285404e49f901312764b8418284e509e61e2cb3a893d127e1a0c4a195851c6e1ca44a085eb2ca21fd4c1389471c664cf4a4784b31f665214aa18f851e4e0d1ca949244a027178c49a52e19c6e24ec1f792e10ff61e2cb3a893d127e1a0c4a195851282609c99987152a5617aca4790132ca22064b7a85ef128e38cc94485311f0a25ac99e983f273224e47888f2730f648fc76c9529306a4de4a7d93770d761ad422986ef214a223c9979019234e192c44f9234a5c3250c49f893b2cea24f499985e32bfe1e2c341958507de17ac71b8941324a609cb28948f128e38ccb7a85310966608494492e11f0a25ac0809399283a3c9c83b9529265938de49f893b2bfe5bcc92e9651128d55764a3940d0276557471b547b928e459c08281030a2a51ec98d91ef23e204ec7d98e5b2e6952ce1d78941296664ba9d8d53323024ec29dad47f276959d6b3a89472ca224fab3ad8f307f2064cb3a94f1128959d649c893f2cea57b449d5455a21a3e92b3ac93b128663ccb3a94551bb60c2cb815455b1e60fe40c994f1128a59d449f85e3126a1e2cc0285eb28aa5bacc49893724622504c13970caceb24fc2f189352bfe17ac49b549fa93e24da939c3f90936628a8b4cde91bca08f4bc05333a6665a04bb6893d127e1a0c4a4855f2c795db6bb685eb127d616e4a0824330b645a2bb6c93f0be24ccc49d976d24e659d4787901d12914cce49f9333127a389ca4785eb1eae24ea999d3332f1256144a4855f060a0fbc81f4e27a91e389c1c98303127e17ac8d0893a9c4f389c99a93332f1259d44a4958525e239349808947120e24fc2f58937011e24ec10598a12ffd3936a47893f0bd624dc1e391a112754bc6978919d127e17acbb6893a9c4f389c2f5893e9c4f389c7268e511ca6516c9999789126e0f1c04797dd2b760d94c8f8907128e5164c4c85571d4645c4be79442b1334cccbc48e271ca6516c49b97dd323e394472695bb120e251c49f85f131324cd4bba93d507524f3a713d45b127e17ac49b97dd221a523c7138393127e17ac8d0893a9c4f4ccc97897891c4e0e5c49f85eb126e023c9b390bb25663c04bb6893a9c4f59d49789333291e24fc2f58937078e023c713917d2eda24ea8bed7891e0243948ce812d256645f4b6c949d03925242beed7dd0fda1f9c49c937712824ccc3f5808f078e) (ReplayFast.packedGroup 6 0x5e1c93f89471a7a560cb63902d29ae513c62b97ab2df950a67d28945221a01e470d82fb2852523c1d2851d206a5e349da839b0aaa08047fa90a11cfa39d470850a1a81a24e44a2893f0c723e94c608941111e01e428e83a524224284098812f0836102420a8fed31be3e927f6cfed30663a1484d82012392464ca0e96cf1cee38148f48952ada7506c4a04e1b9c365b4c49c9253127d5b4e38f89412cae3e9270dcbcf1c362e8cb69940d171e645c5ae8939127e18e45a58fa5195625146fb9951158a5d047cb928325364d5478b9583249a1ca438f87310e5e250c637894118b25e1ca9397c3328e46149dd893715b65d8cb8c93f732424ee4b6f94cd0fda41ac6748d3d2091493649c893f0c72222c43d93ff105e5332b67c9450a2a01e49088e652d9d43664a389450a2a0bcc29890d9249a0ce4af04e1b928a24e449f893b291e386c4a197871ed55b4e49d8939127e18e4b69893b127224fc31c97571276251449c893f127a386c4a184bd028a14cc0c985151f4a01e4897893d128a064cbed512fad461c7c4a083af225e42ec4a28939127e24ec49e8e1b0e3e25043999816a17742ec8ec94a2ada75d5c4a34e1ba2be064cbed5951a81a2e3c93a8b4b218a37dcca85071b1fe41c48bc92a2a7db32ac4a289471a7a40b49f64f65979e51547d297c121e224dc56d8ac527ee3e3a904c3cf294553e649b89450a2a0f3cb6294f91e0a08fcbe58045241153aea759022a093504c76256fd99562514aa5913b27725d8c98cd55926315656aca9022b0936124b7e94ccaeaf3e94412888b2eae250c43d893f209224f42f596e8a09324fcb5390489f4717ac31c893b2dd2250c7d196ef12825bccc055319a5624c628b5c94500f2145417d83a51cc93a267cc973d179e61d4bd7978715b5635e5e7962a9c3f3a34856888b04865322842c93715b64fdc84255518e3e5542897c945128e090412a912eae575cac49b54d58c7224e2a61cfa51272229439485eb24de542c49b83ef110a530c93290ad128253548a5812d1f69403e8078faaa6bf250c409945503261e0c2f18fa52b2654ac2f5948f25ba250429a935f00e6384c70e8e1f2aaa635c937851107de4accb0758d7926e064c4a398d712754d7e4a1948f0e52178cac992dd0bd624dc40987832a56250479585f11f4a4d7c74454f7928617ac49b88130e521fbc96e948f0be253dc49a952522d614d428a819312860bcc87c8f6524de251a8b5c9452a5625047958e890a6a4d7a744c5ef128e0f9cc518e892b0224ec867916ab147251c93998a3219e42b470d887ca6bf25044a1881328aa064c394926f26be5b4c288907930461234c2d8f04afab243cbea52aba556551c94693e5259a4502c1cd83912793fce9aa8f16ad7f654cb5f93bb195657b46364ded9bda37ac7f953b5a76a48e277fceff1df661126f0cddb1bc2431a946d28d1dee4a3abcbd28d2f2e4a2a98bd09b0bee48a286dd23121b544e689c97dea7db4fb4b289316b06760cc49a584f9116613aa6ad4d51f49602e1f7965130153a1e7438fa49e573cac49a5255a4aa24d2835c82b20d54056ac29014b227644cb805247860a5944923541ba8363e92afbc52d2ca257dab71d6e32acd5d0eba197d2aee32e3cbb85071a18a63fc8384e83979e3e3aaa4c7552a914c66b399023a56a5e5cbbb928da51a408ac8bd40d322d49d6a068b8f24e944368868fa4a51b4a34b289318aeff5944bbf5697ad2e2522aecd5d912915446a888948ab1f563c4a455bfab7e2522b73d6512dcd57beb2895eeab0b56144a452cbaca24b2abccd6512f3155deb289576aa8f5944aa35713aca25c4ab55d6ab12914b96b2892e4a4f3594493c5161aca24582762d6511d893bdeb288ef69ecb59447b25797aca25e5a75ad6511d6944deb289136b2775944c9d5407aca2501abe3d6512f8d494e9298948a22759448895425aca2509281bd651206d473eb2891cea8d75944a3550d3a1a6252282fd65120bd3976b288e5ca9835944a605829aca260a2b8ad6512e2943e6b2890f8a5435944950563daca258f2c76d8ed1291515ea2b8948b13f627c4a45831aca260c2b70d6512dc15fb6b2897ecac1f5944b075035aca240d2bc6d6512f19435eb2890d6a44f59449135287aca24a1ab78d6f112915a86b508948acd75944b35566faca259bab57d6512d5d41e6b289078a52b594494a5493a9262522827d651209d40feb28903ea0cf5944833524faca2493a836d06d129161264218948aedb1e7c4a451b98f4225227e5c78b12915b6e4138948aac323844a44fedaca23fb2b7ec84512915dfebbf8948ad2f1e2caecd5d92d2e5bc4b7e569792825944b4b893d106e55848418b8f2db63f2caec8ba5179e3e9462c91b92f12241c65f948f0bd65db42f88adb19d24ab47279293218a4d54ba0962b30925764af6893ab093250c394953530923a0c69595e9200624f48418b8f174a17ac49b8adb0bc62b1472793552c5631b49dd8943255a4a4c862974127825264a30808f2eda33a4a4796511f0a1b04b94893b1e5a04e40a296f3318638a4b668d3b2cca48ecab393df26d25564b3990bd2ca260dc24d819121ca4674787823d299a5ecca3850bda17a4a9475c97252dbe5b449a69676a007400c45e901d1e1e24ecb408c6d27764f04a4c9461126e32fc49e96512de6)) (q (ReplayFast.packedGroup 6 0x5e2c5a698e327366444b438d3d1a5654aca65819330323d945e78df7218a2e8c94d946124f22b14832923aaf17315ca2a8b8f12865dc449f85eb15b64ab49498f8d07ce44dc7768cbf22f231b4674902d1f16431494e92a31272638c80f939b1a7a560449d8b5d278a5a1c69592e531d63d945e78df72cfe49e4ba5978aad0f407c44787292ee25a1cafc874d31cd5e2e832978aa26f24fc4a18729226e24e4afc96a3105e533289bd137179e386ca2a8193174625041f395bd1a562e3c4a197710bd62b6c95692931f4a24dcc63853118b21444674902d2302564c2f1926f291e4b745628d3d1e56393c86292b726aa5d0449d8b5d127242a47b291311c5257bc7828ca900e6091cb2d4e1b927224ec5e79455171e250c2f58adb255a4a4c7d2863921e22b1472790c52e824adc0c98ba318da3d94714926f1c3544de4a083e72b7a250c2f58fa5318e44dc937948f2eca24ea89bc5e307ce417c695902d12722f3ca2a8b8f2ee217ac56d92ad25263e9449b93f7158a393c8629741256e32a465f8c59128231b46748b4b1f1e5fcc9dd8f75259e4164aac92b1226e43dc75a971b2f2e2e8cbbb9083324548ee714923aaecb24dc1f38531305242a41a583432ec96386c1485e30616544c2f589371f4a57fc29898c70e520f9cbe3923131c200c41088209283a4b741d683b724a24d6c9378fd29c3732fc4a083e72b7a34ac5e7853118b23e948168d3d2152386c788916100f2535a70dcc59293233a4b6696c324775994bc552e598da250ca2a8b8f19d25dc469e83e7205a3e9469591790a625b347768cbf127e2f3c2f5952b15b624ec93a819321523d94a6590f117465b0c86292b731fe4d5456297fb25ca38a4be1923b195259949ef8e1b29d55e2ea3093c127765b04bc59594a187523c2f1941c9f5f12f47d7825f0502430a928d2510fde523cc47534d997e250cbef934d198e54eaa95d52b127e250c452950b2ddd54ae4a183e720be2514c1495132a56206c823948f20c624ec1f3982906160c3494a85310a223e94a3598052dea4cf4aae8f05091a4fa2831cd3d28aa2e3c4a183e720be2514c1495132a56206c56d92ad25263e9449b93f7127e178c5628e4f218a3e6cc928cbf208e523c654902d22f214446958c6d203e560449d8b5d20c64f14b7a933d22623ecc78296dd2f2200f494d8ba3239e38a45e7971125c9473e49b853107ce3e9466996cb239e0ca483e8f1d1f65420ea1889431f4a51545c78c6d21065424b0783ef0a2264acb4d85e3158a4a449498f251286649495989409e4b023c5e78fa3205a17ac56d8f251c9e250462b90c5304e5d04a479647202a4eecb8993972a8624eab07d53512854ace792953512853c96a848fa528623c94a2a851103ca4acc1f781932c1e3f847d14f25a8625424a47945507de178c24d851103263e9429a92951e4a15647d18dd9256649ccb3781e103ce3cac22594ec9e4b14441f781932bfe583c7da8fa31e4a5ac493955099286542ca8454318bd624da9afc63926bd405649f85e3158a2d2c49a8bcf28aa2e3cb159857291317ac49f5651a06e25144e2969a9f4724fc4a185eb126e251c4528fa52a163e8c49c54f7aab25f5a9afd35f29ed5f5e69d9673257232a4be9894719d2250462c97d72dce5944a445913b2a6644aadfd5852b7e405270dcc6d2ace5c74c89516b99562514832970ea9fb24f45d294fcac3b4a0cb0e97aeaee33e94bb8965712815dc6bb8916b12715dc649c893f0c722f3cbb88c6d1286386c6958b4b1f323e946558945221a2e3c03c92931f1a50c41d28ffb28365b4ca2d8c57111e45e4c7195511f3a56cc5ae9951128e34f456292a325065d0481692271f2e5eb4b23893d17464d5478b93bb2ec65c649dc92b1204659cc87f943d2f825d2aa18c939127e3e94a1898e32cae2502a18cfa52862386c4a383e7179e2d2c7cc8939221a2e3c949903115b63e2c86297412ee24adc7d2893727ee33a44a18729127e18e44a2850f18da34ac8bc85e316ba2b147c797c327da4eecb8e8c573242461c1d782471bc2064c93295b7314550c6b2b89409fe72d2c49c8f9725063fcaadbd5b7286140c62f5893eaee33e94bb8965712815dc649c977122d724fc9c7c71f30924e3abb8c93b0e3e24e44478fa5128a01e4bb883a5127e0bec7fd916b2836523c81886392f9a3a349c7945b2b02251c99595511fee1f9c2f591c7126e464c82683c9009249247728203285238747d9916728f606940cf813b2c2647aabb8c93b0e3e24e4447893f1d1a4cf449c910d19d25dc438f888f127e3a344a38d3d271e4cac5a585e3158a3e5c5ae9283179e4d3cb618b4b1f3224e48868b8f252624fc2f18ac51f2e43145e7974131fe386c38f888f1d1a251c8168d3d19d22d746958fa51956548cb7e82f312895bf6c60971518ae2e8ca3093550bd658ac56d913f27826484b7e4ff78fce3fda9a7d6c316963e645c79293218a5d04c7f8e1b205a251428e8d2b1f4a32ac9e38f0530ea64acade95831746315cb8f913f27825994b7e5595a7be5652bb8d7710bc624fabb8d771127218e449f577192722d74447871f19d25dc44a2934f10f6251c995905eaee32d2c7cc8939221a2e3c949967f2e7a43147c68ac525065dc494d8f731bce3e944a280791c3634ac6558193127e2f3c5d18e8d1eca) (q (ReplayFast.packedGroup 6 0x104ad18e89264a33a49dd83af2a42654c65497192ade3b14ac894e50bd644cc7df85df2e95577e7d289431276577c3998c6f1272638c62c99512e82591c8ed8fa5293256247c197cb1d3a44dc69d8b5d12763d148868b4b2ee25d6caf98df72f822b14ba59085227644ccb7195212561577eaef8ba32f825ba2aefc7331272638c8ed8fa51282250c74e893b2bbe2db45b7952f278e061c7aa84a11bd9577e3998c6f1272638c62c99512e82591c8ed958929323e0cbe58e9d226e34ec5ae893b1e8a44345c78b4b2ee23a249dd952132a64ac489996652c3a5c7a958cf451a565dc47d297372ade4ac481196732ab2577c67455899272638c62c8fa5128252648869589171e2d2c7cc92931cb2433c5ae973d218a5f2c74e851132562e8c9aa97fb28c244dc69d91db1bca5c9431c8d2b2ee2178c2f5950b24de2b1449b8adb128631bcc6b93f7230a591c9dd927d2dbe5484ca997372ade4ac481196732ab24b1c6748ca9074e1fb41e4824700f20bec7a483272b2e0ce4b5a50cfaf96476c6f28939221a04bcac48e591f4a638c4a08c5929322e3c31c8b4b1a565dc44a39137219e61247e585eb0bc6434cac785f10bde5ae449b8adb2fe62b14aa9893d174a58449fb942331ae5e24a3093c1179e3d4489d96c125525cfc8568423048e32a47b6956f256245dc9638b5d1ebd5cfe4a3973f2222485c12f8942b1c7638c9c79137128d5f2ebe589410e3e22249ff85f10bde43b4b228938af9724ecbe589392d3e251c2f7956aad3f5f04b4f9937126d55ae44596a72ad63a32b4fc9390e525a7cbac9137128d5f2ebe589432d3e4e3489b8946a71b4e3449c57cb927624f47d285eb2dd15a7ebb890d32d3d476e8ed89390c7244dc4a3926f0bd63e9449d8943126e01241e7948f2f9561e6c9090f11589476e2f5893712725dc474e894712766124869958f220224f4bc48083028a079410591daa74f06f44cb81c69d3b5dc4b4b8938b1c7638c49c540fa996503c74e8adaaa43654c954551baa3654849d3897130f1651e9dd9719328e5e62afdd6652699416682c95fb2e1d44de49c91370a2224fc7d283e70c7237dcbe683a72f16250c394893b316624dc0578f2b249214c492391133152493c7848031219e3b949018639034a17bc9b9991aa407480c0d5991b2a6a5cec9e2936cb16717ac49f578b927e17acbe691371bee24fc7d283e7126e5e2c49d98b321ae56f409d95352652457a86bc3a7126e02bc79598a91e095e2ebc597cda26e24fc31c8941111e5f34ac098e32ee21fd438f90d7127a37dc2888fa507ce14c494395f7248e493cbc3839b072e0e7c1c896810332065c49b90a92b020f9c8b6825f2a0a50748c991c72a92516c874970aa153250c454893b315242a49e2936d2a863c14a0e8f2720ee37fc8c9932d1f0a469c8c68f2d2f46414289bc93b127e44dc31c8938a26f24fc89b9709009217ac49b5709aee25c244a087f50e3e44dc2888fa507ce60c4bb89709128244dc90484bd0fea1c7c12f91bf23ae6494a8987ef12721d8480f5925aee25c244a0913704be482425e91bf23ae64941f385312f0e3c74b048939126e5dc44a087f50e3e3e94447901f31c656c4aa490a9304a464c7d9948f23ca05a4afa5831927a60c4c3f96e8a37f5e1c49b91bf0be214c41f3970912821c7cbb887f52f0e3e9489b825f097a3c7449c888f291e57c4ca683e70a625e1c89b82b918de097c25e8f1d1f4a57c49a851bfaee25c244a0913724120f9c12f8531097a3c743fa871f1f4a46fc2f599250eee24dcb9c893926ee223cc71945b2b624634b1b90a92e2e464c78092311f6662ec0b695f4a6a351545c78adb255a4a4c7d291372dd22e8cbb8970912824824b7a83e704be14c425e8f1d0fea1c7c62b8511205a4ddc9a898e326a6516c37d86ef0dee34f485490a71f9a609469595271f4e393c7d9844b31860b54c439355283a2f3c7c2821104125feca0190712c5652ac74a927903565d92b84c531226e097ca2a83e72e1242c497295e50332065cb978fe72f0e24dc1e79501008a24ec25e8f1d301d579649c95e50c7224faaf2d1372bca5f1c49d9637127e49bcc9b85eb126d579649d91371bb2579416798291f5e24fc9cb98e0abcb515428890b125ca0f9caf29137219e631c09781c51c623e4425e893ab18f631c28890b125ca0f9caf28f05219e24e4c2791370a6224ecc12893f29623a32c63c9370bd624faaf2d4552bc94b961f392e51f4a24fcc63909b0a6244dc12f83e72d02523cbfe93d9236d4b9694a8fa5127e631c1018201216244dc12f83e7291e17ac49b83cf25ca3e9449f85eb2dd224ea972d2e5272e00fc795979b1ec20eb474c935b0ac2158c7bf9259326e49bca2053d992763e1449b9937097a3c749ec98c330214b9689b8fa5127e631c2f58937079e523c298825f07ce24ecc9b84bd1e3a5bd4c08d26f302142c62f1893eaf1724dcc9b893aa26f44dc4a18729127e631cbc5888921624ffca66578b92725e2ca2a83e72b7a34ac49f8fa5171e250cbb885eb15b64ab4949893727ee44dc7768c6d19d240b4c71952b25ca34f45ae8193179e3c44a6590f120e23d948628ac531d65f0cc90971d2b3a4aa494c9318af1751545c789432ee224fc2f58adb255a4a4c7c691371dda32fc3fa872918da33a47d2902d18ae) (ReplayFast.packedGroup 6 0x5c74b71894519566304c0d958b22d644e49dc941327be55648ee98892aee5354a478479091e469cbbd8f59078259a48878d3b2dcd5a3e2f1893e9d6f3adcb4791371282250c38a893f127254ac4a394d5111e2294c3252959f4624f275bcfa5179e5154b47893f1d6e4a54a92966b126e2b6ccab93f70bc62b145ae8f9797466484b6f566b8bd624facabd957128a24fc8ed83ef2cd54a56cab8cab1d6e24fcb478c5728aa2d2c5e78b8f252a315c7d29455169624e45e7893f0a222e3c6fb8ac5291e17ac7cb98572caa3c5cab693bb17465c6449d992b29063d1294ac93d252a5c649dd94fd1f1617ac56d5295a8aa3e94288992b32ae251449f91db252a1564101951aaadb2e3c9aa8f172ad9549649f85eb2a4a2e8ccab8945226e33a46559413179e51545a58f99171e4a4c7cd968f18ae3e744a092952d8254f4ba094611d6e591c49f91db1a5624dc56d8f8b26aa50648b593b927be55648ee848d311255dcb77893b217e0d4c8465525b2ae251449f91db07de59aaa8dcf452a360e1ca9298caaa7b51545c78f99252624fc8628f8b0bd62b6acabc93f23b624e4af6893aadbf315c5c796df32ae44e2b60ceb71f4a24fc8ed92950ab25a3c1f789390402080cb6090bf2cd614945d1953d2f5657b449d57ab9f4a2f3c89b945516963e645c78c5720ca0bcc65f851119d232acb62893b16ba4d94ba096472f565c04aac8fa5179e44dca2a8b4b1f322e3c6958ce925263e6c7ce92a31e324f7c49c893f040637dca4785eb2c3a50d4b5e98752e965b7c96556c1927e476c49c89452bda24ea75bc93f23b60fbc49c8eb720be2514af6893a9d6f31bcb478941128e5bbe49f8939114a542cb775295927e476c1f79294b2a72e3cca98eb72d815a3ea478fa5127e476c24d83ef28aa5a3c11e967d0a224a8487c92231cc23a1c1a8834d28623ecca44954312754d7e89b8783128e250c9af94cd26ba24f2950c30b2d1f51547d2893f23b60fbc2888e87093625c4b47893f0bd624fc8ed8939254257b449d52a1927644dca2a8b8f15b63e945a592a131f22b1449b93f7127e476c4a3984107de14447438fb32c7a3e8c5d18bcf1f1e3e649498f97218a5d0463697c3128615644b88ddd31fe560c24d89390402080c6958ce92de63c04786812d299242bc8a5945b30a646946548c592d7e4e4c82c956f27be5564beb8fa527ee2b145e7945516ba6482bebd7d71f2a32fab47c94531820ebca3a8247060204c409692151e023ed401882b32d1e5552c20c9371f4a24fc8ed849b07de090cb3e84611cda119410082032c7a1564c2058f98bc624fa950cfa5127e476c95098f9089a515428882030936080474f8e110366148c1f78fef1d0e453c847945b026258bcb70848d09065d0c49b8fb31e7e6154b3185f10bde47bc19491f0acc73e9449f91db2542080c288849b040263e474f8e11089a423c1f79663128a5b84241974328b6476449e4f3f8bc624fa950c5590a564a82c7cd4551f4a24fc8ed83ef0a223a1cc7c83ad1e7e090cc41991b2f8e00c486157c7825a5f1ac8dcfa528aa24fc8ed83ef0a223a1c1219883075a646c857935b30aa50740199691241a17ac1df89369e7f3e9449f98f9075a476c24d897104061444a648f3f211e04c4a8297c72aab0a2c01895551fd247f29adc5e3127d63e67d28201040654f449f91db0a22126cc7c935b1c2224fc8ed83ef252a44dc7d2893f23b6126ca2a908f07de453c0d99663128a32a45e78b8f16963e64949974315b63e2c862974131fe144474389371f662ee49ba945b026240b46958ce9091a43dc2f1893ea1ef2b14c2a98531f1e3164ac1913f20b24f7c8ec893d17463e7c2f885ef2cca552cab7955921ee5644845978523de1e249358f06a3df5e1439791db21f2544c8f7908b08765e1493595ceab2344dc6748d3d2dce5644a529570a3df11248f7900b211648dcbc251d9927e476c49b81b302620fbc299969b0be217bc8ec8145127547668ec844923de5e14805908b29e55d0e2f5893e9fe750345c78ff2a7272e3c9f08f8f27764e4cba15137927e44dc8ed558f8c7224e295cd2b9255544de9998fa4b0eb2e3cc3a956ca3b724e48ed8947226e563c2f58937311624ea8edd1db127218e493751db979e476c7d2893931c63164a4c95891f0631bc4a197cb1d3a44dc69d8b5d1e8a44345c78b4b1a565dc4ca897412c8e3ea4aef8c6f16ba24e4c718c59221a2e3c5a58f9923b65c94b3f973d2a424eecc3a8df72c9554862f5977118de24e4c718c5932a25d04b2391db2b123d147d294991f065484ca989432e4a568c6748d4d1a9e21c4a708eb1216a24ecb3f910d2eb656bc74e91371a762d745a585e31d89577eaef90ad16ba4a0c2f18ac4a15b4eeca9099530bc62b1485695a319d24f7c81196732ab255bcb9b85eb230e44ca856c93931c6316463790ad23b63e944a094992b123e0c4a197cb1d3a44dc69d85111e8a34ac78296cb1eaa090cca28e1f19d23f9cca3806d232e32a2941c939221a2e3c5a58fa51f2e4a0ca7e8f170bd6615a762cadb18de250c62c8b8f2ee23e94562974b22665cdcab78ec52a665ba45d192c89f5331bc49c98e318b218e4ca897412c8e25048ed958912863ea47d294991f063a7489b8d3b16ba24ec7a2910d171e2d2cbb88e8d0e66577cb92967f0066)))) (q (q (ReplayFast.packedGroup 6 0x5fc4b369771179e63fc86297412cae315ca308f1927be40dc5d19355127a250449b93f715b662bc5ae894318de44c4b23956d283255bc7cb955925953e7e695913719d248c48328cbf195651545c785e3158a4a447d285eb2fe259b4bb88bcf31fe4314ba0965718ae518478c93df206e2e8c49b93f715b6251c69e902d256a2d2c7c78f9f227e5c04aac96e72a5a39bcaa55231a4620bccb8a85112fda251ab8ad715127a3e9491894550a225b8ca4780790bc60bcc9da83ab2ee243e4bbf85532706403c0df813128fe46242f589370bde17c41f7871f08f2120c24698af2a165e1449d894330363abc3ca94d900923ecc79894b328b6390ca688e7f2cf95c562f185eb1f4a515491889372dc601e48c497710a220bcc87c948f276a0eacbbf85530ab24e0cb8a81e524ca07340e595d5128e3e8ca9c84a7235661bcc0d8639298548c617985e30bd63e9449b948f032e403c03c96e30a2248c4ad2967b1c5a3eca918cfa50bd624dc49d8e2d246251a41d583b300f214449098197201e523cbb883ef31822ee45dd912b034207d42128427319e11e47459407315e250ac60d13728aa065c807888f0c723e942f18ac50bd624dc56d98c118ae34ac67497f1171e4a44b3690c531d624ec5e78f9b1eb651840c98ba326aa2d74714971126ae4f7c5a58cab27ee6484aa5913f2ade5564716923128d20eac1d980790a22484ca5a893d0bde17c4a47977107de5b8c8338e6d1f6648148c98ee7295a3d7cbdd91dd311255dcc57950b12866144745842502625e143ca833f24a1419e7d280790a22484cbb883ef085a11e419e90669d1724dc49d80491d1639b47d2945500f25b8c288849508f211f42078e7b20ce5dec81781bd1c963a6a716c93b28aa06647d2977107de01e4b718511025e38b4bf7987722ca41fc804896b300a11c48fc52318bc63e942f598c1126e52d40cb900f291e01e4b71945b048a3ecc9029193111e471aa5ac1970e3e403a975d2eb296a569411f8fb324624c5a8b2c93b07de3e94a2a80792dc61444097987722ca41fc021972ea01f5dc47d289410936403cc6056e3adc63e9489b945516963e645c792931f362f3c75b819f1772064c5d198872e824a6c49e9681127e476c49c909b1a5633a4be08e4912762d7449b8adb2416250462b93f71f1651849aa8f1727824d5c9ef94d51bee469cc3c8ac52276654c81e956f2ab2504c9a5894527720124ac998af18de5b7c882934b20ca2512882d2cb197e4414a125593a6962514b719406a773504c89b8ce928aa3e945e789391c92315c5c78b4b1f324a4c75b819f1772064c5d198872e8224f449f97c124162b6c7c593551e2e4f0449b93f716ba61e489d995323b624ec81e956f2ab234ac7cd929b28c24d5c9ef894112865f7cbdd91dd27714d2ea09913719d251547d28bcf1272392462b8b8f16963e649498eb7033e2ee40c98ba3310e5d0449e9681127e426cbe0920b15b63e2c9aa8f17278224dc9fb8b5d29aa61e489d995323b624ec81e956f2ab2469c4a0871f291e34ac7cd929b28c24d5c9ef95ed0fea4d2c4a197df2b2632fcc6192c32595504e89b8ce928aa3e945e789391c92315c5c78b4b1f324a4c75b819f1772064c5d198872e8224f449f97c124162b6c7c593551e2e4f0449b93f716ba61e489d995323b624ec81e956f2ab234ac7cd929b28c24d5c9ef89411956504caf691dd12864ee6c449577315f542cc57503d98ae44ecaa5903d195657b4bef556faade4ee44a2535798ae4f04b478cab26ae45aab47c94123b657b44a18eed254d504e8ed8ce9195232aca9695ed1dda250ab71d1372dc6504c7d2893f1c9225047768cbf179e426c75b945512722d74b408193127a5f0449b93f715b65a3c56299211276476caf697df19d22e3c5a58f992526067c5dc8ba3310e5d049058f8b26aa3c5ca2795671e9232a4be9956f2ab234ac7cd929b2b0631b4b8e92a927be06941f7851129aa523c23c848f0906469c215985f31865b349654e499f4a3adcbe089371276069449f91db0a223924b79972e9e9334ac89b8ce91f4a2f3ca2a8b8f16963e649498eb7033e2ee40c98ba3310e5d047cd929b127a24e449f97c124162b6c7c593551e2e560ca098b5d126e4fdcb478ac5324224ec8ed95ed18da5c74a27956725524f7cb7181a507de51d44a08c572fbe1c54776903d269a5c047a49864a8275b8c7d28bcf226e51545c78b4b1f324a4c75b819f1772064c5d198872e8224f449c893f2f82482c56d8f8b26aa3c5c5ae893727ee5a3c5629921289e3e6c94d958309da34ac6748945195663049ab894118ae45ac38a954b27be4ee4aac9413128a3e9475b97c1126e24ec27681a5032e066449f91db07de1444c1796ef08ee601497f8424addf5bbc061923125fe4bdab77c93f1d6e24e4b40909b2dde18e48d356ef9f4a3adcbe089371276012449f91db096e13b4c608941128a5b8c2ac81a512e20804101851108f25bbc7ef894722365deaa09d7df282661968ee98892aee535444788a530c9446e1e0911aadc73e945e7913728aa2e3c5a58f9925263adc0cf8bb903262e8cc439741127a24e4b40893f21365f049058adb1f164d5478b8b5d126e4fdcb478ac53242513c7cd929b2b0624ec27691db0ab2069410082030a2234ac674894318de60bc25b95ed0092) (q (ReplayFast.packedGroup 6 0x63448f089471e5a18748fc8fc32fde061c0c68f131c8a3c129acd3451286522cbb8893f127624e47f99359096654d44a35359a9165dc44a093211be20fbc4a2893f268a250c7f9919300f224e444c8f090c72178ca9a85ef26b218548e4909b21b15b0e17996c52d8640dc25b8e312d025f0449b94f9079e5f8c8918e3b2b564e9c073909b0c723b7a81bd48b128a41946558cbf322e315cbb88bcf1f3a2d745a58f99226e51545c7903717460bcc99085112d8a4d94ba094611e3201e449c8ff312822264674894318da5eb48bc87152e02470caac8f2f0ede52b4b9e93552c564eecb8c952d21c65974bef97c12329544ea89948b2ee20fbc28896512d5d4d16a45977107de51544a29321127e01e44a08def20ee37d449d8f09127214447f984b7268a154c2ac92392a2613b426d85eb126e5504a3f841f083a125485795ad242a486487d8e8f20d260949e88e7d31a20e0ca688f332fa951fea459771127637d41f78df128aa2514990893f096e4d1491c9541128217ac49b84db09da464c03c9077127214447f986390bc651fca45894528aa01e449c8ff311325dc41f78511213647240988f471e865a4420b94cd297652baa3fc1bf28fe49549148421304a3c1473192152a6a6372b48d6912429550627695131276522cbb884b72642464c4a2945500f225042888ff325ba034ca3f871f2a826364a688f3727ad48e6a459771268a24ec0b19321127e464c6f790771bea38c4b40819309ba24f491c92dd1276522cbb88945264201e449c8ff3128222641f785110e3e18e4821908923865f947738857299a4734ae293951d963df4c1252399272522cbb893451276058c6fa90771bde37c44a29321127e376471896812f8224dc26e919300f225042888ff324724844732863928b649748218de901fe384c97591a72a7138c649d948b2ee212dc4a29455264201e42888ff31c6224eca4597712642464c4a2945500f224e47f989411132144496e80d3037e5ea4a3f84211c2e390438f86391e0a5f9472f8e69250a552481c4e31a4724844732842121f642bc7828e3b9c7638c48fc53459276522cbb884b707de51544a29321127e01e46f78df502c63c2449c85111fe6124c31c9345083e126420e8e852a261e543cc915b247240fcb57904f21da18541d59895127a5a04bc291e11c864e7c4a34e859fe624eca459771096e0fbc0b18df5092610744a0871f1be22514990893f00f237bc28885eb126e3a14a4582f312893a167209239207e3a141d590dd28ce39ecc0d977aa4bb064c49e96811272522cbb883ef12763fccc1f98c520d65332c1cd6571f49522e7d28939127e476c1f7948b126e24ecc1c925d12821fd4c48969b1cba602cb9680ad2e19624689b893f23b624ecaf6894319d22f3c5ae948b1fe64974c48893727ee2b6ca2a8ac51f1e2e3c93a94cb218a5d046368c5712823bb48bc96472d7e4b3caac92b72d1e3cbc9dd98390fea5f9cc888ba31c5259949a690e311321bec90f876f197e604c983933d295a2d2c940525d927e476ca458937127657b44a18ff324ba54d44a353079276476caf689431fe64c1c8415839927624fc8ed95ed0e52250a92ec93b2de657fc92e5083927644dc8ed95ed1fe617bc8419838a91717ac49f52b99fe654d44a350e39fe6438c95c95351a793e7e90a812d215e5a46b48842eb1a33fccb5398d09fe724e47f991db127d3fce49d893f1fe63e7c4a28fa52bda250ca45893715b64fdcaff96f33016497449e87292a5632fc695913719d23e7c4a28bcf28aa2e3c956929316963e2c95b8ca9218a5d044a398f9158a3e3c7ba905927be31b44a1893f315e31645ae92cf324253daa95c947128622943c188132a561c2cc72935f2436542c9e58edaa91717ac49f552ba26e243c841893c9fe724fc4a08f9f128a476c7f9952b2bda24ea7f9c5eb1fe632fc7cf8ca91282522c4a1917928ea315c63693bb2e32331c6fb8ac5252244dca2a8b8f25263e6c5e78f9d25462e8c6958ce92fe24314ba097ad254e4b3c9ef955923ba44dc5e789451952515467493b116965fca8eed1dd311262bcabb552ba26e064ca958fa2a917476c7cf89452bda24ea7f9d13723b625047cf89451dda250caf6893aa8eb51d47f985dd15893fcea3a89411f3e251489b85111fe624fc8ed83ef29165a644a195ed12753fce5d1893d179e2d747f954759f4a24dc9fb8adb28aa2f3cc7c8ac51f1d3e7e89b893f23b651547cf947512823e94b3e89431dda40dc5d18cbf22f21c5463687f518ae2f3c6958b8f19d224ec5ae99171f3a4a8ca0797412c8e4a9c9ef8e332cfa51d4ba9893e9c67251c69e933d1c6640b495a93750bd62b6ca6596e32776644c6fb939b2ab22b14c8896e727c257eab71c93f23b6515481b8ba3171e4d5449e8bcf1e2e2d2cbd7540fa4ea2e3ca0790c4aea7250cc578940acfb24fc8ed8f9f2bda24eaa3ac93f23b60fbca3a812d048e126cb3e85112ea63e941d780792dc662f46ed828b00620acc2f58e6b2e5562f649f91db07de51d40968247093659f428897531f4a0ebc03c96e31f5662f47368fb51bbe436ca184fb59f4a0ebc03c893f23b60fbca3a812d048e1444ba9849b2dc63ed499b80332cbe381cc7c92069f3f24fc7cf8d2b226e33a49189065197e32aca2a8b8f0bc62b149488fa50bd6) (ReplayFast.packedGroup 5 0x4b6e93392db2db65aaac40d26729de620499590c923621484b5092151cda397c8f94deb9bd6379c1219780acb342747e59658a4cf499c49f56979bae5a5ac24cdd7309156fe6eb95beade3375cb7855119bae54427a0cdd71e8156166eb9584ad57375cb5551b39bae46cab68cdd72da15f266eb97c8a193375c864537b9bae4deac2ccdd730b14b6e6eb92dab057375cc1558ed9bae63b2a2bcdd728ad627e6eb989ead43375cb5056039bae580ab02cdd72c0a2522a49cdd72925406e6eb901aa13b375c84e51019bae4402836cdd720d95db66eb976ca373375c8dc4ff19bae3fc27e5cdd71f955fae6eb97eaadb7375cb6d55619bae55828d8d1b11baf24fc6eb85e31269375e6eb8b4b1f3224e4a458cab128a44dca2a8511322e2d745c78ce9127e2f3cb0e894318da64744a08c5722f23e74951905f0326065cb97893d17463eac11f94691e1e32fc83296c51e324d94ba097ad2e02556479797c1126e2b6cbd793f72c2a4e4c7cb952d2cba438a787cdd720be5cbc787893f299a522cbb8893b1fe624fc49c905f032624f4b53894709661854753961d1286375cb978945032e3eac11f946921ba1e642888e4103325a0487696351e5a0cf4996505fac3a522c4a2894312723fcc49f977107de417ca9a8946b23b522cb2b561da9162514a2a80791bae5dc41f785112c3a126c123991d04fe0ebcc9a97611f3e3eaab0ed48b226e24fc2f5893727ee24e449d991718ae2f3c7ce8b4b16ba5874a2a8b8f24ea3e64b5e90c50bc62b14c2b96dd28c22b6c7c79357195644fca9f95ff1bae522c4a28e792ee154fe89b893f0bd62b6c5e794550bc62b147c789411272522cbb889451fe654fc5ae893b19d23c34096982124da53344a38d3b3242631481e97012a5a556479792b91f125d4463792ab1f2e59726ebd48b2ee224ec6eb8dd902c637bcc5d91ab291e555abd7d137127224ec4a1894122f231b4c8b8c571f3a4a8ca2a8b8f16ba2d2c56d97af29964d5478b9275218a5d049ab8ce9291632acbd693bb2e3255bcaac8f2f1fe622649909771128a1444a9696c52572438ca60965d286a5f7cb8f974b27865992c5dd48b12863fcc49f89392a6a251c4a293211bde5dc449d81630a2217ac49b804331761234c9d4def9bde00c47d24def9bde41dc6fa8df129165dc449d81631bb224e44a294550a224c8403c9193127e5b0ca45977107de51544a29321127e464c03c89391fe6250444c8def20ee24ec0b18f090a224d144a1871526b24b741d983ab01a64374c6c91c72fca40943ca879922b621348e6932f2a26522cbb8893b2b0212ccaaf97f92529544ea89893d0cfe))) (q (ReplayFast.packedGroup 4 0x3e3c9d5952d2e3240f49dd8c6d2dd22f3cc904e83a4ce24dc9fb8adb18ae5034741913eb0936124c155585ab0a3fc4c249602a36746cc2f58936a36724e47f89585236646e4bb6932f2b7e251c8359492ab7f499cadf89431e8225149bd8ff12b0a46cc84e83cf2c6254448ed825f00923ba49eb95cb0e6612cc49c96590bd614742488487291e524c3f18f0d2d4e41b49bb91431e5a516c04591f923da515cb3c55bf92723fc4ac291b3237259644a085f10fc656fcc4f889f115259644a089392ac25fac38a8ff12b0a46cc8dc976d265e3bfc806903a9f1f2f3c7c75659acb224f47f89585307261248805659acb217ac49b5659b0723f2cb2c89471272375caec5659acb23fc4c455659a4ce476cb2c9657291e3ce42f585f10bde24dcb7997832d2e0644872956330b2499c8ed85eb126e5bccb2b97832d2e4c0c8725859928a61648b4849b047a3eccbde96f922995ef60d281a708495e0e93385eb126e476c84e8fcb29265e0c4a28f0d2f795a5e93396972cae05142f58937041664b48ed965907ca622c2f589370bde17c4a4791db203660fc9cb803d1e615a5e29e9657acae24e4b4b8946acaf595c9335659acb2585c8ed84b3028a37ac96d92670a7a53bcc40932b075e43244a25659928e60e4b4b8938ac2f499c7e596172cb1) (q (ReplayFast.packedGroup 3 0x544449b83cf1fa2495c8a1812d28a6523cb7a5605a4ce58144a3940d128624e48ed95ed128a544428e85eb126e0f3cbe4948f31da62e2b02d267128e24e48ed940d128657b44a285eb126e0f3c25b804932020404bce98052f92523c2f89605052a5022a06c9392cb22504a069659128224e4b78902ca81b5bc44a3502da4ce40b4a068b8f0bd62b6c9569293126e4fdc49c8b4b289a43148788ac52fe64ccca1196dca667499c8d98d2b23b64ccc6749585197e61247e5894520ca32acb2c8c57281a2e3c2f58adb255a4a4c7c697f1218a4a74a308f1927be24dc69e894122f24fdc49c8e832e025564b398b5d2da2) (ReplayFast.packedGroup 2 0x49f893b3116251cb2c894112725bc493391db127a250c2f596e8b11717ac8ed988b126d476e93391db1fe224e48d985eb126e5614a068943096e57b402483cf128a640403c960504be3ba4a8881011c065e748a1980522b2563ca555511a4ce0f944a195ed128a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008000000000040000800000000000020008000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008000000000040000800000000000020008000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008000000000040000800000000000020008000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 87, 101, 155, 174, 219, 235, 250] 0x400080008000000000040000800000000000020008000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
