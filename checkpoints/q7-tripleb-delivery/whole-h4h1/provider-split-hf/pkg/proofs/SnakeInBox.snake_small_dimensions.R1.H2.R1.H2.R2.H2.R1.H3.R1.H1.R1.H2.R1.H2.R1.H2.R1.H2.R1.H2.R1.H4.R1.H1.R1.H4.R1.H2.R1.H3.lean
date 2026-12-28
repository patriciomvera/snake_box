import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb355f2bc)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11de34270)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12a824)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd2d9e33a)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1408d0)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x105e04406)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1776e72a2)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xc3d802fe)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12d653278)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xfb5ef25c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x14c868)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe05b924c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x145683286)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x110e1a432)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x2bb)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(start h 5 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xbc5712e0)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x125643484)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12c8a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x14a8e4)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x12581a)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xe214426849) (leaf 0x13f677282)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1338b6)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x184f022aa)) (leaf 0x720dc1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xcb58f240)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13466127c)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1005f93f0)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x16bed029c)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe5dc4250)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1458da)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1368bc)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1ee3cc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 3 4 (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 7 6 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11b806)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xc611421803) (leaf 0x121e3c272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12b826)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xd65a5348)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13be70280)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10960b414)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x17def42a6)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xc758730c)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13165b27a)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12f8ae)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x14d86a)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe35bf24e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x148689288)) (leaf 0x3d83f0780ed1c83305606c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x113e2043e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1de39c578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 10 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 6 5 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 43 4 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xc05792f0)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0xa212423809) (leaf 0x12964b276)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xf75e725a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd619431843) (leaf 0x14b866)) (leaf 0x2023f4768bd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xdcdb2362)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x14267d284)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x10e615266)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1578fe)) (leaf 0xde1ac2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xcf597242)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x136e664ca)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1035ff260)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x150870)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xe7dc838e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1468dc)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1378be)) (leaf 0x1a233c64851)) (.fork (leaf 0x1ea1d432855) (leaf 0x1da3ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 8 7 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 23 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb5563234)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11fe38270)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xeddd4254)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1488e0)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xd4da2246)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13ae6e280)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10760740c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x17a6ed2a4)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x11f88e)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xb613425843) (leaf 0x12f65727a)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xfc5f13e0)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1656c3298)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12789e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x146685286)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x111e1c436)) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 1 4 (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 10 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x11d80a)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13b846)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf55e3258)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x15e6b5294)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xdbdb035e)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x10d613266)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1568fc)) (leaf 0xbe15c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xcd593242)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13f84e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1025fd260)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x14f8ee)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe6dc638a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x14ce92522)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x117e2826c)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ea1d439835) (leaf 0x1a233c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 19 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 8 3 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xb956b236)) (leaf 0x10117b)) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a844)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf15db256)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd85a9248)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13de74282)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10a60d418)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1816fb2a8)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x120890)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13365f27c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xff5f725e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1696cb29a)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe45c124e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x14968b288)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x114e22442)) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434851) (leaf 0x1de3ac578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 60 0 0 (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 11 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 25 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11e88c)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xd212422809) (leaf 0x13c8c8)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf95eb25a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe619431823) (leaf 0x161ebc296)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xdedb624c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1438d6)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x10fe18268)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x2b3)) (leaf 0xbe16c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd159b244)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x137e684ce)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x131832)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x173ee02a0)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe9dcc252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x150e9a28c)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11be3026e)) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc2b837) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 13 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 43, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 9 4 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xb4561234)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11ee36270)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xecdd2254)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x123896)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a66d280)) (leaf 0x1ee39c63867))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x106e06262)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x152874)) (leaf 0xee15c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xc4d82302)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13d84a)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xfbdf025c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x164ec2298)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe0dba24c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x145e84286)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11161b434)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x2bf)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 1 2 (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 5 7 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(start h 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xbd5732e4)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x126645274)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf45e1258)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x10218428821) (leaf 0x15deb4294)) (leaf 0x1fa3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdb5af24a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc214426811) (leaf 0x1428d4)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10ce12266)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x185703604)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x121812)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1308b0)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x16ced229c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe65c5388)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14c69128a)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11762726c)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc32835) (leaf 0x1ea3946a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 19 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xb8569236)) (leaf 0x1f61ec3585b)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf05d9256)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1498e2)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x124898)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x1418d2)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x109e0c416)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x154878)) (leaf 0xea1941a825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xc8589310)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e8cc)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfedf625e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x168eca29a)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe3dc024e)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x148e8a288)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x114621440)) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c437869) (leaf 0x17a2ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 2 3 (by decide))⟩,(up h 61 [53, 45, 125] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 18 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 25 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 6 7 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 28 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xc157b2f4)) (leaf 0x20220438861)) (.fork (.fork (leaf 0xa212422809) (leaf 0x12a64d276)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf85e925a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1616bb296)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xdd5b3364)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x142e7e284)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x134838)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x18c7112ae)) (leaf 0x1a233c2884f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x122894)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1376674cc)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x103e00260)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x172ede2a0)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1298a2)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x14fe9828c)) (leaf 0x1ee3cc698b3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11ae2e26e)) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc2b837) (leaf 0x1ee3cc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 4 7 (by decide))⟩,(up h 64 [56, 48, 128] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 50 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xb6565234)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1398c2)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xee5d53a8)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xd5da4246)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x108e0a264)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x153876)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xc6d8623e)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13065927a)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfcdf23e2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x165ec4298)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xe2dbe24e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x144858)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x11361f26a)) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x17e2ec4f89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 1 6 (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 10 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xbf57723a)) (leaf 0x2022043f841)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x128649276)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12d82a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xce19431823) (leaf 0x15eeb6294)) (leaf 0x1f63cc7587b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0xdc5b1360)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xb615429843) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10de14266)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x188f0a2ac)) (leaf 0xa213c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xce595242)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13666527e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x102dfe260)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x16fed829e)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xe75c738c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14d693524)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x118e2a26c)) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432835) (leaf 0x1de3ac678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 4 3 (by decide))⟩,(up h 64 [63, 32, 128] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 8 5 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xba56d236)) (leaf 0x10817b)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124e42274)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xf25dd256)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x15b6af292)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd95ab248)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e675282)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x10ae0e41a)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15587a)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xca58d240)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x133e6027c)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xffdf825e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14e86c)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x128820)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x149e8c288)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x115623444)) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17a2ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 60 0 3 (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 18 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 7 4 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 22 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xc357f23c)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12c651278)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12e8ac)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1626bd296)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdf5b736c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x144e82286)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x110619430)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x2b7)) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xd1d9c336)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1386694d0)) (leaf 0x1ee3bc738a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x105603262)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x176ee62a2)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xeadce252)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1478de)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x138840)) (leaf 0x1a233464851)) (.fork (leaf 0xee19c2b837) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 13 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(start h 3 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 9 5 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x11a804)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11e635270)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x12a8a4)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x123816)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x139e6c280)) (leaf 0x1ee39c638a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x106605262)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1776e75cc)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xc4581300)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12de54278)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xfb5ef3dc)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea19431845) (leaf 0x14c8e8)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe05b9370)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x145683504)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11161b268)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x2bd)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(start h 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xbcd722e2)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x102145) (leaf 0x125e44274)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf3de0258)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x15d6b3294)) (leaf 0x1fa3ec798eb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x12589a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x142854)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10c611266)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1857032aa)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xcbd9031e)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1346614c0)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x130830)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x16c6d129c)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe65c5250)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x14be9028a)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x116e2626c)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1f63cc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 3 5 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 19 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 7 7 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xb7d68236)) (leaf 0x1f61ec3985b)) (.fork (.fork (leaf 0xca13422843) (leaf 0x12263d272)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12b8a6)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x149862)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x124818)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13be704de)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x109e0c264)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x17e6f52a6)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xc7d8830e)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13e84c)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfe5f525e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1686c929a)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe35bf37c)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x148689510)) (leaf 0x10e1ed))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11462126a)) (leaf 0x1de344678cb)) (.fork (leaf 0x108a0f) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 2 2 (by decide))⟩,(up h 61 [57, 45, 125] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 25 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 6 6 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 14 5 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 43 4 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc0d7a2f2)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0xd212423809) (leaf 0x129e4c276)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf7de825a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd619431823) (leaf 0x160eba296)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xdd5b324a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14267d4f8)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x10e615428)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x18bf102ae)) (leaf 0xf61ac2d84b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x122814)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13766727e)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1035ff3fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1508f0)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x129822)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14f69728c)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11a62d26e)) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432835) (leaf 0x1de3ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 50 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 23 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb5d64234)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x1021041f821) (leaf 0x139842)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xee5d5254)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1566a5290)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd55a3246)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1328b4)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x17aeee2a4)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xc658523e)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xd613425843) (leaf 0x12fe5827a)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xfcdf225c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1656c3584)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe25bd24e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x146685508)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x13583a)) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0x1de33c5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 1 5 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 10 5 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11d88a)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13b8c6)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf5de4258)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x15e6b5568)) (leaf 0x1f63cc758bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xdc5b124a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x14167b4f4)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10d613424)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1887092ac)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xcdd94242)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13f8ce)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1025fd3f8)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x16f6d729e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xe75c7250)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x14d69328a)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11862926c)) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d432835) (leaf 0x1da3ac668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 8 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb9d6c236)) (leaf 0x102a03)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13a8c4)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf1ddc256)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x15aeae292)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd8daa248)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13de744e6)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x10ae0e264)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x181efc2a8)) (leaf 0x620bc1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xc9d8c240)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13365f4bc)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xff5f73ec)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1696cb594)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe45c1380)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x14968b514)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11562326a)) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c428831) (leaf 0x1f63ac5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 2 6 (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 7 3 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xc2d7e23c)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xb214424809) (leaf 0x12be50278)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12e82c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x161ebc576)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xdf5b724c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x144681286)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110619268)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x2b5)) (leaf 0xf61cc2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xd1d9c244)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13866927e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1318b2)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x151872)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xea5cd252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14785e)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11c63126e)) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 5 3 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 13 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 9 5 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb4d62234)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11f637270)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xed5d3254)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x148860)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xd45a1246)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a66d4d8)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x107607262)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1528f4)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11f80e)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13d8ca)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xfbdf03de)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x164ec2582)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x12781e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x145e84506)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x111e1c268)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x63e)) (leaf 0x17e2bc4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 10 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(finish h)⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xbdd742e6)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x126e46274)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf4de2258)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x15deb4566)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xdbdb024a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe214426811) (leaf 0x140e7a284)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10ce12422)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15687c)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x121892)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x134e624c2)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x101dfc260)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x14f86e)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe6dc6250)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14ce9228a)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11762744c)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439865) (leaf 0x1be35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 3 7 (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 19 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 12 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb8d6a236)) (leaf 0x2f43e83f07c0f61c83503a)) (.fork (.fork (leaf 0xca13424845) (leaf 0x12363f272)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf0dda256)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x159eac292)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd7da8248)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13d673282)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10a60d264)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1548f8)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x120810)) (leaf 0x19626c45883)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x132e5e27c)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfedf63ea)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x168eca592)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe3dc037e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x148e8a512)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x114e2226a)) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021c437831) (leaf 0x1da3ac568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 2 4 (by decide))⟩,(low h 61 [62, 63, 57, 53, 29, 125] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 25 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 69 [65, 77, 101] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11e80c)) (leaf 0x20220438841)) (.fork (.fork (leaf 0xb212422809) (leaf 0x13c848)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf8dea25a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1616bb574)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x12689c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x142e7e4fa)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1348b8)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x18ff1862e)) (leaf 0xba16c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd0d9a244)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x137e6827e)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x103e003fe)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1736df2a0)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe95cb252)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x15069928c)) (leaf 0x1e638c698b3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11b62f26e)) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 64 [56, 32, 128] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 50 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 9 3 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xb6d66234)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xa611421803) (leaf 0x12163b272)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xeedd63aa)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1576a7290)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd5da4346)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13b66f4dc)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x10960b264)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1538f6)) (leaf 0x7a0d416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xc758723e)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x130e5a27a)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12f82e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x165ec4586)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xe2dbe37a)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1448d8)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x113e2026a)) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1da394568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 1 7 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 10 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 6 5 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(prev h 14 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xbfd782ee)) (leaf 0x2022043e841)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x128e4a276)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12d8aa)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x15eeb656a)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xdcdb224a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xb615429813) (leaf 0x141e7c4f6)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x10de14426)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x15787e)) (leaf 0xbe16c2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xced96242)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x102dfe3fa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1706d929e)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xe7dc8250)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x14685c)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13783e)) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1942a835) (leaf 0x1ea3cc6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 64 [62, 32, 128] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 49 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xbbd702de)) (leaf 0x1021f43d875)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x125643274)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12c828)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x14a864)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd9dac248)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x13ee76282)) (leaf 0x1da3ac6586b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x133836)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1558fa)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xcad8e240)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x133e604be)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xffdf83ee)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14e8ec)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1288a0)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x149e8c516)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13683c)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 3 3 (by decide))⟩,(up h 62 [61, 64, 58] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 7 5 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 22 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xc357f2fc)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xd216424809) (leaf 0x12ce52278)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xfadee25c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1626bd578)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdfdb824c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x144e82502)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110e1a268)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x2b9)) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd259d338)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x140850)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x105e04262)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x176ee65ca)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xeb5cf252)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1388c0)) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1dc33857) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 5 4 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 35 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(start h 4 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 9 6 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17843f485de9aef169438586669aeb1d1c39584e70ae9342627e85091a1135ce36184e10dc616fc3544d718e9635bc3d5827e9adf0a0c3a54d6d8aa21d4a6b5ccd1081535a608784c50ea1359e19783351a1e1d4a6b2c247048232ca6abc2531aad358e3a184cb0a39358626e8d549abf05e43a14d5d8cb6197465a4d5b8e321d4a6acc2b9057632ca6abc24b19653556265865d0975354e3a185270fa214826a8c0df01c232da6a7c5a30d2619a26a6c5e50e95352e15782ad19653526144828f196d351e5db8bc69907320c50b4d45990628526a1cc83142535066418a109a7f320c5074c81990224aa69ecc81125134ee64089269a7332044924d379902248a66fccdf123934d666f891a9a67337c48c4d3199be245a697ccdf1229338e67188fe9a5b338c47e4d2b99c623ea694cce311f1349e67188f69a4b339444e4d2399ca226a690cce51131347e67288969a3b33c443d4ceb99d621aa68dcceb10d133b6676885c99c333b442d4cf5909a33d4670883e9a3333d441d4d178e6e088268ac73b00a9344e17e874e9a2308742d587509a1f1c642da86889a1b1cfc03d8d0b863a0342684c7430a4e1f2c2924d07856a32ca682c4c90a49340e3a583bf1a0308ac13d4cff895e12c43af4cfd81aa1cfa67dca29145633e62db822d0e95320e5058cc1141933760ba874299af1b7c36e8743009a1d2a66cc65f0cc232d25f6c74904d62fb41394ce7891e01fc3a24ce391e632fc47a4cdf9222244c66dc4cf0e860484268874499d324043c989029903247c663892099df231c06488c899ef33dc46c88c7119233bc67b8cf319ca2364640888d113a22bc67b88db116e2302677c8a10f16228a640c8c9118e220c3c1888499ef33dc6408ce5113e33cc4488cef110233ac4388ce919b6337c6718ce719b2335c5e28bc31001335e66b880e99b3336440e4ce799ce209a671cce31069337e66f884499b7336c42a4ce999d2218a640cce519e633c46758ced116622d445088a3113a22344478883110a21f4435885d1902338466e883d107e20e44168c831055320642688471092032c6404cf7916e231267accf5105232ec4154cf599ba20b2640c49d0e7d33964498cc5112933ce6788cef10fd33c66788cf319ca338466e884f10a2212441e883f107220b4640882a99e733b442f4cf199d621b2677ccef19da33a44304cef99d621ba676c85719862162675c865197a219a674ccdb19ca214a66dccdf19b6210a66fcce319be20ca671cce719c62092673cce719d22f0c5e087fe99d3335c4064ce799b2206a672ccdb19c2210266dccdf19b620c266fcce319be208a671cce319ca2f045df87fc99cb335c4054ce399b22062670ccdb19ba20ba66dccdf19b6208266fccdf19c22efc5de87fa99c3335c4044cdf99b2205a66eccdb103e337466f8bbb17721fda66fccd71009337666c881299b7336c66e8bbd17761fe266eccd7100d336e40a8cd98e76204266bc7371005335600487c50015334e00487c30015334600487c10015333e00487bf0015333600487bd0015332e00487a500153326002876f000d331e002876d000d3316002876b000d330e0028769000d33060008767000532fe0008765000532f60008763000532ee0008761000532e639e87390eb532de39d87370eb132d639c873d0ead32ce39b873b0ea932c6398800a995f1bb40054cad8dd6002a655c5bb000d32a62dc8006994f165c0014ca58b26002a651c4db000d328626c8006993f135c0034c9d8972000a64dc495000d32662498006992f12440034c95890a000a649c481000d324623f8006991f11f40034c8d88f6001a645c479000d322622c8002990f115c0014c8588aa000a641c45300053206228800298ff001c227800498fb001c226800498f7001c225800498f3001c224800498ef001c223800498eb001c222800498e7000c221800098e3000c220800098df000c21f800098db000c21e800098d7000c21d800098d3000c21c800098cf002421b800a98cb002421a800a98c70024219800a98c30024218800a98bf0024217800a98bb0024216800a98b710a40044c59884e002262bc42500113156210800898a7107c0044c5188120022627c4070011313620280089897100c0044c4987b60022623c3d9001131161eb800898870f540044c41864a002261fc23f000930f611e8004987708ec0024c398472001261bc237000930d611a8004986708cc0024c3184620012617c22f000930b610880009857083c0004c29841a0002613c20b001130961048008984704cc0024c218262001260fc12f000930760968004983704ac0024c198252001260bc1270009305609280049827048c0024c1181ee0002607c0f5000130360798000981703c40004c0981de0002603c0ed0001301604880049807023c0024c01811a00125ffc08b00092ff6044800497f7021c0024bf9810a00125fbc08300092fd6040800497e701a40024bf180ce00125f7c06500092fb6031800497d701840024be980be00125f3c05d00092f9602d800497c701640024be1804a00025efc02300012f760028021000d2f6e002801f000d2f66002801d000d2f5e002801b000d2f560028019000d2f4e0028017000d2f46000801500052f3e000801300052f36000801100052f2e000800f00052f26000800d0005) (q (ReplayFast.packedGroup 6 0x3ade1808d7a9d6b1d0c0a1811919b93ace39f8201008e0342758c9630a6625926bbcd770ea13abe1998cb29d5b035c39f4eab8e8614ac6824c9f8e86354c64f852f19713aa63a5827b04fe0894753cbf1196d3a9636f8ea38d5a1fac3524e5f9cbe212a675cceb11a136466c88b8a9d4336445c44e9f99d6234a729ce5310ed393672688869d3b04fc0a08d069d371b543564e998e9200d45f9826c9c1707840ef8749196e085c70582729ccb093412882431cca1a9274bc74500f608047274e9583821e540e24e93878e0ee43ae4e9196ce1b845b44e8f94fe0a445404e8d936a15844db4e8b959a187c5674e898e9209ac61a826c9d0f352c3a74e858e86161c23185269d0714fc0ce8e819972332465b4e7f93e233944f74e7d938627144da89b713521e8c4d04e7b94fe17b45404e798c4a1d7a73bc26f0e9139d62c3856c9ce71d24738c2730ee609ba737cde508ea1cfa736c6bd1c8139ae0be87429c431d2c12183191c4139a63718e679c121a92732c6e30e95398e30d86190ebd33d63a8821706ea0d7a677c0c30ee602fa672c74719ca081c2c5874299cb163c39f4cf38e8613346f44cf19ad237b267bc7411ad207d40a74d2385ce187c3a64d2585021d2a671c4f709f232d266fccbb08b5320627984eb196935a60868d690e8133f639f8cfd0f02036a674ca7f053a2a0272ece5d19d2320466f8d2d121e338c6928d2319ee33c46798ce511de237447888a1116e33bc45088dd014a21ca677c87b111e33bc45188a111be23744418885018e126c39f4cef913a222c44d88b1118233bc46a4d239a4622ac45b88be9a4b22dc69288c111ae33dc4784ce99ca224e272ec94d1296397449d8ce912793976696890b1a6a34f4676ce51126d34b66968ced19d6235c72e8d25118533b64768ceb11a2231c46488eb11be1e3446e4ceb9cba22dc45f4e619a42229a72ecd211a4622b2690cd211cba39846758ced1cbe33d2730ce5310f1397672688889cbf397c72e873f108e11d44244e5f8e96397c72e873f109211cc4234e5f8e86212402988469cbb211c6f288489cb727f466589fe9cb328dc6648a389caf291472b8a45148e09443a74e578e92395c522874f04ba291a72bc74b0b86291a70ace150e7e2bf41918afa9c2b2bec6d08afc9c4b389470a875116be1b2c5ae4e258e92389470a875116ba1b345af4e258e822d741da8b5e9c2b2d746f58b5e9b2336445c38e15170936463a88d91170e38945c24d919b221d4a68ecba719a62ea272acbaf19aa2ec2692cd23116234947268cf31119348e6918e551ca6347272ace4d1115394e439807110e93946496874709f624ba727c1d10e8939364418ce71109392e53c8a8d151e29fc5408a730f6a29a2724ccb91c8f331465b4e458992148a721c62f0c5a1d7a71ec5ef1c79390635687ed0d4d38f62f98cb89c7f1d2c3a186e31ac638fc2d88e3c9c7f38242ef4e3d9ac632d271dc7430a42327c6498cb89c731d4433587e50cd9327e3a18de9193e148271bc2a9054632da719c74507fa38cc71ac745182e01dc65b4e338e8a045c6fe4e31959a2b3c6dc86290e9938be0ce814c9c5b1d4c37c87ef0e01341e1588d069c57076c3a24e2997ea2fe40df4e278d4e1f643574e2587ce388e70a87509c431d2c6a48cb7008635c270fc7530e32194c37c4e1d8e7e1b7466b8d0b0e95386e325864d1969386628a87409c2f16fc3a782fb0e91385638783e90ea5382e3a481dd03be078c65b829f1c161d72709c1a1034632ca708c70b0c861c0a707c741020a060c0aa4e0d83be04140e24e0b8e920e7c15082729c1317242e58cb49bcb379402787429c0f0dd41bb8cb69c0b17f43018cb8992f1cfc2528c970945380e6a4826c9c0318443a64dff8cce1d426fec1df03b1305e0e881d7182e37ee0f08cb69bf31b0c35e86c70ea208641354df780de02ea6fac1fb0add37ce5a08697168537c6313862b197137be35d85c50d4d37b60df877d038537ae1d986c50e9137a628e87429bcf1d441bb810706bd379602884770e95378e11382df05a537862a385430ebd377e2a2854b0ebd37763a1874b1b4a0f146ca827b02ea30c46edcc15196d37665c68401171d36465c28b871b221c4c3a64dd78a4a1f1c2914dd58e8e16142a885729ba7188c3108cb89ba3171432f86a69b9f1e5c0bd4d858dba36126e6c6570caa32d26e5c27f0e9537264b4897e9b8f26d40f289b69b8b13746b14dc381b21cfa6e0c6150e9936fe1f581c29b7b12fc25d4dbb96e2333c5b94db9959a0b545674db796822d0c34c869b197136d606d873e9b671cfc3bf80d49b631bf43f187029b5f1d3c3db82f099cf01f4673873e9b5b2a8455a4dab960e33345844da98dc61ac26d1cb911b45369e159874e9b4b1d2c1e2827e99a333445cd4da399a22e626d0c63d063e1d2a6cfc7170e2a1d7a6cdc21f1b35367639387170b1a1cd26cdc5a90ea13666273872b0d5936366c687449b2f137c2bf852d0a4936563a183c51abd364e5a08379168536465c283f1170d33465ca8cd1172d361636185bf1b09363e2ad85591969363638d84cd0ab9362e2b887e30aed36262ab85551969361e27386ac9b0b1cb432986ae992b325465a4d0f8ca6343a6c1c4e10d6136060bf87429aff14743e9851e9afb32e42d085d09af70bc43a74d798e96) (ReplayFast.packedGroup 6 0x32d2688cd110b4e1d227e2cad915b636e45608aa315593f0e3a384df0af63b627e0c51109fe3b627dfcb23166d3ef65918b329ca72c5c5798e529f772b445714fb995522b0a7dbcaa915793ed65428a989f67395c5374f6b94b229ba72cca5914e9396e72d8e589ee726ec4e74d419376275269fc98f134934ee4c789aa9a4f349c4bf4e519ca2256a7b8c94112b53dde72889549ef725044aa4f799ef23dec5694f799eea3de455f4f759eea3ddc5554f759cfe3dd454d4e7f99f639fc5434cfb9cae33ec5384e579cae3dc469d8d3f1441395e72b8a5a9ee33dc46a08f7313cd3dc67b78f7113a13dbe7b68f6f13793db67b48f6d134d3da67b48f6b13213da66938f691301349e6978d2712d534be7288d2f12ad394669b8e51128535965e58bc9197601246b280269c930aa42f885fb05463922741c53903323a0a6c8c74709da161c24c856c9a3b1cbc3694e2587a6015a726c41b044534b669688cd1c9a38944724d379a5a34dc68e88ce9b7736ec6c84f819b763e027becf7d1f013ec659f8b4e9f5f2cf45a74fad967e2d327d5cb3d16993ea658e8b2e9f4f2c745964fa595d633827d1cacb15bd3e865648ade9f3f2b2c56e4f9d95922b727cdcaa1156d3e6653d8a909f2f29f45484f9594fa2a4a7c9cd2914c9320e4ed8c829f2327746414f8f9366271a7c6c9b1138d3e2e4d989c89f13261c4cd4f879312267272ece5d12ed348672e89749a5b34b469088a89a5b229445e4d47973e351a695cb9d1a8d34d65cf8ba29a7b2e745d14f859f0a257a676cf8512b939767c28e5d12c134e669c89449f0b3e146768d3d1a6a34ac696890c9f0b34e44a44f839a72251a6a3cba11a8d33465c98cd09b232e0c6c84f8197023642750cb7f1d413dfe5be8ea09b772d6c6dd4f7d96b236ea72fcb571cbd38565aa8e5e9a332d4c68c4ce195f2338268dcaf71a3536ae57a8dab1c2a2c026d5cdab16193dee55d8f79954e3dde54b8f75950639fe5368cfb9cae295a694ca271a5134c65128d309a67288c6994e59943e34ea72bcd3f1cae396450e8cfb1459396672c8a3a9caf395c5244c8393da320a6a2c9eb1a89350e4f48d429cb727946a04d3f9ee634fc72d89e31cfe27ca72dce5b14013dce4e68f7193723dbe4d18f6d931a3dae4be8f6992ce349e4a98d2f9ca224fa69bc8e31c9939467128e511a6e34bc48288e11a4d394672889309c4b232c68ec8a51171347e41c8d1e9cab20dc68f4d479a8e395468e8bac9cab39545da4d479a8e389468e8baa9c4b39545d94dbb9b762dbc7128b649b7736ec5bc4e5f9cbe2db47128b629cbf36ec5bb4d199a322dac7128b609a3336ec5ba4ce199c238545824ce19b562c4268dcd1b1c2a2c0a68dcdab161d394e7298e1515fd394e6d58b0a9a5334a47298cfb1469394e72c8a429a53395c5284d319a6234a467d8a329a5339645204d319cae293a699cd331a6233ec5184d319cb228fa699ce57149934ee69d8d3319f628ba699ce59147934ee72b8a4a9907320c69d8e7f13f534ee72d8a089a8b351469d8e7f13f134ee72d8a069a87350c69d8e7f13ed34ee72d8a049a83350469d8e7f13e934ee72d8a029a7334e469d8d2b121234ca69cce51126939367268d391a6234a44834e4d9ca224ca68fcd1f1c9a394c68d8ce11a32397a7b3caf11a262bba6d0cda106461cfa60bcc170e893d9665f8143023203e273ccacd159e38c473c4f63997a12242434e458e8614ac7224f619c821ab41e6874a9ebf32fc196810101f138be3a080351c5d36f665f8dbc9c2338443a94dfd8e8a044c6fe4dc59b8a1d0a6b3c3291acd367666a8d9c9aab32fc6aa4d61997e35827aec3c119aa0c5c207842a9eb71d4461a8c3d06bd3d666638377022a060c08381349eaf1d040a8878f02a53d563a987bb07c536ce6d98dc29b2f365c3a14d8b9b161d1a7a9ccc501253d4629087429e9f149c3a14f4d8abe1d12665cccb0b293d2e29187429e9314943a14f478a361d027a2ccc10b313d0e66786ee9e8319a43a84f3f8bbe1d2a669ccd308453cf62b987469e7715bc3a34f398c261d3279bccdb0e7a134a79accc309053cce666863e9e63179c3a54f2f8bc21d2a796c5e30e953cae1ad87509e5332fc07c4f27999a0c9a792c26b0e913c8e65d80269e4309a43a44f1f86c61d4278ec3590ea13c6e1af87509e330d743a84f1786c21d4278accc702693c4e66783dc9e2305dc3a14f0f82ae1d02786c1510e813c2e0a687409e13054c3a04f0782aa1d02782ccbf09753c0e0ea87449e03075c3a24eff83a61d1277ec1d90e893bee13e874a9df309cc3a44ef784e21d2277ac26d0e913bce33687509de3145c3a04eef8a321d02776c5d10e913bae28987409dd319bc3a84ee799a61cca772c2850e953b8e13d874a9dc31bf43a94edf8e021d4a76eccd50e693b6e37c87529db315d43a34ed78cca1d4276ac7030ea53b4e37f87529da31bec3a94ecf81a61cfa766c0d10e7d3b2e65e84869d93129c39f4ec789461cfa762c4a50e7d3b0e2b887469d8315b43a34e6199aa10aa675c03b00721d2423087409a5734ac67588e711d2237c46e88b701ce231c46688bb1cc23afe45088a31d3f027c3a74ceb99d6231c74f88b71176398445080991145374e5668dd3159d3af60a787409d771d4c38d85511c593ae605180a11965))) (q (ReplayFast.packedGroup 6 0x6e40db8f2a9a6f34b469b9095118d43ee24c84e508d6402287ccce50b063bf2819ccc71971411681287489ecf34448558f449d233a447b39045151e2a7c54490329a7340e44a887430e8224f48358d3912b225b27d2cf671f49394e8228f671ca534667488d189b573d9c6d54f83a0723e0a72dd0431cb5395e81c90431caa395c53a4d33a08634ca7b7d0391caa3dbc4ea4d31a08634c27c9d0431f2533b681c8ceca1ef40e469c4e519caa40e47284f85a0723e127bace55208640e47ba8abc99f740e48218e5519f53ece72a903920863eca7b6d0391caa3db273fce552072410c73f8a989eef395481c8f76a1eb395481c8f6f139d349e81c8e551a4d34be81c8e551a5d34de81c8e551a6d34b681c8e551a593da681c8e551ed226aa7c4cd211f113e1e6908f869efb3a447be4dbb9d2236ea7c0ce911f01397e7488e5e9c2b3a4470a4fa9a08a3ea27d3d0451f4d346e7b38d1a99c33d9c5768ce0a1e7411458c4d9ba08a2c6a688cd111b361d32878c0e10062030a877c11d1e5143b63a38d910b0e13bc65a84971d8143ae75e8beb1e0d39d673a8746a1d3371c4e1504d8b624132873c6090c1632d270cc73f012e3ab27a3c7411e8e1f3c70c50e58e8200dc0fa8fdc9c9329fc7248a80a1c70bec01680baa1c31d240169000a1bf1d2c23886e91e7d43764da81ef136d436e16c82e10eb943663a4828f00663bda86bc6df0d594356124824f1965434e3a985510e3a3b6a80ed01d07fa43462a887449e9b1d1438d84cd1e99433e3959002a0eb1d345528db920e943363a283fd023e3bfa6eac7470aa21d1c6ea85850faa15b2865cfc7214632d2864cdf31691431e72a90391a5e37246938eb112a14316145828d0eb9380603780711c01430e05e877d0181430603681e1038942fe01b83051bed415e1f79056a17b1d1c7618ed90932363a85dca6b0e962a3454790b99d1e29cc5298a5ca16f0aac3a750b5a08a3d9c590875114d61d2c52f8a73151e2a7c5588ac515b22b9c68d8b1b165242c45928b191b562b9456a8ac1155a2a74859ca8915163a3c5298f6aa1633a4459d907f1f623e0470a90af99a23dfc6d190a0a15b338c35250ab8b7a170465a50a988261d4c3958746a14f1d3c12690a585f639763dc8d7aa13f1aec35750a38ea21c2c2cf8dfe9a4340e469090a3129e3f2c84f8e5ca14733b472e4fcba0d624ea822cb130cb22c5281cc9011ad2240a821d0430e9a40e482287489ecf3d9c7e58748a1432e946a3509f9a723e1284eceb11279426e3a0802b074a42660858ebca12f01040148f22a12b237c07388dc995332a43455093809242460158f22a11f00a401f8f22a0bf1aec82f508d8d86360a845c6cb211337ac3a84d7f9afe1d0a654cca90d11421e25584a90ebd42166108cb6a0672a745598ac52065420e14b8cb6a10314ac65c507f96922d2c6c98b31166941f62cd8f44a0af01bc82b507b966a2d1283cc963032a259283bceb112a23dea83acaad1a3f2b0456a4d2d916e34b272ace5519d6347a839ca8920e32974539506f92c615044b2506d96821a745a1506b92c6062c4b25069959a0b9456750678e8232dc7ec8031203541965928b34a0c71cfc830c07b1d99417e3a886c31bd641443a0505d9a7a34aa645c74319e61334645505b92c614fc4b250599316264a82bc10b0379415632f904ca0a726d42b289b69be32b346f88acea0a3042c78b504f8d861a9a64dcdc119363802826c59d1e89412e12d8255196541260398f52a08f1d2c79687e71a99411650c8d9b14353f2e5778fcb15e1410e50c8d111435410625e8f049917322c7a450339f463f147d28ae71f4e346c819503f91be237407480eb196d40f67828cb4a0772b1456c50399432409450d503780963f9a777ceeb191a3bba81ac6b70d821d7a819cfab163640cc5948b391691348e6918cb6a0673df470a8cd11efe34f46d18d2aa063264c4d4502f88ba32d2651cca319423d32816c3b70739388e1f98e22a0571d141fe811f1d2d40a62fc85f50ebd409e04d809d19654096688821b0e99408e3a483a7006e3c92810cf030f2e3c0280fccb52022337a80ec3f707fe3b6a80dc7411e1a1e4478750198ab640348048d8ea02f13c47604f3d9d821f5479e50158e820e9c085901502823af280ac741074e042c109900f1d79404e3a281df02263fc2808c4ed09d232d2807c13f19653b1e673807b1d8d403627284e31969402e3a18d530a6214b46cf500988ba337a803ccb31c2640126f1c7451e06378c0ef8cb69fcb026c7f2500581fe04dc794500389de1b8c35250019dea1e9c77b4fff8e8a078403b8f029ffb138c6de4ffb8c8a191c65a4ff987f2100476d4ff79966384c7b24ff58d261a5465c4f6389163d8a7f9c741030e00d47ab4ff18e8a3bf43c28e2a9b9f1d0c6e78d5e9fdf139c35e86b09fdb093404e8fcc9d5f0cc47574df783ea37da7f5c1fd04061d727f4c5810af2362a7f3c02b013a04e47914fe583ea01ac05d4fe399ca3b027f0c13d1d813f7e08c8f289fbb1d041d8810b1fb73c2c3cd8ebc9fb3060c0c38cb69faf1d2410c83b11e493f5627386c31c813f4e3a2811303ce3c0a736c4e71cd93f463a081f501fe3af27e7c7530e1619247684fcd805a05147914ecb892e3b2a7e5c3070c621d327e4c26104c632ca7e3c64f0ca2) (q (ReplayFast.packedGroup 6 0x3d92910c74b078a0964771521f9bf638aa90ecd372437228474f88a2a3e326544d491f0a433461c53b50518ea20e9482852178b121b9c76e52158b8a171c65a521382164702908c7510d763ba2907c4f71e0948363a7830d24170bd46bd519b85e6466a819c2df0c4e40ca904c74100622f9c7854e3794fe38dc54052079a8626fc4e9518394fe460c54052059ad23af28e8c1011e55350e7c28d429cb73e1472d4d459f0a35127c8cf851f21320e7c28c8299f73e1467d4fb39f0a3eca73fcf851cfd40ce8198cb6a117422c8e88748a40713bc2c38f50a403194c36e86aea3ff028c0238f22a3fb073c0e48e949c9729e472551fb8ea204241bb8f16a1432ab45638fa31f4a3eac7be8cd12142368c7bf8e1516922ce489c917515b23f1482cce8b157139f64e18e7d1d1a41628fcc3ef037937ae6f586630cb23caa8fbd1ef074638e28fac9630a9225928f9ca7f0bf62a028f8cdc7137d47be1d4908b0e9147b65a28b471be62c847de51c996822d0c34d91c8a10729fc5408ce9210547ae2bc857d0ebd38ee2ea8e3aa3d3332465c51e780da03128f2c1df0385458e0369162a3c711a48cb51e183c607743ae51df80e636d28eec74503be045c89051db8d6a1b5c358507b964a41ea8ecca7f1c0a2a02677c0df19dd44ee184913aa3af37741c486aca3ab0f2c3a551d3a3423b6a8e8cdeb076a1d4435e8740a39f3fc40ef8e349f0b27840fd89de9f533ea47c291cd12b13e167c28970a39b258c4b289510f3e253a8e5d1a1152947265a08e71168537766ee86dd0e95471e7e3903ca38b12b42598cb8a387068419e90eea38301bc0fa81bd237f1e840dd51bd8c921d42880c7410af644028ddc141212546e624b8499196946de3a5804d06323b8a5fcc189030a1d725ffc6491b1e1c125fdcbfb17fe2fe47a951b58d5e1f5c35251b385561d3a8d8c93d1ee21d044b6896f20d6253c7bd51af8d0e2cc2689cd130e9146b63a18c811bd146ae87991a995aa2b5c7458ab91f6d469e3718d82a34b1d0c36f8d7e9bcb070c5fe8c1f1a9139be7378de50e7d468e66b8cdca3430adc3a7519f88da11ac771519d88da11ac6e5519b85f21d728ccd0e722bd465e3a1859119e54656711918ea32726d40f689b69f171c2c8c74f8f9f1e3e2c4da89b7135a26843d1899e9b8b1d0c3748dc4a3232f345e88d06a31f1d4c76887e11da9463624b849919b1462e74f8f3a9d7f231c75f8d2c9a670ac43a74d9b94fe2a0474786010e912fae3a88f1b1e0e3af45f58e0699c333846cd4fa799c23e9a6a1cd431a6533b667689709f533e144b94d9b9b363ea2694cd9b165534c669890431a52299a8c4cd3114c5461e6988a609a372ba468d50459b721d346f8853d0a7639e26eec6df07a21d0a6cacd951bb9457e638915e9ecf31cc32f8e091ece41147a2504997b64122846c6df0ca64232865d0cb0ea1424e04a9092a09b16f482650558b8a41527f4cfe90e8d46163a9870b0c861bea7e6c2531f99353e6a78750986f30dc3a451838be238dc2fd90329ce30e1c7384f3d9e7a1d1a800d0010e91345e8128d169ee33e0c7b851818e323b528bfc3af07561d728bec7111da545ee19d833d196545e62a78ed0a2ef1c2c3a9517595ce346a8b9ce090e9545c63038752a2df194c3a9516da18a3be28b5c0491b8545a619b833919653ab639f8ead0eee370a7d2cfa51f4d459e6978d271b9241ac4a74e6f9cde11cc3a14db58e7e3ab43bc8db497f32fd45fc81c099df01b467751658c821b747f74dab95aa43ce8798ae51b5540865ed8bd30e8a37ec0399020980b40843a24bff97fe30140e04bfb97f630040e050818a5e42028b1cbdb17b22f4c6fd9048a2c32f6c5ec903ea1931d4458f8b2516763ec47be8cd12142368c7bf90c91c29457e70d859f1e8945763a58e7b0e91456e53f87b515013eee7dd8e52a2b31d1c7618f3b19ca1f7c78051579be62cd48aacb211649454e209874ea2a316fc84586aea29f1d0478787751e0d453612e82510e96170c3a44c3b987632da5fec1bd17fa070a8a5c745133e3a348a4c9a9137d34de45b8d369c97392c85d51478062061c0ac50499aa241226fdc1df1bf545163a884c11bfd450e0168f249cfb271473e899f135145063a58d250f52372a89fc7191c2144f63a483a31c05382e70583a30e9139c61c28cb70d3239c289dc3030eb93a667448e99196d44e66cd8b28a26f1d0409f912a9a233b343c38ece9daf35a476b5025a04a34443a4512fa25e1d42705ce0b0e9136563a58743008a0f146e58bf31b2944d60218db2a2671d443858643225d44c603d873ea2571d041d3912a9c1740040198e0aa25f3d043e78ee8a25b330c16f8cb6a25700dc75e4e038e920914701512981f6077c6f65127820606f2738ccc3197130de61b8c3b1ce144962d98f44a2471d1c87c8ed90aa244863a28efd0efe3c0a88fc0ff223b07d40de511b8d861ac288cc1fb0379445e67285830e8a01ec72751158402337264ac07b1d9d329e6438ca71929444e534874b15122a2c73d8a551ed544462778742a21f1d2401b83ad1e49443638d8edaa2171cfc06f80751d59442605d8bfb0179441e4b189650332067465b4c1b9d7a306c78651058e92085477c510381c603943ae51018e82130c35e8eea9cdf014c737874aa1ff30045fd81baa1fb) (ReplayFast.packedGroup 6 0x4a5456c8aad1f4e2b047d58ad51a3644e459c8b49215e397c5a28b35164a2b8487952a9a5520e442778ce30e8633047fb52a995c24aa49058ae1157207d482b8aa30e8a272c4e98d4314ba392c9448ab1158a2b648ba913916722d248578e5f168a2cd459290f315aa2b045569295151229cc5358a6904f20f141e08d7b05a61d0c8f09291016e47f487c52bda57a1d4a905c30b24154af676891851caa1d426fac7530ca60e441c487470e563aec8bc8df524963b448508d690e9e1d140d0924b09ce1cac3298395072e0e4c6ee92bd0562409a95ed2bd0d86446c358874b0b8a0f141888d330e8635ec7098d6121da44c439f52bd8726429c3a44df58ea6194c3958ebb0e8a139c1c883891bea1d4c329872b09ce0e4c6ee855b0ab24af43a492c3214d37d67688ff9230a42843a88d69020637d43a787530e56139c94582b1204d4a2e3a283890722492462187510ea6194c7fc8395072e0e4c6ee928b0d86446c358874b0b8a0f141e08311241a1d0c6bd8d6105fe478474a80b121da2fb2898c0491b6602cc79151798ea61c448bc4df58e8a07ec6fa81b31db233943e691311e012fb63a2873f062a01ec8908db3180a3c0466d8e6f19ca37a2945c74905f63c9401692490e8a4a2c5f68e73187a1d4474a806d196e30647948d06a5871d3c1ca83891bba1d4c329872b09ce156c2ac92bd25823aec3a283910f123c9405692c31c461c2c78f928b03814b0e1ca8ddd0ea6194c39584e70ab6156495e83890f123c940568ebb0e8a3b543c485590ab6139c395865307220e241ca8ddd2586025c39f87890ab2156c395865307120e546ee83c50e864acc2c387491ce64b045f682891bf63a540e287511ad21af49588ef32146432c642867723594b0e3a5911b1c124594960875124924a2c74a52c1815602a479252bf87061a3295ec6c3242a1ac2940ce0925014aee1488e72a57338247a24f7f96622c9c8f68b351efd4ade8098e34a56b1c5476a4dc58e8611c46e24f2982063ca2814ca7f20522a02959d215211941f62d6907ca23716fc88d519b83c607743a4919b251549269248750993f3aac3a18cb908c6327a7bfcb4b1efd4ac63208feea55f140471c529f929e4a7c3a1507394d61d2c3a48a551d1e41ca956cce325414a7e7bb929ea557397c85752a99f4a3eaa953c7470e5639d2952d069196e4a8e56682df159d4a8635d85bf0d614a7e6e4909d249942ce535874b14be29cc8594edd8c723b72896cacd159e41a48968df0a53b1d442d192369e8b167c2d88f44982b3054890529b88020fe470852998a7214fc65c51c381fe470a928c9b524a226da830c31520c14a5e6628cb89ef3045c78a50398d421a8c7684e5582164282821c6070b664152798cfb31f6935363a58d4d0f923cc2729c5f119713e167dd91cb20bb36e45514f7f9cbe3e047bf8cd11b4641728f6cb31166a47b28b3cf7f1b454286711870b1e5534de0fd8f3aa437486c69b4dd99bb24282926d24d2436459a8e5d1cb243649347c28e532086395481c8f7915c543266ec90c8a16337648584e91a396376474850b59bb2472c85a50c7a49a486c8634fb5a3963ed272bd24d24363e1472b4f6fa43649347b74f9ba3963e6a6d6d1cb1b59394690d8e509eeb472c90d924d1f0a3dd27d9d21b249a3eca7b6d21b249a3db27bbd21b1eed43d690d924d21e9349e90d924d1a4d34be90d8d2e9a5b486c6964dc9a49a37227b4d24d24363da27c4d24d1f1134869268d21130e2672668cdd919a1368e6ec8da2a52b472c54e5293a49a26125f5d24d13054a268e58a9ea5231d148f092910eb93c6e78d928917d54a46612819b1dfa336c7a4528f8e56377432486bb0d6213bc6718743078a41343a5528d9c460f94768528b9df22fb461e8dfaa5130dac7ff528783e206147834da989de1aec39586490b7e36a2942c6530e323b547088e231e554a0e39585590ab6382467186b0a5031d2c31b846b1e7d49fe2da868ca2db466c8b6527d82023ca293dc02f23fd49e608583e51e5549de0888f28989b3cac6268f1a9cff1d2417d902299f749348e5921b19f63ed492b8e7ea15f37647c090aea4eb371c4cf52738e86118c29f92029daf35a47a087f11dad49c64e0898b1a7d49be35e84e70d4d49b68458f0ca4d71c2c037874ca4d3194c75252678e8611c43718f50a4cb35046a1526399b637a2930c6531d75497e3a9870d22f13c863d68f20a4bb0ec475e4c3b8d7619243534c0398062fc461d525b9a92400292cc10b23f143461fb83fd21a21d4a92bca6922b629aa6eccdd9171a1c845c74dd99bb21d127c3d24d130a3e1a92ac7530e56194c76f52538d863662928c1ef03da32da927c4f5027a1d0a7efc1011fbd49364bc924b12f543a63a289a1135a43a2925c7470aa6069c3a2523f85661d4a8b9cc6b0e9611bc8b951178e8e3b0c88b923ea4933c7c3ca8f1aa48f336c7f852459bf63a52921ce831e1549062c390bca47f161c39f523d806a380a91dd1391671445e88b8ec2a2870c148a1523989de3a9291bc7510d263ba2807c141201d48d67b98e5aa27b1d2465b8033227948ce3a88693225d48c66fd81c4a45f08a4771522d936a079c4db522b9316371c4c99148a453042c913c1f52181489646f88dd096e12d43af50478e9e0c6404b8d7aa2e745cc82352238206)))) (q (q (ReplayFast.packedGroup 6 0x1d243a8874709de43943a14deb8d4a1aa432c86610cbe46346f5924906d634dc3a985850aa23b0269bcd372496363c7ff8e07006a444488b81691fba06d47f851178e86161c88b84691c5e3d4269bc74524920dac3a887411a6e3af473a8743079604e47ee90070e9633ac66f4cf58e7e0c5467a86530d4933d63a08751021613bc927874307761e641e48ff3250e33d4815924b25c933d63a8810b1ff21d4c2a88ecb19ea379c9248f2b196e0da41f6807521b60b4a888d2490ea23fe41b58fff1c0e3af47f991170e85337e65e8cdea5cb1d043a8810b1ff2395467a86591bce3cac75e8cb7035e3ffa8afcf1b20061d4c3a38f871bba3f3c385864919fa156c76a84f919c61a148af4f1b8e9e31543a0914d1f693af63a287410ea2042c7fc8ebd1e3600bc7094e558ea2042c3a98ed1251a39541b28f1c99eb1d4467a83750cb24a3478e500398aa1d247c387411bba400c9728cfd249e1d3c01b82fb1f6a3f447f290d4a5cb31543a0914d1f6a1d3a88bc1fb222d3ed63a48037257931563a387491f0e1d046ee908b07621d4462a87531f9e46f4324855b0ab213bc3578e0923ab47543a14c5585661d3a887c96d17d5486e7ff8d4899fb1aa43f886a4a37b422c1d891bd0d59378e1648de2a20b0a248824ecb8cb20d948c78e231e393fe61b6836724913e2e3a986491f1541b658f8ab9158a3e8c7d28751155a3f145609175163e376489c8b41168641b4864837b225a36aa801c751065649e2733cfa522ea2b5489c90f321913a0e74189649f0f1d046ee81f521661d4c3298f870e8e1cac75d91791cce1d143a8810b200630cc751923922a2493c27c8ce30e863c1c75e8d8f02be05740b18ff9251a435c3d081bb1dfe01c405480af19ce3b2c67e50038e821d24801803707624b8286bce971c9e06f439f8ce700e23b2a970d14d25c13afe54492949f0f42cc3a9865316f624f487b8fa925263e1c6ee8b5114d61d1c3958ebb22f21d144d0898b1b8e265c7c689ad13863e4475f90d724721d443a189511a7243945f58a5324563e4c4ec8d45230e29dc7ca874f15c21d048358751127a0aac55189cb1b5a274c6a190bb1cb63dcc69f8dc924363dea62bc2011a193afe85987530e8e1cac3a586530e8237743a480371d7e1d043a4803721661d4c32987470e563aec3a2874b1bba315c3a7824305f64af4887913121160ec462a828b0d5a1d4457091e109de461494d874324963ed49728c049d7f1d3c570824305f64af4823908b07623afc3568fb522214b9603d8ebea14b090c85252b9998e47126c4c7530e36362471650039bba4b6c84587410e9200dc80186a50e86493c95c52e3a29a422c970d2bd0e9d4ae68728fd10ea24ae465e874f21aa4af296fc29f23c14b767bd8dc8a56706a40d58cb2a1670acc3a7514da29a1d3a85dcb2121764a245588ab9158a3e8c7d28b31216642d494a8acd159e41a4959862b23914b6e35587db0d5d4b6635d864125161f6c35552d78f423bfa96ac7450342046474b4d41a5522d0a7dac7530e561d246ee87511cce1d2c7da83110ef6090c8d650739b92265286bc7530ca63a8c27c9185251617146c74d1d8da2347426a4e678ea6194c8c2855b0ab24ae47334fb5927a43dc7d48f87252646c45f589991f1e1d4c3298ebb21d23e444d0874522f248ac4ec8d451a621d243a58e8f14d63e6452a918714ee2a349448f9b1b8e262c5bd874120d62d443a88fb5230a4a6c94a924b21ae41cc4a88d431ef64b4c6a051cfa13e1abc8458f2aa1af05cc0b7816b09de435c8e7908b1fe54ae627b92b919c54b4e6e48d3e9b3729fc5408d9b0bfe1d7a819cacd159e41a48194fb596621d4458f8df3256549869308752a3073dac8c18fb4a5a3297c53950338c5640ca931d2631e054b3e69f9234a59b29cc965cac125932a2494a8aaca58f29fc14b8a80a58b42cc94a52118b4a48428d6c74b044a0a246b7527192c625948838cc52531452e4ca899f229626a493852b395722acc9594ef393a6350a73bc749006a0a3c73b52b3958a3e8c7e28fa522ea3eac89c8b391e3f2d2470a90aea26344c43a44c19986237ea5f6c3ed0eb934567378d14a517190484f516d8e92090c8b652c3a0e64a52898cef90eea3bda948c6590c821d441d89278a417422c93c52a9870a0e1c65b4e5d9cba1d3a7f7c72b0c923fba61fc4671ea141765578ac12352417456a4fcd808e02547e64df58e9e0acc6fa4cdfa37232d42358cdea237194c395911a98671954826511b89ce446a7b1c4971ec530860d68fde9acb00b46b24d1180f63442942c02d1e453dfe8798f7e9f673ecc67d8fb5189b3a3c5295279a4f21d42669c2ff19a54a3e7b58fb4a24b16748924d4d8be2353295ec74905f63c926fac39107121d4c3298df50e821d1c39592bd24961d3c3a98df50e8e15642ad921b1f063ea47c3929323622fac4cc8f8f0ca61cac75d90e91f221d144d09179245627646a28d310e8207d46e3898b127a2dec598839107120e541cb83931bba39fc90a928f0ea22c84924909b1caa042c914905718863b54875912b1e0e313479592851d7a2a8c2008a5318420fb455c9187196e0ad49518c3d186630fc1c28a7f16863e5c6d68f9d25522ae445b8097014e272c46388dd13a649346a18d3f14ba3dcc7258e5b251239645588a89158a) (q (ReplayFast.packedGroup 6 0x33d43a251499326452477950779ee2443c83b8bea985f30bc61a8286a3bf1cfc06f91de9cc7077c7315041898e410266fc73f063a3442905cab920ba3f148798d1b2415401e71a8ebd808a0a3c8a04ecd8e7e05140a18cb31d723b32799c1431965398e0848dec9fdb012c7f64c93831a064c65b4c8f8a8e37846478c931cc63cca717c54f0af634da7eed2152561454e8a9872b0ea5445e32d904ca2233b4c3fa8ed09a6f3cec3e68ed89bd71d4c3218eba9a8b26fc6a24fdf820a32da93cd2790ea14b6e84583b11b464b6a70cc72b0cbe198470c4c43a30e310a68ec1eb1e292ff65fe8cb69933487464c4d479582297c6a352558ea6154438d925498ab2f545e98bd720cd3e1654692889d1b48d474692e29eeb3dd47c24df59bea315279bce7b14a932a60c1914e99333dc488750bba1761d428f1d1e30e8536363298d8c99171d040fa912a9e9b1d2c5348e7b251d36363a2871b0e8613346c68f4d191632646544e29a0a643747414c4b98ea37c28b6d21d1ef5328e3a58a6b1d1e427a84cc1f5213132a63458ca9194632e2966ca5d2599351e53992c8a31f3f1c8c74cd387da334a668ccd11a8d370e03a8dc29c8f49947238f6ea32f32146449196a3372b5468d52498e86161c924503da31229da765cecb23b134ae6958742a023404481e51c3827e470a776ce051dd934ae8088cb508de160c6794e7f8e92093473f527f8e3249fa69ecd3d1a55471646f91c511b939de29a85370ebd3d2e7378f4aa50f31043ae4d439a5a3dea621ca771a1f2a3494950d3806e0bec05d51ab9f7246aa8afc98b132634ec8af4f9b958e2b62756c31500f63ab2799ce431e653ace75c8eb29c37396475f92951cf629ac7b552e393163db491a927521e933f667e92e30b96386a96fd1e1054a4b7a741ce8312c534c64b1929912c946666368c7323313e467c88d309907320c6984f939f223e4a69acc831f2533466688d349a7b334469e5289a5123e6a821d28915654a4e9448ab099db33b49494fa99f524a4a6a2c9d91a892fae4b78beaa0eb1c84200874497ff1cac5ff514b83f602fa6a6cd4d0e954b862df92e0a2371b7488d4f458c8a3d128a1d1430e9145ce6349172a407480c3a14f6798e23d9a824cbd920914afe95f874e98430ce46104d65812a359276bced70ea1475e84591d6a1f7170487d50558c124152750cea12295417682e9074a3e347c48a54da7a27243228a8d0f31f722b5270ccce3242a1aa262acc550ca648fc3a751038e7e440c70c51358e7e038489a4f0f91be2374787903e98ab377462a874722a2369c82152919ad23fe2821c7530e56410c70f855b19c63a8a8a8c7410e92454432992910ea53b3603c8ecca2a31d243a38c550e82377485987530e321cac8a88e111c5a434c3a8855b0ab20ec468787410e9242cc62a87530e321d1c3958e110ea20ec47c3810b1daa388c78e8c431a86434c3a28e2d0ab6492c6ee83cf250e042c3a483b10e8a453473b874f2336070c0f881f722da312c1bf83811c523012943c74f0d4a090c8cd928703ee070a687c74b0b6a343c704868d19424b6c8678f369c5338a465b527b849e49ea656c741026e3f4279bcf37195a347272dc139026e32ca87ad0f51cb54afe12182fb0f76411a93dc13924f54a1e3a0810b0e920ec49278ce3250e16cc95f916c9a8335045a04d438e8e1d046ee874309de350c3a9872b0ca63f7c3a74d4385661d3a750cea123e14b7e96f8dfa9edf3dbc6a14ff98ea21aec2d28dfea5031d2c2da928099eb0fe495b4fdf8e9239948de8fb4a4f345a493c4e559b9234ea924c4691bd1454639187091da9416e82d8db6a41744e45928b39166a2d245a28dbb9c2a36ea6d1c6410ea1347e68f8d1a9e133c1c3b88f089a7334e45f551b1a3622faa94aca8b25293a465708e909d43391c4df4d1985561d3a852d0a50e9d4ae646f88dd257240fa6ddcdbb1a3233447508d351b46351a8e7c03707620bec86a8274a3ab237c46e84b5096e367a7c3c7530e5645e2765ccc72105315e62b873e9c8f3a344d04f739ee6396a6dbcb41168636dc1c383851c8d3c3e66491c4a037406c7878d691bfd3446688873e9a9b16bc6a64c21826e308278fcb3921623ec45928b211be63c7a971c6ad25c633f2889cd2916713dce9698f729ca729543a4874b14d63a3c94751f394fe2a048f98e52a1bf16c486f515ba52a456c8894c559bba31543a38ecb0e563e1c3298ea29f0f3b2c3298f86a13f29cc75f4f878e823e1c62a87471d96427c8ea84ef0e860f2c3a585bf0f32493c3a8872b239e1d3c3a283fd1bba482c8a892491caa0dd49258fdf1ffe381c7ec8d0700523d5a8eac36f1f0d3b2e3a782b30ea5473e62a8747239e37743958ecb0ca63a8a8cace9f1d813b2e7c38c550e8e473c395909f0e821d440858ecb1bba13bc3a183cb0e9616fc32991949d971d446ee865906563b2c751915109de47528afd14b1b8e26fa84fc72b1bba1924751909f09de16fc8ea5195a41646528e7d1cf0e9d3c6e5668acf05b60b8c3ae525d8e8200dc92e51cf85661d4a8cad195239d482e84f920b0d5d315662a87470e561d4c159874ea007275c6a24c558e923e1c6ee874718aa400c3a9874f1e36457c1588cf51f0e1d243a7915f0ea20ac43a0810b18aa3fe478d90030ea61d1c6ee8deb22be) (ReplayFast.packedGroup 6 0x33146ef85491c0a18b46be528d86223b8c11291a11af64a3486d82cf016602dc97f8f5325c94bce85992f125ea1d127eec2b1056a3cca7f6c143028a341a8bcc1031bd94c167298fb6989f06943a24c5187023144627837f1aa24c1465b4f058cba3c12618cdcb18623b8a6eac0951e4548ce3a885a324653e2e0258cb2a2cb1d44859916525e236943a291a11f15463e6c78ed0a2cb1d3c859875125e245948c786591baa1d4c3858f6523423b448bc8ed5249615642ad8fed0b4a44cc3388fdc9fdb1d147f692f305f643641c58f251ce64b0468380ad0512302491852f38732429a8c7c74f22ca42cc3a8918f0e8a0ac497d811925e24bcc8d0918525363ffc8b282fb1eca42cc3a98fed056a30bc86c87510c860c441e286bd0562341c7fb80fb1ad232dc8519283185930be3a886430d9235dc1588c2ea31f4bc46ead1a11ba94bce3a792f11fda4bcc8d08dd4a5e71d140d08d06a1a707d48694c2d851230b271cc7510d7a190471c52ef9b5a3e728b2d1a10e9245943a992ef0ea216949788e11230a44cc338855b1fb937563a98dd525e612648c75165a2ca10443a74ff99bf60a648f051658ea21d242d292f121661d4c8d0870b25de459432c912f1da23b542ad86711fb945963a782b1056a3ccc3a490b30ea64bbc3a8870b0556468418885a525e23f3c7c586492496156c3a2921522ca3fe2773c57d1dcd38e63a884c10d2a38e2978d2f10e9d30b61128ee49d6b080475a5081a10214a2978c2b30e561d4a83bd21d20ed44660fd9118985f35a47fb4f659eca09643a74f659eca1d3a77fc11303be3bfa7b2c3c51eca1cfc18e804d185e4bc461690b31d9e42cc39587529d9f4bdc3a88deb0e7e0c7402683c50e8a01ec1008c571d9e3b3475c8c0d182238ac0c08bef1bf54bde39f804d0cb20ccc75c8ebb18ae1d127b2cf650e9d332e188804d00f6080475c80dc9ecb4bc47b2834706860ccc665831125ee1d1461690b3078a0ad48138eaf1e66012c84b8f23185e37ec8d092f925fe0ccc61690270732397297fc0b925fd3d96978839925ee1d148598ccb25e2468497c898b0ea61d4494d8c2d1eca4bec96a88c713961c2c8888c0d18123a3c32c9025225e384433c86750ce22b8489f8ab90d1e1a5c348869506222dec1e286bd214a46cc6ff8e9f154640243a28dc7134234b47c18fa9132e26b44e18f891f1a400c7c88b310e2e156c2ac924b0ea237cc58f857d0faa143c45b91d51fa624ec863907723e234fc77992352312297c7cb8e4b1b5a4a4c7ce8ac51f4a2b647d5917522722ce48ce92b11c12394c6518fb720ba3eec7bf500989ce1d143a9875125361c2c888924b1ffe156c2ac8d8b19ca404c7278d49059e3b9470492b09ecb42cc66592f12342196481287530ea21c2c8978e110ce244442ad85591fba1d22665d0b30e561d4a7e9c745159a44b46f88e790592077c7e98f1519fe15e42c0854519954bde859875325e219643958ebaa5e34bc43a752f98ea6153c388911097f737ec5fd8cb6a5e34bc46d292f125f24bdc911821325f54bb62d88f66a5ef4bc43a8902521661d4c38592f724964bb47b28d6920113d967b29300a5db4bc481290b30ea644cc97687512342384433892f91fda4bdc15a870b06220f143a8855b0ab2409480492b11ad2382475b8ff6a5071b7494152f9a1661d4c97b874925f23f9c3a490b30ea64bdc2ac90e7197618248dc92f125f2488c2ad8311078a0ad46598c29233e485480c4fe7a1f64bc4859875325ee488c18883c5056a156c2ac92151fce33e4614905526053f9e7718e6f009632cc66091b920314c0e6598cbb1b1d4be63a490b30ea64bdc2ad855925da40943a89133234238443388fdca603012c68352f789ce4bc497b9223056a4c0410992f8a6034bdc9768d3725e242cc3a991a122221c4491182bd15461d242bc87070e12388c8c292f516f6387c3298e2d0e2e366c98052238342488a980cdc71342262c69b921d1f063ea44cb89ad13863e247c689cb20063e4452991871f2e36b45708ab90e9207ec5908311078a446c5358a77151a4a4c5628fa31f4a4c04981839b05de341c0258fe7212e30bc6818ee321b624ec6fd8b31059e2b3483b8ad9245645d4779913914ba2ce45398fb11d7e2ab45608ad521e62c9459a907f215e397c5a28b411a820d2c87f930580da3d4a981c3c5073a0514683530186220f141c6838f069e30ac68390270096425c72e8c2f1e4637ec97fc0b703754bf66598e1324454bee15a92f99fda32ca97bd0b325da1d448d09184a5eb1d4c3298ebaa5e7125c6ea518f8ea61c2c8c752f1a1661d4c3a292ed0ca63aea977c7510d9212fc3288d76a5db42cc3958752a5d708043a252e9832232da973c1df03c244f2804c7510d7a19246ff4ee78c5e3b9a8cec559242a41546c791b9233945f63a9854f22f94b2e87992cb15a943ee87d91171b1d44668df9118a27f1d4c303913e9dcf1c943848ee69ddb1adc3584f33828a3cca789c37d1e25326e83b8fcb221d369639f804d0402337a793c0e51e4d3ade6148ee2a28b0c5c6bd4bfb80da2fea7fcc2590ea21d243648ff9228a35a47b28ff7204e012c7918eb71b4a33ac64d8eec9b4f2abc58f905d158243cc56d91751f4e369a8cec267233a402286dc2c3058a3b8a6f3d163118d4b960848cb699eb))) (q (ReplayFast.packedGroup 6 0x407a676cced12c63ea487b893d12761e744b24dc98e8e1d4c3958416a00f401c3a54c8f8a86323a723ce471b91404663590109a4f349c7b452838ca64a0a71dc5d31c754a0663492809e0b15647824ea184b23a82616cc2d0e9538be7178746a5eb4bd43a852db874e4b6a75ecebd0e9546f61d391bca24b181489250dba1b61d1a6d8cdb10ea53fb62748fec9dcf1b3c77352238666488a81bc25b206d34de69b8746a22f182488b51bb84be46ea691cd23159946068c0875297af2f5c5e991069e0f2f745ec910697ff0ff416951998e8a384c90f4fd1806e3f427f2c741195a3f94659528b8ca61d4461d928b0e1613e490886710ce646645ff52a18dba4a825fcc3fb07ea2fe2842cf17210a3c1a767c6491c4d3fde7728be91dc548c63a48035246130be324925e9fb73f6c3a04f6f9ede1d4a68dd1a91a3548c614790009ba7331c6e952dd9bba1ab294fd29f25b93bc69598e131de130266a492e4a31f463c3a952e58e9635bc3bd8ee4a22344443a95241a4821d1a955cb4516f64aaa79ac5eb1e693d4e6728201217a1cfa97fc1df03063c527acc1df1eb1496608583ef237e4962691cacf20d2348a842d0eb21094a063a586dd2501436e76187dd1d8135f63a081f5021642643cd8f0a9cfb39f43544e058f363c42721c6bd0d761d0401b8748a1c7409c8718cb2a4df19249374c9b993646c290fd21f0e893bc68868744a2ab2dec694913f22aa42c2850d1530e8d413e273904e9c3b1cfc03d8e1ca1131b348444e278d76389a6afc4f10e8d4b764a787430e8224ec75892dc9fbb139c3a04f0589c63c12609c7451bf632dc6f68c1322413fb62ac8d549f871d1c2a78fc298334374883520b9f56482a7b2cad721e54a360198dfa9bb72fcc6ed52df83be078496f82a1054e32da91ec749074e2f4c5ea923c9b2b0a4c8f04f2397e641e28e8c751074a47443a84dc38e7e037c6e150178276405c3a1515f8e8604ec1e2915ea023132c8084dbb83ea37ec5fd81051bd947b65988b27166a47b45a58dba9d6b1d0c1e2804d1d6939f63f986a699373e0c3a1895112b2326a874c99321d226bc73e52218a6606443a14d039cde11c46814d138c62344a7bcce07196e37ec7bc5211a4221d42750d14d048630ec3a44f69a43a3e0c4ac910f132a3da47508dc89bbf470c68350fb882a104471652f38d7a1a9a84bc67916613e2e3a081870062406a723cf6d1c8d4bee4d090f49db318dc24686169e133c243a0500d80d64472932c73f119242547bb52fd9d5e4bf27a6ca531e9949d69258e94a5d31cac84650798e963bec3d88d6ea20f258c4b291070e823ac43a1907925d144363a9855122193dbe2a88edaa13342643a0509b8e8207d484d515f830e01146e752e3916e1cfc464909525c5372690e8f8312b2443c7bd8dc922be262c7b68f6f24ea4992710cbd317aa2f5c71052f1a3263c3a8b2d16504b21d3a8b2d0b30ea645942a7857b25e24be4304860b201a3cec859875322ca4bc497c860b0c124034388854f0af63a7c7178ed90e7e33940268d0d24aa1d128b2d1650e9d4bd608483771e31459697890b30ea645946d287450ca63aea803d013185a401a8b2d16525ea0cc419992fb25e242cc97a86591d761d148b283330662409c3a98f8b08020c4415a8eaf1e66012c84b92f324961bd487d8ddf24414bce859875325e2459497992f506660cc481386591d761d1418882b51d5e012c7998f23078a3cf484b858719ca0e6488d8d9503c24a3297dd2fb0e913e2e97890b325ea19648b283330ea638b415a8eaf19763e2a97ad0b322ca4bc497a874524463d943a482b125f53d9685992f125ea1d148b2922325e61d4c7b283c51832139c7f48fed0e2e1c541588311056a3f7481392fb19661b0c65d804b1e4640dc88d92211b9633ac67c90551b1e39d47f18d5f1b2a33148d09111214235a4778854b0a8215247218e051af93fb68b290b325e24bd43a292230ea60ac415a8cb31976194c7c58e2c983342cc97892f50e8a459491192f30ea60f1460c8fed08020ac418882b51fba409c659804b212e436c37a90fb1bbe3b8a86dc2b122ca42cc97892f50e8a488c659804b06221d4c79e8ce50b0e404c71a8bdb223636527f6d16521664bc497a874524461d4c7f682b1056a32cc65d8f8a9bbf08946fd82cf18093fb685992f10ea6194c7164c19a1661d4c88d90b325e24bd43a2924b18320ac4709804b1fba45949119027212e3c8c3d090b325e21d4c3fa9165078a0e349464c19a5e242cc92587530ca638b297bce6317f5334e1d0840d03f2334a979d0b322ca4bc4979833125ee4bcc8b28c1900960ad4757511d8216447260cd2f32166459424c833306621d4c97d87491f160c4474f916525e60cc4978865921663aec3a282b51e663abc791909706664bec3a48753078a0e6488d928d2282306477152f39d3e4bcc39f804d18ae42cc3a992f10e8a194c75d52f3a1661d4c8b2849925e615446c7874524463e2c9118cc125f61d227c5cd8f1982156487390fb20aa33e418882b51f164882979d2f12166126424b8e9f06224bcc8b292231eca0ac497d82b5196640dc3a48753078a3fb43618ee700963c8c67590971aba38b438a871709ce446c8a08ee319f2089482a8dfb23724104946838d234244448508d69021235547788cb71b9e) (q (ReplayFast.packedGroup 6 0x29e2779c9c11de533b667689969a4333b46904fa99f52265a9a4cfa9133134ee7d48d20a18f431c69d4d3fa18e34fa7b8d0c71329487690e8f709f0748747c14d2d9a5a3dc27b0cf6126914a4674a92909acf19646b351c798d6471a7b4d1b91ed1349e6938e46a02331cc8084ca199421d1a713c2591c4d4d162779344a3471b7c8d150ef834243ba882d1050e913b26324930e9ad70fac6b552a18c824a82617cc2f0ea5443688687529ebf04dc7af4e2f9c5e1d1a673cce519ce033476450058342401276ec7291db94bd674f92f4a24b17148924c2f8e5630ba9b3c74b04863402993cf8f264d320e8d08ed0a64f4c9c6415369a6d2272c69a5369a6d224f487b8fa926ce48748d85369a6d23ea490e8f82a6df1d144d08dc71f194da66909369132e3e3c4e58d34a47f3a640858158993734b47c14e6d8e5619247365369939634d49b39369243a1d1c4c5854d0af6326c3a7923f0e8e160c6ba5335a66a1d3a9b6c7451342371c98c536b842e39ca9b4c9a10e8a34846e38f8ca6cf34844cc8f8ea6cb0ec4958510d8e56194c8864fd38e7e232484a8e509b9b33b44c58d21132e3e3a940c74b2502382436e8dcd0d4949fe71183e51b613a363a184e91d1932862748e749d1b1d0c2c38c0c9ebf046c7af4f6d9eda3a327a6cf4d0e91359e1948d67194249fa954ce0725523f4a9b1c3a5201e0e729b0c74f05f609346bd535fa42a413a97dd04f0e913a3674692faa2871d2410c9142a6bb0f846bd4bcf979e2f24959900ca6b71adc74d535985661d3a88fc06f223d308e6118deca6af4d4c84251ed9f7246a27d8cfb123d934ae3a186e91a5549f6807927c98af1cfc0268c56a6ab36943a5535398723caa702c73f196e354401e8db29c5f139c3958e2ea22b1d0c1e5811f222a08040268e04a6a340942d28e7ea28b1d3c12c840f22894d3e74f8d8aa69b33ac01b8eea99eb2a943a68fb919e9456e83587429947328c8ad8ebea3f301bc8fc534b8e960a547724f6b97d22fc46d952959d7e4a5492b8f6aa22b1d0c02683cb222949ae711870d24d606ea9a4ce410d4e4534680534780d6434a706c1f51c194d169258e9f254d4d0e74f8ec0a68332246428d52a67f158c0f28744a67b2b343128ace99bb381466e533b94d61d2c7ca8f99189a461a713d14d0486389c3a453399cde34027a0c7451bba1b7c616874304023d02730c2051cc14cde070804301b934063a583111a014cd617d8243208d4cce3248e40a6632f445e68fcf1a961d328f3c0df23cd4cbe3a48037074e0bec1268e88a6571d2c114932aa65b46b43a4532b84ae3b8a994c743129e3ac46795327a1d2400a992d07507be3b6a991c74b0622401a931c34d06aa4af276cc61d1db14a7e94f8d3e9e7313bc36f86b09807300c1434dd39ba6348a7cbc3b109ce1d027cacf951f2e495c53b4f7ba43a3dea88ac743023e4452923c18b0a51437e86f874a99e725648874d7f9afe33cc9234d1387de398a6e0c74d1b82344c79c53138e962f6c5ee9312a21302f47449108980b3014931532184b2090c3a4931f8e56194c91c4d8d8e8a1d0c2c184ef1b194c760cf85330e814c6e0ff91029edf1d4c3958f6ea63326b44e14f218d763c82967d29f259d427e3a58a691cf6427a98bc2ab1545420626f9080a5b3096496c53118e564c4294bd1f5252d49be395926ea62b0c44616531386223022988cce3260d3b7e2a88ede9b0f1af46c3530f8d7a36627a0cebd256d48463a8870b24213ba67f881e10e893c86721908b1e421d2276bced7225e3ba48458fda993b1d443268c9d1e814c2e39587529e433c84985530d8e861324924500582324012948c1c1038a388c94852d9a29a090c96c530ba116390c7924ecfa42a3b3a984c74b14d6420c7cc4e2b8d4a42bc6ee8cdc9cd71d0c7358fd917ee30047154edd8e3e163436d8edca34737748d153079c12393a8f2c10923c930263a58243181143fe6ee92530e9149763a0810b24b942be277907f8dbe1a92915ce2307ca4442981d0350dae366280cd0351b31467e84583a30d593f5e3a48305006e3f5a766d21525d132463a98653230149de07e9276a5b34b643a450ef820643ba762cddd0dba450264bcc971d8a324465c4be18e8204e45f08ecc9feb3fd43218f409d9b1d043a4802f1d9a3a647864c298b0e33942c18d0d0e893f467e88740a4bf1d4c321925e9fcf1d0c231852f1aa5449632a91249cd71d0c735877b1b013ade0d28deca52f41bc94b9106a6031384943c6530dbe1ab2753c6dd1c121aaa884d1091d4e4002623cc47250d3dfe65f91b8a4fb32cc757927ca563060c0838158a43f1d1403d921ea33b1d241d380371d11474e15991d29e733ce403880ba9c971d0c36f8eaaa3e3422c73e86b10746368a7e9c6dd24fd40267838e489bff2fdc60251b3812e430a727c6530dba1a9296bd2d71c9d42b632986dd215933d66dc8ad4989f313c67a4c118e5633648274de39ffe2b345678e8b1bc530363a184710dd2358a97ac1fb1b1536763728d9ca38f31cc6378d690216471c3a8524d881e49326cec63b1b3935ae0f18d6aa49b0c4c7304d6b86fe35aa82bc1f520ad4a7e90e929ea18f431c926874097ff08ac5ff51fb8ea247ec3d392f49d9b1d040178c1aa38b31f463d9095238a1cfa829cdc720a61d127b4ccb508d2) (ReplayFast.packedGroup 6 0xac475c87470e5649848e9907525a9443615987530ca60aac3a682b5009a0c743a3872b24c2474c3a2907500f64b5406e904b1a0e47fc8498d6501661d043a4910d229a3972886d165209d2fae3a382ab0e9a0acc3a982b717d6443432987530e564074930874500f64b5a886c2b3056e0804886874497d70adc159811f221a1d1290ed21d221e2fac8e68f7a99bb33743a14f978e920bec7cb82431ce63c9410c874d0c8230bc92581a50ea61cac3858c82985f1d2417d8f97048639cc792835724c64a346f682b3234230ba739c74905f63e5c121928d1ce60a3c144803719d600b41328e430e82139c8808eb71c460fb41f2879507d60d141a492550ea60ad418882b11c2632cc96081fb03e602b47a390c507f6488471a8c591af54b0639584e70e92430474a8d492582044493b8f151fe2056c6128743218a45149434eb78e9233ac01b874109ce440472182fb1f2e090c9468e73005a0a3c1448eb71ad2042477581fb17f60ac47094eb78e9233ac01b874109ce440417d8f9704864a340168eb71bda1d4c9258e130e5646849984e738e9239cc77a90e106aa0d5c109803719d6384c3a08ded09ce4402946c74903be07846a48e731dea085c9464f978e920e8c1a0834d1f2e0d4c1d88741231649ac79e83f91ea93cf679e874906a60d341d18f9707621d048c58ded0c821af41a882fb1b3239b43958ddd0e963a8486c93151bf549ae79e8353069a1d241d18f9707621d048c58ded0c821af41a882fb0ea63664736872b1bba1d2c75090d9262a37ea8c5c6410d7a492c0d287a10ea63664395918b03f649ac8d08ed0a3171d4c3958d75231634dc6728e1c9e7b4d648d08c2ea44348840888f14a11b352475dc03320013dfe7bf90b70e993dfe7bf874722361d2c18883930ca61ecc206840f082210548b28ebb0e861d1484685c50b8e363c87d90751e7a33942c3873f00f646447f18c6518c2440a7f1c7470e8a161c39f807b19ca1d2c1888fe3012e4cdc6c24f3d9efe194c3a3841522361d2c8b28743211a17142e38d8f21f61b7c2088ebb0e8a0c44273839907360e4c36187b3081a103c79e8d751f860ad49958e6f1ea2358c8d285012372336c6bb873f009246446598e131e514cae0fd911b0e96139c8b28743211a17142e38d8f26861d143618653265645046188d95242214cc2808d551aee46e4873922b0e7e343489a8db31b861dfc0ff92f7196e07340848f1518a2311a908cd8f268641d43a186df0e8a194c7a4937d19b6132c90891b921ce48ac39f91351b66370c8908cb71c2604246ea80af2231361602487451c26305c7808d8523c13f8e67285871a213dfe74d84e70e8d3bc6969923521754e0e91a910725a546de72a92071de6371c9bc4bd7a21e3f2c6964f1f9a523c7c8645381a5a63f2c69f4d859b0a1d2a74dce9b216e1d326c2c22526953a6e85486c30ca61a9c6e88e9b0ca6171c3a38d8f0e324d647164e9b8e8e3b9c85486c30ca61a9c2e38dd11b1e272c35686db229a2b8474d93010e8636143a5938112a234845358b5115720c445eb8d850e960c4485486c30ca61a9c2e38dd10e8e363c8a693010e864e0411291b71dc61cfc0258e2f1a6e07ec9c187451de2341c7bf8fe29de3171c6c7865321520adc15982b11a0e3bc48c2918f264a362465f81190ea2388c90a810321ad2f5e5eb865321524d646c44bd78e8a26849b78dc7270a2f4c5ea8bd7008a3fdc6748ebd1d52372c7b0822914a623745f98b311a6a373c9848c951c5e34dc4c5857919da22dc73c936d056a3e0c80189592432443c7c289931f3a26a49038a5d14e63afc8218ac51f8a45d46708cd7118e42d47bb8f1125a6046491a8cb3251e04e485b905d12762a8c87991cb1a522ce47d84cd7840201ec04b80dc992b1cfc1008c94a70b1b0c98087430e9636943a583110d86194c35385c71ba21d1c6c789cb0d5a4c043a18e2f1a6e4e0c9c288c719ae080403d8097189e03747168d5120ea3bfa9c2d2510d864c044a8898b19da268498c8d2126de400c7c8933b116e3e0c4ac8ee70ca61ab436d8e9b0af239e43a58ab90d4e171c6e88d8f15c21d0c5358b51216a313c5bd8e2d0ce21c5433e867f23aa2d0c6cd8b311eee2fac4c989a9240e40f47c28f9d270a33b498c900314d622dc7c189591eee2fac4c989a9240e40f43a58f051b7a143c2808b21127625947d290f51f66297c9628aaf14e6482a9c2d0e7230a2c847d28fab1efa33448b38e1516922ce489c917515b22b1468782ab1545482e8218ac7241542d636d85791cf222dc5708a6b0ca62d447f19359237242dc5bd8e2d154619f48ea8dad1e0a36f47ce850f0a022c847d2893b12ca43d4693903d21694e0e9ac8d88a62b1d2c1219314a70337741e286aca3830fbc8e0537f85561d329bec6710cee3d227fcc04d1bd149263a184ed249136566ca829b1bf536566ca8ff8a6f73dec9694e6186423982685c04d1a154de64cf92d29b7f1d748f08dbe9e333c5c3d38f18a6ef26a46a25375a4564bda696cd2d221e2fac8e68d42a6e7326c4ac8beb265224f46a15371927624f4835932899331d0449d8eb11931456e7b89073127a3ac48ad893aa64f3e249934e5199363942949ca8f2525410e5479042a5132a3c9444f95951a410a8c4d1891f2946c68c48a78a30f461c7ca4e47a30e))))) (q (q (q (ReplayFast.packedGroup 6 0x4cb43a78e9f0a9e15443a2924b269a07d401b934721a60ec408592f70386085c87e8f1d0cb230f482791cf181e42629a6c72b0ab6156490a87410ca6413a6e8c5510a9e262c7c18fa926da3e249b789cb20063e449968ae10e9e15ac74f89a10e8a156c2ac924b0e561d2452a91871ba21cfc46490950ca64d649838b7b0e9629ac74792191f0a46849a68e23227e1d243a5824314d60bec52a88b71b8e262c5a88f971cc62c8469192811276487469f8993246a26a4729920714ba4b0c5399043217e2abc5638ad922ea44e48588b2521e62b547dc82ab154544fe3a8913f1a321d3285fcf9f1f494a063a481f5006e0ec48845373929e4dca6e8cdd121161cac2b4856b0ace42f4307918d0aa2153c4c58f831f524db47c4936f1396400c7c88a55230e1d3c3a482fb265a3a7c4d087450ab615649258b510e324d649839281269a29ac74782431c4648647c290bf1c461d243a782431d1e2b846e3898b1d1638443a88b2126d6398c97b8cb7207e07d449d921d132626a490392c31f2a3e7c7d291551a322a8a8aacdc7116e48744c989a9240e4b0c7458ae1155a2b1c56c917522aa43cc56a8fb91ca648d469f82cb1bcd42fe3a690bf220a1d046fd86bd1bf237b43a8802d0206352a678d29725a537de687929324ae29ca6e8c72b0ad215ac2b390bd0c1e46343a4932d0e9e3a7c2a785510e8a492c3538e41229a1d2c6e881f5006e37dc3a6871926b238449a687511c460ec46784dd18ad646343958dd10ad2159c85e860f269933c69b592f6a69b4d648c04dd18de6388c3a4856b231a1cac720874b1d1e272c2a8854f13163e0c7d4936d2006295453592190e8a371c4d0893b243a264c4d4920725863e547c4936f1f22461c7c286ad1bba159c353914d09321d3c9968e9f0ab615649258b511ba24d3467893151bf537467118dc7131622dc49d921d132626a490392c30e961d3c3a482fb15c2430c6e882891bf637b46788eef1ba63e7c86790cb0e160424590903f1aa23e944638d3f246a394c5578ac715b245d48aa90f315aa2fc47dc50cf9a321d326e8c74f0e920bec80087510e1634643a64bf1a16e2a8a996c74f0ad63a7c2ad85590e564cb43a18bf1265a1d0c3a7856b1d3e156c2ac872b242a37443a58e690dc6433c6b98e190dee1bc48c691730e821cfc2e785cd03ea38048784bf18e9200cc17d90c317ca03845f8873f231a39a47328ef523ae45026e8c72b0ab6156490a856b18761d442b385691d3e153c2a8874524962fac85e918d1ba239a497e904f1d46422c3a08ddd0062042c82b8f0b24121d345f9905519f234943d78efaa65b4cb43a5874f1d3e15443a2855b0ab22fac24c8eb9006600c43a48c110e813ae639585690ad6159c2a887451d3e1d3c996874b17d642f424c918d23a61d2414782fb04863bd48eb8ebc9823485460851d38ab615643959215187630446e88751211635f25f5c73f063244d2996c72b0ab2156c2b59306a2d735f43a851238e8a37ec39f831923ba448c65b8d51023a01cc8b58cb29c3b1cfc3a282011c394bf60fa8741209e1d1a74bc73f009234329b5c74905124daa96fc07707ea07a47804c9f8e86161c26f8c9ea4eb045c1b950db856a32ca8b5c73f014645aa760cec125ea436c93a50cf99b2433a705ce0b25be1d226fbc2f71bed2fb61f58beca19b1d1403d902b0f424332665cccb0e8d498670491b49997332c4e582b30ea60aac3a682b70e56498415a82b11d2e4bf45e5932c9d2f3a5c3a082b305561d345f591d31d72492c3a9872b24c20adc80987450ab2156c15a82b1009a0c74605824324f632cc96a8119059a3fc40f08c091a924c442d882871ece37d2605cb5105661d4c39582ab0e9a2fac9308653056e3e1c4c58e97127a43dc7d4936d1f1226843a28dc71f1a400c7c887411816474c75c85590ab6492c5988aa316f6013418e874914a648e490a91871a724a2c6d689931352481c52e91b1265a4b5408c82d1059a4a6c7f88e2b19ba36047358ab9164207846718df517de4b1c6a0904d186a29ac6b78a7305d63a42665ce970e82302c15982ab0e9a2fac8e98eb924961d4c39592610ca60adc809874500f6156c15a82b1009a0c7466580dd17964b5408c82ed05d24bf4166929b23463fc43a881e123321d0491c8ea319ba36046718df51fb230cc61a8d6ea3331d249188d492332085c89852fd8e8a32cc97e92d525361d42996ce970e8240dc6834e9798160acc155874d23a63ae492587530e56194c2ac855b063a139c8b293071d2e0acc155874d23a61d4c39592610ca6404c3a292d502320b348d18ff124a6078460487489d2f341c6b2935f0e91302e15982ab0e9a474c75c924b0ea61cac930865320261d142ac855b056a0ac4026831d1e66396c3a084e7260e4bec60590130e56194c27393071d2e0b347718d6f1bba05945f89253265a487a74bce97204205947544c0b9996302c96a8ff1059a07847718c0921fd4bee8a6824325f5474e3a982010e8e1d14886c72b24c13ae675c82b30ea6194c155874d056e0ad4026831d221a1d1c395926123a6387c3a2907500f64b5496b80dd2096044c0b28d51044a300c169510d8e8e3ae488682eb05661d4c32990a923a61c6c15b932505561d3496a8d07212635943a0874909ce459474d4eb985661d4c32982ab0e9a) (q (ReplayFast.packedGroup 6 0x40ac8ee83150e864a947348e651f3a1d2c535935d1f4a3a3c90c8b7b1a1e2b1456c9175227243248798ad515822ab4961920713522ffc4c94de3918e41b408f8fff1bc61d141fe8e691cca401a6f1c95112b22f5c4c989a9240e29748d88de31c8239b48458e430e8232b47f281f51cb643545f090909bc7295452e8ae10e8a0ff458f874b14d64b0c1888a7320862ab41598de3158a2b045bd8f9d1f8a399a803c74b06220f2c6808171200d41b668c8aa30aa2153c4c588b71f063ea49b68f8926de272c8018f9119921d44324872b0ad615a42b3924b0ab2156c6e88e21217a37bc52a91871b5a1d342cf860915c21c2c55c87451b8e26845a8874326e639a44c9874b14d626a47479219240e0acc68792c316f636c4562906d1f46425c6d392872266394c35c86b3127a48d48ea8d3e97ff4874994893c9c431d1415a83fd0c921cfc03d902b062a1d0c7348e651d9e1d2c7108bff2322448c61b91d718593326329855b0ab233248a692151c121d3c3a58ca7051e3aea653c5510e8a374465383fd0ab615646648c87196a3304704874b0e9e0c4490a914d0ad6159c74f924b0e560ad468a855919921d3c2ad8e090e963a7c15982fb214a15443a28ca707fa0c4490a914d1a321d342b585690a9e492c39593390e961d1403d849f1e8230148cf928ca6734ce436f934d0e854ce617d874b04560c443a2919f26d64a347198c59267201dc65b81091cc63de41f683eb184a3724862841d1ae243849728e24a6731d141fe8f03180a0dc499c4d158e7e315c03d8f410e862ffc8cf8c37224538967128d14994f3464551855b0ab23324704874b1d1e29ac2a8854f13163e249b789cb242a295469a8f991b5a321c65a8cc115c21d3c653914d0e9a374455c856b0ad23a7c3a28dc71342492c3958b5116624d645bd907d1bba475c3568f1f0ab61564704874b242a1d3c8a6828f1d753c7e78f88b705f63e5c9b5928d1f063ea49b690032432343c64c8fd31c3a231c03d849f180a41d4163927f22c6398c65b4f1f94d61d2c52a8b511192315c64d9373129e3ea48748993200626a490c92071a1e4b0c5628aad1f463f14560917519c23c7c8798ad5235241a49519364a0fb156c2ac8cc91c121d2c3a79215229a41f4147914117c60bec800507d8ab233243a78dd10ab6382498a935916f62cc468c8aa30e963a3c53585510a9e262c7c4936f1396485452a8d351f3236b4570874d157215ac74f87451b8e26843958b5120fa1564664874f1ba2156c70493150aa21d142a78dfb26b22dec68c8aa30e963a3c535898b1f124dbc4e5921514aa34d47cc8dad190e32d4660831115c2329c8a6874d0ad615a474f89a124961cac5a888b705f63e5c7c18fa926da400c90c8d0f1fa61b7c8cf8c991c3a231c03d84a1093e37a46028cdb059a416c66c90751ede1d147f8928d1c7d41f64648c5719364dcc3a1894f1f5243a44c99287200626a490c92071a1e4b0c5628aad1f8a3e8c560917519c23c7c8798ad5235241a49b24ebb85f63aea9b2ce531a82441c91a8dd925a62c846a186bd1279416e0678ee29c3b2c845988dc713164dcc4c989a9240e4b0c70e905b1bb1326645b874b1d1e343c7e982fb056a371c4c58b5121ca332c75888c71c3a481c4d48993193207d472d803726ca4a0270ecb211662371c4c592c32176376491a8d4125a64584914893b1a5d3f4e5908f8316621d2c6e3898b16a21d0c4a88ccb12b2231c5eb89931352481c96190bb1bb248d46a0916124523f4a664cd1915461d346e889cb0ad6159c2b48e9f0aa2153c4c58f8926de1d146e389a10e562d443528ddd19921d2c5358e1d19921cac2b586a51a321d349a690af0e8538769ac90af16f61d0c4a88e1d19da42f49b6874f15c2182483e88b72006090c98a92b921ca3e0c7c8933b1d7a4e1466592f3252e25646d68a55118e2f5c90c8f77132646dc778534d8e9608ac2a8874507fa15ac2b385691d3e153c925872b023e387433f8fff217a1d3c304831124fe398c6044cc98ad61cac2ad8559260d4d1e758932d9a864b4a6e8c9cb0ad6153c2a887451b8e262c4d0855b0ab21cac45b8dd1242a4dc44c989a9240e4cb491a934725a6434c9348950a68f272c2a785510e8a371c4d0898b116e37442ad8559242a4dc44c989a9240e4cb491a872b0ad64d1c664934d0ab6156490a854f131615444d0872b209e3ac48fa906f231a1d0c65c88c920d647147e9534d8e8241ac93487429fa724ec69f53719f0648749b88f830e564874887893d1fa64634827532d8e56156c2ac8dd1242a15ac61d8751265a4d1c5ed8d410aa2153c4c58f831f524db47c4936f1396400c7c8934d14a6461c5908ae124962d4452e91b11cb2386c944904321fa3744395855b0ab248542b58c3b0ea2159c2b485510e8a153c9258653260e3a948278ea30e961d0434091150e7e415c85e90550e9943f6598865326b2413c5bd874120ae1d345518dd8a68f15442a7872b0ab615646e892150ad630ec3a8932d0e8a492c9a38cb71a26398c3a68e2307ca181c64850d38e5649947bd918d209e24f29a3d32d0aa21d142a7872b0ab615646e892150ad630ec3a8924b00da491432992fca69b1cac2ad85591ba248542b58c3b0ea24d3471183ef07ca1d343038c90a69b1cac2ad85591ba248542b58c3b0ea2) (ReplayFast.packedGroup 6 0x3dc2956c64925593ce635d8f389cab182c8c752ff82264bfa730c3c11cc147d63a987190c861c2c3038db09fef08ac7fb50739a1e37dc8ec91d324e241ca900c5bf24014bfe08292fea36f2f4c3a28bdb1ffe1e5c95b524d8786493279ac4651e6943be09b90ee9a031d2c1e5804b04b63402776c6d51dd93dc64c5893b243a264c3a08f711a5e481c86e898b236e481c82991f49c932b049b892c89ba3492c0d28e1ea2a7454c3a783191ba1460630391809df31d241d18245042e0a2477c4f4f9cde3d3a6b5c2dd1ad534162c4857f1cf14ad638392b4a527343c94991d926e249449034ff999ca3fe28f1cc8123c54dee4a7937b0e8538c63a18df11c6234128c9cdb923261d329c1c98b20d24a8c9c19193a67e464c896504f94d21d2c8019219209e343c903933f1c914dee3a0893b1d624dea651cca315594b0e83a83f91c594aae5a492aaa21f2c9c8874d838d7a360a714ce292586395484e8f709b0f1af427086ac9e6329a43a58f3119f54b0e67a8e28a30736ac7b2906923063eda6ecc72b1c3d38a64cf89a90e8a481c71491b697ff3e0c5ff4def96922c9459a92aba2724aaa667caa3188547a612d8d069947328c8f44f13a2ce33428bfd0c522fe3c4a94bd29719e53c6e78d8ccf1cf133fe67f8cb89f973f2c90e4e1596a23852789c3bd031e3c4a6a5cb491cbd2fae39f809717d53f2e7e58cf298eb2b0463a92c89ca334b47e58e50a3a30af415f91d11a953b3e8b38d3c9f5b3ebc89c8d931661431e59290c6a13f1d24529909e9f7b3ef45a34d299a523eb2887cd29167544e689c8faca18f44e459d4f8f958e2b6a7d0cac51f413e365628ada9f133e247c64d3b9a763e3a690cd211f1d3df65bd8f7c9f032dec7c0516796f6459a926c3fb24993ace5e68eb29d773aec3a45313a6261d2a96bd2d70e8939861fd8e609e333c643a84f719ee2431a877c32d21dd47ce8f9903c9ee348747b84e519ca2443a73bc6df09de1ab2804cdad1f3d47a63a48a5323d1427e52e909f155941be83790089d4b3a943a6524d84064932621ca530e921d2c5348e7b188533c66789234a3d3297484f50cd861e3c9a975d2eb2199420626490809a17342c39f51f5a0de47d48f44e319c624cf473b50d385661d3a759c73f00f60c547594c2198421d4c159874e9cef39dc82250bb849242ea81eca690e9640f482750bb806e0ec410992bca62708949894ea585660adc7e74c2198421cac80d874e984334643a6501b85660adc97c4c9d8cee3272936d26d2035328e52f8a7319453cc679b8f30a67f26dc99f89b4a3b32f745ed908298eb31d463b91d8a3a731f463f91d8a6e32f4c5ea9082a09f343c79b8df6a3d347a4883518d9e9a3eda999c72b26653c3e7838f0ea65b1d0449d906f2659374612c8dae9cab395467a536fa52a2ab25ebc95917ad418e39f820120c541ce4d090730e8930ee3a48243051e3aea8aecebf20853bb62738eeca3e740f49494df794ba37da930c6dd24c141ce83991f29c6b41cc72a537793264dda97dc25925f5393e09e813b1c9d443688687529bef46c46fb4ffd8c8e3ff26fed0751bfa38d271bc7411966403c84d50099a7e48d452a8749251e402467d4e858e8614bc7424f738e8a26846e38f72a527343c85c9292a293371c8a451f3935233d66e39206a1e7262c8db51eda3da43ca808c73f062a34427fdce8b15722b02780cce50b063c02702c73f012a38126ffcbdb17b22f4c0fd857b17f530066008dfe9c8f29747234ff99cde3fe28a3c13b228d31be6378c6b1ff6404296fc7451a924b7c8625061a0c21cfa72cca5f1cb147b68f68cf49abf051c6af8742a1d71d041d290ea9fe71d0409d83a71fe547668ec91f30e923a3c3a55083a10638dc8ae4e218e9232dc6a48eba99931cac2b58cc90e92388493487429c4315ac74f85510e8a156c2ac872b1c421cac66487490ad6156c2ac921518761d442a8854f13163e249b789cb14a634d468c8aa30e9a37442b385690e8a371c4d0924b16a242f48c684990e9e2b8466088b7209e0ad49b891d31f061d049a490e9132600ac8359003135232cc8c392071ebe30846d68a5d16f646c49838ea52176254491a90d325a5388662b93070e95332668c8aa30e9a272c2b585670ad23a7c2a8854f13163e249b787451b8e26842ad85590e562d446648751163e19247108b3126b24c1c6f98b7b0e9629ac747874f15c23b3c62b90bd1bde29547c18d3519963ea47cc88c726da36b480192191a1e376496192071352264c5eb921d12b224f44a886df1b0d3b3e7108ae10e5615642ad856b260e1d2c7478a6b26b22dec66487511be62cc43248b1f1a322a8c3a689cb0aa2153c4c58f8926de1d146e389a116a21d0c4a78ecf0dbe33b452a930f26da34d449e90031f3248646d68d0f1bb24b0c90389a9243a264a710c74f19921d443248dd10ad6159c2b48e9f0aa2156c2ac924b0e560ad417d8e21217a33046f18033218603845f288c71ec241b484586bd1fe6396c3a04de39a322a8c2a8854f13163e0c7d4936d1f124dbc4e590031f2233243a886490e5615ac2b48567249615642ad8dd11c4242f46f78a55230e36b466082fb0e8a0ad41fe874d15723a7c6e389a116a2378c7c18fa926da3e249b790031f2229548c38dad15c21d141fe87510c922c7c6e389a116a2))) (q (ReplayFast.packedGroup 6 0x318e97c926325ed32862ac8ca09da707840368ed2a47f07d43a4803723ce48fa633cc6718c64c6a904cf0b24123c8a7facd6902163fd27fbc74b077e3fda91ec7530aa21d142a782b503ea492c3a48e7f074e0bec01b9025247a3bd47018bfb244e388c07f8fc7197646446594fc78ea6153c92585510e8a489c07f92290ea20ad418881f50ab6363c7e38cc11daa403c659902720ea42446e0827717ed333e08591c0a0a3050404e9090a11f0274847512ba49606948884ff383ea04ec3a48ff3020a44aa7f9c749265e3fca5edcbdb17f54d4e3a883a502164d4c82852cb93164b2a7c6c73f119242547284c238d7a308a8b6c94f22d94cce872875118464cca84ed09d1f1936e63a4874b1cf629a45298ab924323e747c28db9199d40be8178f6919d64262769ce950376388c9258ed2a2771d7489d829f219943563a482fb196643540168e88a113422436191ef0e9134066808d06986330c46a84ed18ea63b54768924b1de741d438d91b6a67f30844c588c717ae40c499f8ef320d64cb29b8c98b26e140be8178f6899ef1cac88b90aca6e34b249b891d2a3df090c9b5529da53a353c8f78cf69dbf3b7c3a94d2d8e8a371c4d0898b19363ea49b68d2c9dbf1c6c76f4cf18ea61c2c6788fef0ab6182c81c4c0781f6301c90d4fdd83ea3f74798537785561d3a981d33d260639e2679c74914aa3a3c9b48f98983307ec0fa8d750e814c667d490e9263230646794d2d9a5a4dda5eccbdd17b2324c68e4ea585563a92829d0531a614cfe463873f131638d49038f77267e4bc2973d0e71f9d308e3a081f51845495e3a0813b1fa1308e8458e431fb546363958fcea11f098c0a2908ea43b48748188c2113154e0e04b91e69eaf45944a74d578e820e9c01b8f0aa1331d041d290989fa31d040fa8749006e0e9c7e88c1b1aae3d5a5e7c3e5179d3d9655c8dab1eca4e0c8c64c55a49e31543a14c1d983a308a610cc210e8d40563a081f5006e4052626d2d1189947ce8f992571a1d31368ae8c4d252942e67ce90b925cd4d1e4a793470e8533467249174a5f31d1c97c82b30e9d4be63a9872b23424be43a682ab0e9d428684e8e489d7f3afc5604fada5de3eb269ecd3d21423342724d0711572392294bcfbb1f7d474e9688bf5a51231349644bf785ca0b4c5fb8bf50189496e3a482fb006e090c92d4c3f82163c2a8f4d1e91cb941163a18df1208a30fa767d2ef1d9d3c3e088912099ff336c7fc5087a10e33fa846d069211a4a92724d2d318ee3e329a3c74112764d1a7c6cab915461d3481d8f8d1c9240ca6abcd571d31378e2ee8de29ff33fe439f52d3954637dc8388c7595461d3481d8f8d18ea37c29abc751074a042c9ab90509f1f11a46a94eab8e86138436f8eaa9e4f0a4c7934ff99b863fe48854ffba2ea3e6e7cd8ffb1f1d4cb6463893b1a864cb4463873f25a63c3c9c051d9927643dc3a0903d1a1e481c8ec91d3252e40c2955ceaf201e49da79cd2151e71351e5518d470e993ece4a78743127a3ecc3a0506da0da4aaa7dfd0c71f7e3e82965d38326e24b2a678ce091fdd4dc68ec91d326e233c27d0cfa11f5e3e0472f8cd09bdf2cc46f9522da00648b2625caa319462b046254df3a2261d4458f8df31bdd397e8b38e5f168a4de47de4fb39b563d945668acf20d23edc3158e831f6541ee83d8d4aa45b40f4916904e9a8f40ec7c693831a8d4de66f98b209a4333b469050dda3e641c46d692c915823e3c8cd90dc99eb48d48d84e359c6a33d49bc8ef2a6e347649b89250a60b395c56051e38e861b7c8f14c4b9546312a966ca6b157229543a28dc71342481c9668ab91b563d949c193049d1b3a347044fada0763eb279bca690e964b9c7ce8f3720e12f96534874b25a22f92767cfa51d9d3eb67d2917524753df67be90c716623eb46c98f129f7f2cc47df8d9325553afe9478ebe9baf375c3a14d878dbe19046c351398ea22c7c6f99139218e3c4a86ecdab19c23df68898faf1efa33448b390dd22ae3852944ce5926dd410e8219059251148ee91d91391e25342e39f807b1a163d2c6864c4b989631ec8c14ca394d2328a789cf7d21ba3c4a8eecac1212f3e348ba8dab218e3eb47be8cd122ce437470a8b43212e4192625caa30e9a36ac625918394d2460c3a54ecfa0763eac8ba8f7d24763b3a923d2471bd140ae7048f449d9f4374767506d96624192755ce450f8e3aaa7b0c74b196a382486f4be5a2ba3cdc94a4e579d7e3cdc7144f6d968a397a8adc98b22b63dc2693cd271eda297c72b4fcb9f063f2c5ff4bd7a6e6326c5eb4f8196963e0270acb4b1c29397e5a58e5ea59f2d247c050dd969238527d0cb2716693efe5928fbea363297c8d84f7d96a23df27c2cf851f414a269448fa09b5b36b47d04f9d9f0a3e72973d2891f393e7e7c28f9ea0874a247cf5295a52a410a714d295155d3afe75f8aae9e6307ec79d4f4f99ca05c47a74fb39f663cc28add15b1c513be677c92e6a1e7456c8794f398c823ce289ecef922793ab6756873ea30346043a952b5a56a1d4a9c0d381253d42ee85d87489d672f2c759515b9ca2456a8b0c98b22c243749674de38bb637a2780cf01180941be534906f0e95469e70491a6a0df41bc7984e519ca22ffa7f9cff3196d37666ec8752a45b48b4903530f95c245d284ecab91b7240ea879d0f320d6) (q (ReplayFast.packedGroup 6 0x15f473c91d503f64b0c3a792a7092e44243e6849709ce1cac329849f26ea1d1403d84e70402332c96b874b19b63904930850d241d4dd63a18d530a124c02884c8c71ca240c490391891e6e254498f930120fe1d24845850d229a0bec8848fed005a4c1c8dc874b1982384c9ba52a7a6b24c1459090811c5e44344c584e70e5634dc7c18fa926da26843a28dc71f12272c8018f910ca638b438c8ab90af24d6c2be8e7923aa2b843a792a70e8625447e59031240e462479b88c725d6332c598874b14d23f5468c902914aa388279bc98b116e3f2c81892071eee3cdc9c08cf49e6f262c45b8f77270248d47e59031240e15e42be8ae11e6e3e7453590b725a2313485c8aa31f4a4dc48ee53058e9e1cac7524edba34242047179359221a262c3a78097118e326c7d4936d13421d146e38f891396400c7c88ae109ce3a7c7f486530e564d6c95a8edb0e321c5c55c930518d231c42ad918f254e34dc8c288b70e121d0c4a88b21267e475473c91891eee4e0491a91b11e6e3e745358bfb217231349298fa5207619fc3388c7ea60b1d3c329872b013a4c143a7809b013a1cac3298ec117f6498465f919119654c163a59261197e341a7cecf77270248d47ea8e412052295428485111f3a396494a896512763e9484b8cfb26093cde3a58a691e6e2f947ea902925a23e9484b8a551d7d3b06329874f0e564d7c65f8d0697f742047179359221a262c3a78097118e326c7d4936d13421d146e38f891396400c7c8933b14d6194c39592fb1db61c6455c9075013602742738e9f0e92295461d8e8f262a48646fd8bfb1c461e541f7912b1546343c6d692b725ea3b048608d41139642047179359221a262c3a78097118e326c7d4936d2006295490c83ef1546343c76d871915721c5c329872b256a2b842738e9f1fd21d146e389a10152029445b926311ba394459090311f4a481c8388e49259245d4560923b212e2cc499e867f20312fee61d8dfb22f2464465952b799ca161c95b87429c432a8c86e4edba6b21e2474f90811c5e44343a284e70e56194c76d927f2496156c2ac8e63260e4d7c3a5874918764bec98a8e2117f637ec03b8dff03f207cc97a80ad22b2339480083fb25bd4c563a5908925ba4c52840c73f2102025c3a750818e7e4d64886872b0ca642048da8dcb0b9617243a78d8f1c5a41d46d992d51d6536ce9ac872b09ce44343a289a12102194c6cc8ec91642272c75192f91192326c4c58fa926da400c6e591b50b9617246c7874f0e9238b438c8db30e56172c2e48d8f26b24be48d0922b2116453439f910d0e8a139c2ec936b17d6315c6fd874322f2341c0248c291aea14246a94db39b6639bc5348d1915462ae45708a5526d2461c6e3894f265239148189207245a41c49698dad1f4e45d47be8c4b259622dc9324db38ca63a8c52a8a6924321cfc9ac8e2d0e323464551874f062a2ae438b8ae126d2461c97c8dc713161b044e58db31a22418c6e180e119ca253c6a08e4b1aea3f048228d0923b246bc7d64dcb8e7e1d2c18e89cb26b21cac32984e721023a8c97c910d1192326c4c58fa926da400c52a8a6b243246d48a68d9921161d2c9b587491d1e4da48c387451b8e1b047648b210e7e268489a8dfb1b964d64329872b210246d48a68d992116139c751874b26d64be48868745226a37ec39f8e6f009a01243a18d510e961cfc0248e1323221d3a6a8c74500f63c0483a874f2342341c93f91789b9736cc6e580df01ca35440718d4117a62ae462b8cdf0e864ca467282052062481c838915d2086344c9258e2d1aea1c5c38a85790a124c0c7a4903b235e3e9c987923a9a271cac32984e71d4629549ac874926d2461c535907124321d2c747915d20864be45e98ab90212366436091b5229a3b24590935b221a1d147318d1307da0fac5f68aa31c923a4c862837d188a4b247d38b311ade3c54560923b19f2336c8cd8d970d124cf46cf4dcb8e56194c27390811d461d243a58e8f14d629549ac936913964be488688c91936262c7d4936d2006461c3a28dc71b321b0484591b5229a1cfc4d08db31b963b8c61880e501c60a345e98ab918ae337c11582290e864ca46728205166240c49038bed1cc6492c7098e2d1aea450c38b87150af22a8c9818ae121b92f4e9ac910d0e8a1cac32987190c0e374493f8e62a1034d6488687450dba1b7c3a58da50e854dd661d908923424dd263fd17516622d0c91d4c7b98f631fc8404bd597aa2f4c92d931f056a042c18881f52412137c5ea8bd324b64c7c18893211fee042c0fa83a5228e00c474e815917ce2fcc0ce9051228241e46ee8cf9045232cc65f8d8d2496154493e874519b6375c5f54d8d9b1a4ddc5f5874d0e5641548765209874a00c490490eb0452403a8a8c7530ca633247164c5589de31525edcbd317b5464e5608dab23263eca600c06d1802031297ed21525f93a2e3a4874b1d1e29ac52a87451b8e481c83892c913163dcc9668e531d1645426bec741006235f283fc65320fd478627a84e124b930b63a0813f26ad3d966d58e8b1ec946b68d68c2d1cde37741db8f0103ba078c8f082d722753fce7f98740a6af1d040fa93569c6b478474a5077a0ee253c4e58f7b1c6930c66188db2a27b1d2417d913c9d671d147598d06a637363c3a94d5da0ea357493f5179834245e268dcfb91a35) (ReplayFast.packedGroup 6 0x4dec1aa9022a1c7438c0fd81f518324bd485e8e2926b2194c7c3910d0e8a42043a782fb23e20e8c1268e9f1b8a1d2c77c87430b0e1b7c66984e70e5634dc9a7924b228a4294731839907360fac93b8d07005a4a1487090c31cde43146138d7e9c534dec9258cc1227a48d47298e291f3645d4670910f0e3249fc8bc82b500ee4294659839b05a24a147378c04a21f2b843a7874526b22ae41888077216e2b045518dab1f6e3eec7df910f16423e8494d8b311a063012871d2450346068415890e29c0f0efc1158e0724e937163a185870dbe194c3959359256a139c6e2926708e214b47e686b10a1240d485e86350b623d9c86f92bb0bd13f363a1872b1d1a17242ad90ec9d3f4d64840910d0e8a139c395916524461d2c36e8e9f12a23f3439f858708e231ec2e585c91b1e3cec85e4c7b9d3e25449ac90810ca644343a292231f9a1cfc2c391650e961b742388c7b09ce1cac77686b11e7e4d648408653221a1d149118fcd0e7e45943a5874f049a0e8c39592b523e2139c31a91eb1a6e4bb46834f3fa1be3cfc79690bd0b5e143464b8fed23713cee8768d61099614042944e9fa10245943a593590ca644343a292230e9e09341d1872b23e23a7c79d92ed25793cee8b28a6914aa272c7c3910d131633b49b6900324324da48c3874b0e8a488c3a7824d05f60e8c5708dc7256a26842738f3b1c3e46147ee857d0af22ae459088b71d6640a415a8fcd05564cfc551903d1f0a39247d29175265a42ec807902725014cb655188c714d224ec9969235251e312c7db8fbf1f762b3456790692546189c88392b923953a7e4e593590ca63e1c886898b19da4db4801908122ca29a43a2922314aa1d3c12682fb0746334c570872b256a47c44d084e71d3e493484091650e961d3c12683a325da4d64886874524464af2926ce1f230a2ae459090a7249a0e6c7e6873f0f9a34dc60c88b705564a0499f8aa3244a40f46684fcd9f9a4af2912caa314aa4da48868ced26da400c8c391650e9615f42bc902914d248643a28dc713423f2c818920720e245747c28fa50dba139c39f8497244a1a7c7049041265a48d49478c4b1f6e3efc7dd8acd159e41a4896933d1be239e478d862b0212044c6f085f71e8639c45ec5225918e1cfc3a5857d0af240a45348a55221a33b49b6900324321d146e389a11f9640c4903907122ba1b742738eed0d6239e491285090a2240ec7bb8965127645d47b9906f1eea395c7175281a50200dc95851f1a102139c9ac910d0e56194c38b86db1c5a156c2ac91f123424204395865326b21c5c716855b0ab245943a18ecd0e9209142c492170a9e492c66a910d0e8a139c93f8e630e9e3684669913d05f636746f18e0b00da1cfc66d9049058e44826d0c72b0ca64d6438b8e2d0ab6156484091650e863b3452a87491396153c886898b129e1d146e389a109ce16245ff9031240e29ac838924b24fe398c12292171b423ac466a874f15c2334c89e82fb1c1641a49148bdb1bfe45e449d92f51d863dec9b08f730736394c71492c30e56194c9ac87171c5a156c2ac908122ca1d0c76687491d1e29544e5854f221a262c4a78ced26da400c3a28dc71342139c5ff9031240e391c838915d1f3645d49b49187208638445908fa5048a1b6c8cf936b249649fc731903f242e3ac476e84a1157222dc4638f751c5d4b0e39f8d651a0d47c63a5911b1c121d248f891a10a9e1c5c329927f0e921d2c66a87450e9e334c17d824d1c1645e497692bd9a0e1d3a976c749197600b46c792ed25794a5e7db92969c5f2b046d58fbea1034d64886874509ce1cac32990811c5e1d3c961872b0ca64d648d092b4a5874b0c2c687171b3a1b6c8a88e2d0e963a8c6cc8ec3249630ec84481fb25ee468493f52c395c21d3c9ac910d0e8a42047178dc71316194c39584e726b626844e592c32496156c6648559260e4d7c3a58a6b0e92295497d8c3b1d1e346467982fb262a46845518ccb118e326c7d4936d2006333439592c30ab6194c2ac935f0e92139c983874b1d1e34645518a6b14aa272c8408e2f26b244344c5924b19921d3c61d93151996231c64d8fa926da400c90c8d0f19e63fa457087451b8e4d6c4d08eb10b0e4c046c38ec30d82144459088b7244a39e449d8f712012487469f8d2f20e23e9491a8e8b2592394c68d8f7c999b1d0c4a88bd72062481c6668ec319ca4adc8098e3305a242345988ab921b933363a281fb23d6491497b8ccd00da0fb41f5927f196e37f40fe820322fe3faa68dcf9b1a35332e8408e2f26b244343a28dfb23421d3c273872b19961d0c2c3930120fe1b7c761850903f6375c9a092f719b6357489052c3a1024d6488687450e56194c9618edb1e0e231c03d8eff09ce1cac69b874f26021b7c73a8d910a12143424b84a1093e480c7f68ccb1ec13bfe3a182011dfd3c1e76d8f0726b24c1459090811c5e44344c584e70e5634dc45b8f831f524db44d087451b8e3e244e590031f22194c7168719157215e49ad857d1cf247545708e512062481c8c48f3712a24c7c9808e750e9229542868511092e391c7f6893b260e34bc3a58a6b1ee63a3c68c90b920e231347298aa31f4a4b247dc90969db74d6476d930516424204717910d1316139c3958d37116e3e0c7d4936d13421d146e38f891396400c7c886531c5a1c6455c857926b6)))) (q (q (ReplayFast.packedGroup 6 0x402a6abd0d326b21d448bb8749190e32243a1874f0e8e161c6c581fb1d6232ec9198d0699871d243a18c9f19724a643a08cc31aae4cbc7ef4ca5994a33cc9418eb11c7638f46578cab1b3e47ac8158cb1202a48da919d2331a9e35a489b50d38e8e434c73f4c8f8a061d0273fcc6b18da31a4988874f056a39fc9be90149cff1d448bb8e11234236c280ac7490e82405473f4c798e9618dc2da8c7908ca117c6478d791e6a1b648434c8f991e18cc6f04da39d2a368c9484f77929e1d0c7bb915aa2cf459c69e4dcd92a230846e64bff92a230844c58ceca2cf4d648b34f638ea6156c7b1537da3e21d4a5e9cbd30ea52f565ea87529de73bcc3a95333a6661d4a67bccf70ea53fd67fa8752a4831c6c3a9518da31a1d4a973d2e70ea53a1698f8752a40348043a94e4f9c9e1d4a856d0ad0ea54c469888752a28b4c1c3a951c7a38e1d4a6cecd9d0ea54a2e94587529fdb3fb43a95117a22e1d4a8ded1bd0ea536a66d48752a1cf439c3a95055a0aa1d4a805d00b0ea5367e6cf87529b17362c3a94cf38e2a1d4a758c7f50ea54b663838752a267182c3a950a38c1a1d4a815c7090ea54a0e38b8752a6b7156c3a94e398c121d4a708c6430ea54ad63248752982b1c9c3a94c3b8fc61d4a73bc5590ea5420632990811cee4c7c3a0908b187607d40858037245237ec65b8c151e1544463a9855b0c1644428c7cc6b18e646848c7502398761d2412683a326d60bec97c874103ea408c80a806b034649128f8d3590e5647c43a892b52342384295ad2b50ab2156c925935923e21d44329870b24661af471c910d0e8a139c39590750dea1c5c38a935b256a1bd483a9359221a1d142a78dc7131615642ad924b23e21d448fa8ab90d7a1c2c71c8b1f1342139c395865313964a0c660902b2146167c3a58a6b2266459433b86790ce219d43a1894f0e9e2b8496c90551d6233b43a48a5519e64db474790032432451474284df0b0e4d64287850524824df43048db09d0b3a145ff893b26f637c481890771ef648d485c9071252a3e9485b8c75154645d49668deea28b1d3c17d874b06221d1415a873f17d6025c99a807b228a3fe4206839b235a35946fd8cb71e1e32ca941d2b50dea41d42ac855b24964d648f887510d7a1c2c886874509ce1cac329918f25061d2c8b287430e9e1b7c9908ecd1b060c443a48c8505f63c049ac872b0ca647c43a8870b256a1bd48c787430dbe360c64286bd09ce490492492030cee4aba780c73f17d6025c99a807b228a103478091ad1bf54d6e9ad8e6d1d9249bc6c392dd26be33243a58671229a1d0c3a4912f0e9e369498993231d7a167c7a987971bf6463c2be8f03190a421c67352b5a6b247c43a8872b234246128f8d1a123e242049ac910d13421d14273872b0ca6272c95a8f871316371c7c4874f15c2334c85e874f2102139c39582fb049a3aac88d8f7f0e96459482387430e7e4ba42c385c50b8e363c9a190a69d571d3c840824d26b20bec3298f8719a644343a28eab0e7e025c67f8e9f0e3247d493f92ed0666040c8bc8f1903c2382c954831b1ed63aea976d35919fe1d3c840824d07463a7c6ec92ed257942f63a48a5322363dfc69a874b14d6459412c8743129e3ac49748ced0b8a171c9b6918f1b1e400c711870b1c3e461c90c8b2115724ddc18882b115464a5c3c490bd0e7e232403d8e6117ae319c8189207252639246d691751f4e3b9c6728db51d2e02c405a8e13224e341a773c9cb0e8a371c4c589a111922f5c818920720e23b9c39593591aea22dc2bc92651e36366c7b99371251e46aa85ec7430dbe139c3958587217a43b46b084cb0a02375a94bd0471cba1cfc2c39342a35746ac94b4e9f99fe1d3c9ac8eab0e7e025c840824d05f60e8c669910d0e8a1cac853807b062a103c1cc839b18ce3a7c08492771a0e00b487092ed230a48ac78b8381188e46ca74fd359221a194c7c3874f05f63a7c3a186df1d561cfc04b9081049a0c543a28cd3214e103c7058d190e8a1cfc03d84e700da037c8b18dc32216452c1638e6f19ca35d49258f009a332ae452a93691396262c4a78ced26da400c8c38d191546371c4d088c917ae40c49038df71b5a0e6c1cc82b1056a33fc1d18ae10e564ad48f8923f268e48d472c936f1f3645d46708e0505621cfc18a80971aca44f46838e1323be370c8d28f289c0b29a46259083251e3edc70290d5197e45e47948cf12456336c590855b1b2e3efc8d39035267a3eea93bc1a124ed4356158873f062a43546834e058342384c86ad0d51c0946966728cdb1cde05b48d24cff8e9e4d64755873f012e3a7c3a186df2102093417d910d0e8a139c3a5904706320e641cd8d650562341c70992771e5233fc89e4eab94aa4d649b489cb0ca63e1c886898b1d3e253c676936d2006461c3a186df0e9e420412682fb07462b843a28dc723e22684273872b1d56161c7f38bff1be240c49038e471b8a1d2c5358e8f26d630ec77c907122ba3e7c87193590e9e1d2c61d8db71d1e1d0c12682fb15c244343a286531f0e371c4c589a10e5601b4037913d15462f4c9648ab9213a2b048ba8dab19c234a43a7935905f644343a2872b249606849a281b1230a47a45908399218e47ec8364d299cc649fc83a8d2916620ca47034d299a52444c9678fa11a7a3eec8b38fb71eda394c83292351642) (q (ReplayFast.packedGroup 6 0x41d492592db0e8e3dec8d0918c9ef7253c7bd92db17fa1d149b590750e8e4df474287490e8200dc98584ef0dbe46f497c875102163c2c92e894f0342068c925916f131642bc8a6893d1396385c2e492e10e9e2b8474482131c26409c5ef8c0d0e7e232483091e726e6350c67290d5220e3dcc66381991ea217645fe936b20ea1d1c74292f91396262c8a492db26fa1d048b7930b215e45343a88fd715462c8452a874926d224f487b8fa926da400c8c3924b1c5a356c55c8a69243241cc9698dad18963e9a7bdcbfd0e8a4dac83a87471d0a29543a4936913964be44c592db26fa24f487b8fa926da400c8c3924b22de4c2c7168d5b15721d04857914d0ea23f5c5518a6b24321d2c7478d0f1b5a2c846e389a115c23e947bd921d240e4b346a38f7c9f4f3e9c7be4c0d8e8e13bc2c38c0d21d94dae96d874726fa07d43a05075a2de2ff43a286df25b61d1c277937d26163a143a090af0e924be48de8037229a41d43a38e850e924c2c96d937d0e8200dc27786df237a4dac656874f206e341a9b5c7471d0a4be48b7930b215e45343a492db26fa1d0401b84ef0dbe46f45fe874526d6161c3a782fb1d123bd41478dbb24b64b6c3a3930b09de3a143a486df26fa1d048de916f215e453497c936b0e9e3ed45fe8745006e0bec7448ef5051e36ec1608aa315c2253c7478dc7131629549b4893d134245dc8fa91111d1a29ac7cc929b118e4dcc6968d43206248649038c6320e22c7c8ae904321423e948ba913913964b3292dce230ea22c84914810b24b6415c7858199231e4d0487350758e9631ac70b85c91d123bd498d8e2d20ea3f6c74c930b1d4a1d3a74cc751245249740858f0b1d32307c6ed8199224238c439f4fdb9d0a1d2496d937d0e8200dc98584ef0dbe46f48728fdb0ea235a47f692e6a6d71d1c39f929b0e8e3a143a492f922de4c2c857914d09de1b7c96d937d0e8246f45fe87450ea248a49b5874f24b642048f29075234249fa840d0810ea54a6e96d8e8522de4c2c857914d0e924df43a0803709de1b7c8de8bfd0e8a1d3c17d91a11d4a3a2494d92bf05f6090c277809724961d1403d87530a9e1f8c99a90b705621d34840926923e24a1c3a887412116390c79081f51dea345c8f3828f1c9a304c60b841918a608146e45057a5b61d1c9be8e850e921d0401b930b09de1b7c8de92f902163c2c82b8aa322de42bc8a6936b17fa1d149148ef5246237946a08e2307d60fb493f907515c21d3c3a9865323e21d040fa80371e16463c98f8c6918e2395298fc75323e243943a1931f14aa4da44e5894f127a43dc88689a125f2262c98c9003230e1d040fa91e10ca6460455c8dfb1d1e4c1c53592191a1e40048d0912aa0031d4c8f88741006e0bec1218743263e400497c910d245232dc6ed8199032e448477e90f91aa6431439f8e6f08c6316462d90331d9e4d9c5984f7da2ea3df25fed2db216644343a34c1d983a2ff282ccdad20b24022829c94f0e864b8c829923499531d040828ca8a4b31d3c159874724b235b43a2909b25b61d4487287490e8e1d3c3a0925926b6492c7af8e77242a33dc6805259a4b22a8c3a087510e8e4c2c96d8c2121ca294c4c5893d21ee3ea469d89cb1a6a07d4590906b208a1d149b68f592006461c75184ef18aa254469c91491bee387c822909b0e89387e70f8ab925d64a946d6903b22de231c7d38e2d1a863dcc9448ac115c2425a751c75121ca41143a2874725b61d24751909b8e821d4409d909b0e9e43bc6834ea3a61645bc751867f1c59387e98591711c3d41163a3910d25b5496696d87410ea21d1c610806f03ea4964886874498ef1d0409d93569c631d0c23885871aa534163a18d051c6231dc8224fcb929e3f2a7d5cfab222636a48b38b2120f545263a289a12291493e8189206a2d7422c35d916aa5b71d34155874ea40f272c9034d1f984235f43a0810b23822a8c72d8cb31c26383c877922921064a945988d412592347c91d4ec58e920a3c0228ef51d8a4b6a8a7c74103ea04140c1914f249e4cca89bc74103ea03fc89b514583c206ea869d0d305561d327e8d37d07363f42635cc6918d613cc8a250d38e8e434c6628cbb18da31a4635874926b24c4417d82b51a0e4df43a0813f1fa1317e62f8c5d18cd459e8b39359259d307e0a58149183e3a62966d2f925994ab698592ad0ea531562738c549efb4d647be4ca18e8e32843a950f3a1e63dda6b3c32f1ace1d4a5facbf51945474e8e98ca2a1a74be43a186e908d631b46348c6b21a6465c7048c8123c61d143a384992492407c988874f240619ec67581a51d4e422c285874103ea356407f90c12485356665d8d58a32f1d1c8cb90d30e921d0c374846b18da31a463584991a56161c2769249203e4c346a9867b0cee323465c8d4d074e323c8fb4d4d9a9a09343a74d4d9a9a0bec3a74d4d99d61d1483a874919763bd46a6874f0566341c6c581a1180e07ec2839136a32f1d0c3748cbb232e1d3c3a28c890342341a644d0d319121d3c9ac87470e861ba48cb82b50b0e4c349a08c871b1632940fd92490d06336c83a846b1ffe3cbc86990750e861ba48cb874f26b21d1c9248cdb1ffe1d246438c890b0e362c0fd8745056a3ac417d846b1976175c7638f0323223be4659875122ee48cc64f87411d3a3f42797cf2f0c6a330c6ab90150afa) (ReplayFast.packedGroup 6 0x2b046f98fb323da29ac7ab8cfa98bf4be49bf874f24ca042c6e683a519a61cfc8dd82590632025c5f58c5700f60ad43a18c5f0dbe13bc784874f26fe042c66981f52376096404b839307820edc9068d07034236fa784d19124523c24158874e9e134d8c8078e0d24fa3c2465b8cdb044a35ac3a7937f0e7e025c62b87430632312498e82871e9e342a6b5cd6b1e4e103c3ae5191a6fe1d3c8c88e129e4f1d3c18c82f505ae3c9a8cec74f0e920bec04b8741191607d48ce8037020a479c65b4ccf999e4dfa71ace3526fd3b7e9bf875118421d0476f8c769ad74dfc1fa8d6aa6971d2c1db934aa5b74b6c3a34c3f8e8207d41d28c3ea6ff1d3c9bf8745221a1d1a94fc98b116e1cfc84a88c9253e4b8c3a14bc997922f2c5e6937d1c6d38367098e0d00d64aac6594f57a542295291ecdab1be54df6902937c983748143a482450e8207d401b8e9d183648f2872d20521c93cae9028f2aa2fb48148be52dba40a4b6a6e6d2051b99444690291109ab748146ad4fd1a40a3f42932d20526f9445e9029116a6174814985516fa40a45ba7d5d2051f5536a69028da897ab48145ea4ef3a40a3bca768d2051da13fd69028ff4994348146505241a40a49027dfd2051f7d37ce9028df2a55b481495651f5a40a47d2886d205221932469028c90a4bf481492f4fcfa40a3f3a6ced2051b3936c69028db09bd748146f550e7a40a439a82ad20520a946169029184a637481498d50a3a40a428a9add20526b545c690291709c23481470852b5a40a4ad28bbd20522ed3b869028ee09877481461d4e779cee4816159874e9ffb262c3a289a11b8e493a637c4cb18de3ff49024d2f8e7e42544648d2f24ca3d5c49e52e3a5c631f482952e3916e23244a792e322c23a0a6f4c7411bd2491c09d8f0ca26b44d46fd50e5a1ca1d24035806d00de47d43a891711ab6373432c833306623abc6d88e371e6632ec81592d922ca1d2c3a791171f92409c847931b1c5a43ec60a86dd1ace3b648ff80b71cb93b666e691650e9616d43a491f522e2356c39f8ed918421d345e987509db33b6463c8e80a1cb47d43a8937d21c93cae6ad917123ea1d448b7927ea2fb45c46ad917d23ea1d443a091bf00d62ff41d2810b1e5607d48a29353210a30ac8074edf80da46fa96dd2db26164ad48bb8ede9b9b37343a48bfd0e864b6c886937d26161d14872875122ee42b461192db17fa1d0c6e6874926fa43943a89177261644443a0803722de1b7470484f71cee4ccc67e8e2d238e409464e50ad8e9642b48d0912aa15b42b4611914d25b62ff43a18dcd0e924df4872875122ee4c2c8888741006e44348b7874f05f64c4c36e8e09229e13dc6a491bd1de94c4e188874905f60ad43a0803703ea4c4c6548d49181232dc77a8ef70452422c8128e5b1f1532a63a08ca92026396c0b38169245d42b696d8bfd0e8637343a4937d21ca1d448bb930b22de46847684c23a5b62ff43a18dcd0e924df4872875122ee4c2c8888741006e07d48b78c23215a1d2c3a782fb2626090c7628cb71da238e467186a51cfa3c848128e8f24f23b5a747cbfd25b64df469c910d0e8630844c590ad0e9637343a490e50ea247d43a2874f04864c2c8b78c2326260bec3a080371d8a32dc4e59149254a3a3c5708a6b157229549b489a120622ffc9b68dc71a8a461c77991b71c5a4344598931721b942b696d930b17fa1d0c6e6874926fa43943a89111215a38e47a24c2397fa1d0c87287510e8207d46548105027a308c73e4dcd97fa1d0c610898b1b9a2ffc96d936b18e631c46368cc10caa44942e28ab9216644349be930b222e439c3a289a126da1d0469c92fd0e9629ac9458dc721b643bc818810b21ca31546a281a1200a2cc48fc90c114a63e4499d8ae11546420c6108e63067e4bfa841d2a5210643744e59148a1b71d3c81b90daa6d74dac9ac930aa6d74dac634875125b64d648884d7d95724a9481d5111a2ee4442634d2db18d21d149ac910c98ab2ff43a18c551afa39f2634d35917fa1d0c6108dc726d61d3c6348cbd131637345ff92db22de44349be913322224d6c4d0936d0e8234e4872918d1c4640ac7168dd9206207d40858a53164249649099283157235147c98b311546461c8a291bf24021d0c61090e514a61d040fa898b1a7240c49ad8dc70e9e4b6c84586b51afa45ac6a080a9015e3ab424b920715c2391c8f98fad254a39e470785811fc14806900874b14d640dc6d292191ec62b848e48ecb1a1e46447d68cb31cb6384c951912920cd46fe08581f5237e44728a2c06d22894dae5fe87431842262c6e68bff25b6338c9b590751cfa422c35d86c30ea22c8492c87411a7245ac8728d7d166207d408590e90056294c7c98bcf221a42b43a289a114d6371c8e090311546351499d92190e9e2b8490391f320e2410c7d282b51a3e4b6c8868745184245c45e98d5b1da6350484192c92475347e55c90a11a3e2f4468352c9a5923fea93cc671249638b25e7cbfd19c64dac83a8e7d0d861d0c61086bb0ea235f41f28741021645ac015908b179e49e48b4905f187207d460e8c2b256541d690a8cbf0b7e1d2c3a78bfd0e8641d43a090371a0d41d696d90b326f935f684586c31af9463696d931b23194dae98582b30e9d2ff69ac8bfd0e8a4dac83a924b0e8e4c2c7bd8fdb18d636449aa4f7ba6d6))) (q (ReplayFast.packedGroup 6 0x444436e9117255945de9bf917725414dfe3a38dcd25421d1c932874f26fe0ad481b87512446308471b50378e9e40dc6e38f8d0e8e42dc8fa92f925422b849858f2b056a2ae459087510e86253c37184ef19da34846e69265221a45bc75290150e8224f44d0936d14a639ec2df8ccf1f261ac48ed8aa31f321afc8e18fcb20623514621924f213e2b0459892ef1b7242845668acf20d234147d291750c5636748e488c91f56350c4e58f64a5df3e346e390370e9e4a8497c8ae123ea1d1c85b91c316623cac55c8dcd0e863a943a892650e82333c551894f221a268415a90151f96493c84f8ac119da4db48188d45188639ec6908a531f263e649858b2125de3e9481d91751b563efc7dd8fb71e9a3eac95090370e8e49943a8893d0e8244343a18b4116860e1434c9271139645b47b9524fa06e371c92751c3a5424dfc3a3874f0ea249943a082b51b9a470c1588e369e571d1c6e687511e561d0c806874726fe4a8497c8f3922e2356c932916f1ba249fc8be500d8e8e4a849328740a2fb45f48068331066638da795c747254249949bf92f925421d1c3a887411e563b7c87291bea5431d3c155874c9d4b1d3c3a38ea50e9a0ad495087510562499489b8e36a54342dc3a3937f0e9e3a943a6824d05f63ce4277926525421d041d380371dea37ac672858720221cfc5f48e9d233937ae3a790b70e8e3a943a692650e8200dc1d381f5226e13bc79c92a11bd6444437482b505f639dc70491852496384404b90270e7e33042388cb51bd2434c66d92571dd248147274ee99dd205847864e118e8e1d3c85b937f1e720bec752874d09de49943a081f5074e00dc8c2924b049a4a8477a82b5202a37ac7089177214e10341cd8fd1253a3c34662806d27064a64062873f24ce31045fc8c00a30b46848c24e778e8e13bc79c8e7718de46541cd90a69d4b0aac3a74f39a6161d1a6e3cdc726fd40de97c898a9f1b47d453450b78e9647d68fa90b70e9947d68fa874f1f1a1d443a3930b222240dc3a18f391cee3a928fac74f1f1a1d443a391f524ca1d0481b874317fa4ad49858e2709de1d2499782fb074e4ddc3a78f8d0ea21d1c15a92650e8207d43a4803705f640dc3a18bfd26a245dc36f92b521460e6c7e88c8b24da33149398ff4a6ef4ddc8d08c1b252d3e363a3874f206e1d0c5fe8f8d0e82406c667874d179248a415a8eaea4533e343a0901b199e1d349149171206e36449068c3b0e862ff48078e231921403e3a7937f01361d048df80a91842403c84c52298e9e4dfc906901b1f1a1d046c8924b245240dc3a18bfd199e1d345e481f52146161c8558bd5248a4dfc3a7831101361d040fa8cd304b23084112934b201e49f484c80a91d2a47f40e381cb05a63d7416b8e34a48b491465b80a91c1a30fc84c8cc10332357c7c7931aa41b3644855874f26fe406c6c890370e862ff47c68741199e1d349259229241a30ec73b935b1792408c5ea8f390e9e4dfc1888ccf0e9a042c1d290a304b240dc3a1839b072648548178cc120aa383467c8cb71eb63b92855d37f0e9e406c7c687411cee4d6c81b874317fa333c3a690232146445c8558e9d205d48366c8924b1f1a406c81b874317fa1d3c12c920d0e8207d466983a5056a39746998e9d26c6426481683c1016e38d26c8cd9123424c2c9154d91a6164dfc81b874321463e3480d8d910e82333c3a6810b03ea161c5fe9145202e4dfc80d8f8d0e8246fc03581f502164514667874d214640dc3a18bfd21ce1d3c80d8f8d0e8240dc3a18bfd199e1d345e48cbf1a0d439e87391b9230a33046168e36a02f405c650935721ce461280dd01b216e1d3280dc74f2616406a7c6d0b724ca1d3281bd0371f1a1d043a3916526ee1d3281bcdcd0e8d3086158874e9f1b1d1c6e6874f1f1a4ddc3a68747184244448b290371fe636bc8d08fcf1cee3ce2610d30b0e8d40de3a7937f26ee1d347c69177206e1d1c7088c211876468477082b11c263bca610d3770e9a3e34708917723423b426d7c747261636bc610838b200930863a7937f15c24ddc3a68daf1f1a30843a3903723ea2ae415a8d2f163e272c4c58bff22ca34e48749003264e4b6c8a49189127a457c09d8951154641ac0fa8e0f254a4bbc7d2900522f62cc46d88eb5226e231c5298d431bee3dcc6be928922ea2b0491e4db18e9e40dc68350058e9e4dfc81b90051a0d34be9bf874f1b5e40dc9118d069f1b4dfc3a78751244640dc6834daf9b9a1d1a851d0b70e9a428c6d78751216e1d348bb8aa325f222dc7c68d2f0cb236c49208ffd1bbe49943a04daf9b9a34bc1cc874f1b9a34bc199873f1b5e46ec6834daf8e9e1cfc18c80971b9a09646d7874d24ca1d02697cd2f216e1d32697cd2f24ca1d02697c8b71b9a34bc4e5873f212a232462f874f26fe1cfc6e691bb012e454c74391a1057e47440d0925f223d317e5518c5f184243ca62fd2f918be377e3a78ae126fe37343a891f50e7e0c648dd8ddf1662025c62b8743216e2ae458f88b71f1a232464d93491396262c99390e9200646240fa8dc7212a2fac9859265221a13bc8c8893d13424a7c8d891f320b23e9489a874f15c244344d0926526161d0c3a891f515722f749978d7d1b5245d45358df323a6464a89ad135220e01b46778da30e91441e570893d129e1d4465b9107198e349c63a8bf522ea) (q (ReplayFast.packedGroup 1 0x4a8695087431d4a1d2485b87471b524dfa752d2a11d4a1d0a950d2a10e8e45dc9bf874f26164ad493291111fe646847685111a5424dfc3a390b72616) (ReplayFast.packedGroup 0 0x9508dcd0e8d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88004000000000000001000000000000000008800000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88004000000000000001000000000000000008800000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88004000000000000001000000000000000008800000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 83, 87, 156, 218, 231, 235] 0x88004000000000000001000000000000000008800000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 41 ≠ false
    have hv : Q7.OrbitH7.ext p d 41 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
