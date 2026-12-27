import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba1742d84d) (leaf 0x139842))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb5563234)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19623c45883) (leaf 0x148860))) (.fork (.fork (leaf 0xda14426845) (leaf 0xed5d3254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x107607262)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f88e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2102202402803004)) (.fork (leaf 0x16625449883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfbdf03de)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12781e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c4f897)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13583a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023846e8d1)) (.fork (leaf 0xbe16c2781f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x20238460881)) (.fork (leaf 0x15e27c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf4de2258)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3946686d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdbdb035e)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f899) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcd593242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x101dfc260)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x20220438841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c668cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb956b236)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf0dda256)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a472869)) (.fork (leaf 0x1021c434851) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10a60d264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21a433829) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x120890)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe3dc037e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11562326a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021842c821) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11e88c)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea25a)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf21dc2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0x12689c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd159b244)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x103e003fe)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xb155b2b4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xba1542681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11b806)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2444688b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeedd63aa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a4728c9)) (.fork (leaf 0xde19c2782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x10413f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x17626c4581b) (leaf 0x185703604))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10960b264)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ce19c31847) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe37a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c578a7)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11462126a)) (leaf 0x1181d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 28 5 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x10aa13) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc05792f0)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1121ed)) (.fork (leaf 0xfa1d42a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x10e615266)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x102dfe3fa)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14624c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728e3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xc217c2b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023f478881)) (.fork (leaf 0x19e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12c828)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1338b6)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0xf61b435863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x117195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43d875) (leaf 0x1458da))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1288a0)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x116e2626c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xd619c31843) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x6a054)) (.fork (leaf 0x16228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb824c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11161b268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728a9)) (.fork (leaf 0xe21bc3582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x105e04262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x112a23)) (.fork (leaf 0x1922a444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeb5cf252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb355f2bc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11e635270)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 31 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6789f)) (.fork (leaf 0xc21742a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xb6565234)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x1962ac45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xee5d5254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c64869)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd5da4246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1328b4)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10a163) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1a625c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfcdf225c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x144858))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da394568a5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x113e2026a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1be17c2b84f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbf57723a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x85)) (.fork (leaf 0x13e23c4580f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf5de4258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f891) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x10de14266)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21b43582d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xce595242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1025fd3f8)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe75c7250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13783e)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xc217c2d84f) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba56d236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc78881)) (.fork (leaf 0x13e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf1ddc256)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239454869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd95ab248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10ae0e264)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c53867)) (.fork (leaf 0x107169) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xca58d240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x10e195) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c1380)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13683c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc357f23c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12e82c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c6786f)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x107145) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619430)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10616d) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1318b2)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1388c0)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1742a81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8569236)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x149862))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12b8a6)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c436851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4d897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x109e0c264)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x17a2ec568ab)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x114e2226a)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce39471863)) (.fork (leaf 0x1021842e859) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4f01e)) (.fork (leaf 0x19e27c4780f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf7de825a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc678af)) (.fork (leaf 0x103175) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc35863)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x134838)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122894)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x110197) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc738e3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe17c2d857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e460881)) (.fork (leaf 0x19e27c4888f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf3de0258)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61bc3582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x121812)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x150870))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x130830)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x2022043c841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11762744c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe61ac31843) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x106a0b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe05b9370)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c5788f)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x111e1c268)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x123896)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x106605262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13623445883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12a8a4)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb4561234)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11f637270)) (leaf 0x1181dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb5d64234)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x19626c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xeddd4254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10760740c)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x101163) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc658523e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x610a212422843084)) (.fork (leaf 0x16625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfc5f13e0)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x17e2ec4f89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11361f26a)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023846e8a1)) (.fork (leaf 0xbe15c2781f) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11d88a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x5)) (.fork (leaf 0x19e27c4788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf55e3258)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3945686d)) (.fork (leaf 0xea1cc2a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdc5b124a)) (leaf 0x1171bd))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4c821) (leaf 0x2b9))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c53867)) (.fork (leaf 0xe21b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1025fd260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe6dc638a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xc217c2d857) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb9d6c236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf15db256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239464869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd8daa248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10a60d418)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x18620c21803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe45c124e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x115623444)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x10218428821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x1a224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de39c678af)) (.fork (leaf 0xee1cc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0x105145) (leaf 0xdedb624c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110619268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10216d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x131832)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb1d5c2b6)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x138840)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb7d68236)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19a2444688b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x108a0f) (leaf 0x141852))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x124818)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10960b414)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a62cc49883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe35bf24e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1622bc568ab)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x114621440)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021842f85d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc0d7a2f2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x4e01c)) (.fork (leaf 0x15e27c4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf75e725a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x1822844f821) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615428)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x122814)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xea1541a815)) (.fork (leaf 0x10d197) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1035ff260)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846f8dd)) (.fork (leaf 0xbe16c2b84f) (leaf 0x126645274))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e478881)) (.fork (leaf 0x15e27c4888f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12c8a8)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x142854))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12589a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbe15c27847)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61b43582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcbd9031e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19222424809)) (.fork (leaf 0x13e2644b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394668c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11762726c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd619c31823) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x72064)) (.fork (leaf 0x1a228448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe05b924c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11161b434)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c72869)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x123816)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17627c4d893) (leaf 0x154878))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x11e23445883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x11a804)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11ee36270)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xc21742681d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb6d66234)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xee5d53a8)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c54869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xd5da4346)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ce1a433863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x640a813024043084)) (.fork (leaf 0x16626c49883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfcdf23e2)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3945a8a5)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x113e2043e)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 28 4 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbfd782ee)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12d82a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xf21d42a835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x10de14426)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xced96242)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x102dfe260)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe75c738c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xc217c2b84f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2444788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf25dd256)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10ae0e41a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf61bc3686b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x10f195) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf825e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x104a07) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0x128820)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1368bc)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe61ac33863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12e8ac)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x109145) (leaf 0xdf5b736c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd259d338)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea15429845) (leaf 0x105603262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeadce252)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb2d5e2ba)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11de34270)) (leaf 0x3b83f0700dd1b43304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 31 3 (by decide))⟩,(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb8d6a236)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2344580d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf05d9256)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021c436831) (leaf 0x13d673282))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd7da8248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21a433829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2644a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe3dc024e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec578ab)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021842c851) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5602c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf85e925a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x108175) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12681c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1348b8)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbe15c0f817)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x103e00260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb0d5a2b2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11be3026e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846f8a1)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13b846))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbdd742e6)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf45e1258)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f899) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x121892)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1508f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1308b0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220438861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe65c5388)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x117e2826c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe61ac31823) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11f80e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x79072)) (.fork (leaf 0x12e25449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfbdf025c)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e634c59873)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe0dba24c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x111e1c436)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a473869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x106e06262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15623c45883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xecdd2254)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb4d62234)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11fe38270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dde78c8af49eeb3c645794f739e322bc27b8cf2515293dbe7928a929edb3c945484f6b9e4a2a3a7b4cf3114e53cae7958a629ecf3cac5304f2d9e5a2952790cf2d14a53cd65228f351e4228da7b2cf3514653d8e49285c89ec324a42b44f5f924a154a7aec923055d3d6e493805e9eb31b9449d4f57925a027421180fe9eab24c431a89bd0c653d4e495804301b13d461b88ef29e9f17443194f4d926e11f47a5c2cb06413d262d285a712953d1e49d86dd10ee210a7a2c6dd10ee1c2a7a1c10312593d0660f8c211e7f1bdc16689369e7b30047808c029e7706ac4984f39925a03fc6e881049e3b24d41858ddb06253c5e1ad83bb05760eca78ccaed1dfe2bba793cb0b161a3c8e2ee814d12613c7e57d898115f93c6e5938b291e5305bc0bc892f0bda24c2736cb191e0e2c6a797cac101ce2b0a79bcf3715a62b045618f2f1e6e3ccc7928ad31cda2a1454a8aa71e6e2b545588aba9e5f2a644bc8a9a9cdb2b0c5608a7b12e229f279bcf371cda3c9454b8f3315123cbc53c8f2b14d23ca478d8f1f1e463c9c78c8f171b52369c4fc4f179e2e281a78ccf1914293c9e7938a1e9e473c8c5164f1f9e3e28f278dcf1b14993ca67948a5a9cdb3c947998f311e563cb45558aad15322a6c54a8a85150e29ec53e8a7514c629547368f211e3a28d451b8a31144a39bc5114e6d948a28fc52080f31cd93cde5588abe9e6b3cd45108efb14453cd678e8a249cdb16444964f2595163c145464f339e623cbc53b4f319e623ccc7928f211e3a291c5248a41146a28dc5188a251cda288a799cf2d14ad3cc67958a649e5f3cbc7968f2914b13cbe7958a669e5b293c7818a509e57297477e8a5e9e533c6c7928a4a9e373c7c78d8a3a9e3f3c8c78f8a2a9e473c9c7918a1c9e4f3c9c7948da71b4a27da794cf1714093c9e78c8a129e4b3c6c7908a389e373c7c78d8a289e3f3c8c78f8a1a9e473c8c7928da51b4627d2792cf1714053c8e78c8a109e433c6c78e8a269e373c7c78d8a189e3f3c7c7908da31b4227ca790cf1714013c7e78c8a0e9e3b3c6c50b8f1d1e3e367c6ce89ee9e3f3c5c4fe4f1d9e32282a78dcf1b1e3a36846cf89f09e3b3c5c4ff4f1b941a3c664938a089e2f248c4fd4f15801226d40054f13801226cc0054f11801226c40054f0f801226bc0054f0d801226ac0054f0b8012265c0054f09800a256c0034f07800a25640034f05800a255c0034f03800a25540034f018002254c0014eff800225440014efd8002253c0014efb800225340014ef9925224944a34ef7924e248c4a24ef5924a24a44a14ef39246249c4a04ef1801624840044eef8016247c0044eed801624740044eeb8016246c0044ee9801624640044ee78016245c0044ee5801624540044ee39222002a770c90f00153b7e485800a9dbb24240054edb920e002a76cc90100153b5e47f800a9dab23f40054ed391f6002a768c82300153b3e410800a9d9b207c0054ecb903a002a764c81b00153b1e38480069d8b1c1c0034ec38e0a001a760c703000d3afe38080069d7b1bfc0034ebb8dfa001a75cc6fb000d3ade37c80069d6b1b2c0014eb38d92000a758c6c700053abe36280029d5b1b040054eab8d7e002a754c5e5000d3a9e2f180069d4b17840034ea38bbe001a750c5b300053a7e2bc80069d3b15dc0034e9b8aea001a74cc573000d3a5e2b880069d2b15bc0034e938a96000a748c54900053a3e2a380029d1b15140014e8b8a86000a744c54100053a1e29f80029d0b14f40034e838a76001a740c539000d39fe29b80069cfb14d40034e7b8a66001a73cc531000d39de28280029ceb140c0014e738a02000a738c4ff000539be27e80029cdb13ec0014e6b800e13e40024e69800e13dc0024e67800e13d40024e65800e13cc0024e63800e13c40024e61800e13bc0024e5f800613b40004e5d800613ac0004e5b800613a40004e598006139c0004e57800613940004e558006138c0004e53801213840054e518012137c0054e4f801213740054e4d89b60022725c4d90011392626280089c8f130c0044e4589820022721c4bf0011390624880089c7f123c0044e3d891a002271dc433001138e621880089c6f10bc0044e35885a0022719c42b001138c616e80049c5f0b6c0024e2d85b20012715c2d7000938a616a80049c4f0b4c0024e2585a20012711c2cf0009388614e80009c3f0a6c0004e1d8532000270dc2970001386614a80009c2f0a4c0004e15851e0022709c28d0011384614580089c1f057c0024e0d82ba0012705c15b000938260ac80049c0f055c0024e0582aa0012701c153000938060a880049bff053c0024dfd825e00026fdc12d000137e609580009bef04a40004df5824e00026f9c0b1000937c605780049bdf02b40024ded815600126f5c0a9000937a605380049bcf02940024de5814600126f1c0a10009378603a80049bbf01cc0024ddd80e200126edc06f0009376603680049baf01ac0024dd580d200126e9c0670009374603280049b9f018c0024dcd805a00026e5c02b0001372601480009b8f009c0004dc5804a00026e1c023000137060028021000d36fe002801f000d36f6002801d000d36ee002801b000d36e60028019000d36de0028017000d36d60008015000536ce0008013000536c60008011000536be000800f000536b6000800d0005) (ReplayFast.packedGroup 6 0x141a7efc13b1fbe24ba78cc7810efa3bd27a1c92d1e8625bc0844f27877a0ee44a44e6d98ea0d1c63b4f1f8fce1fac49a8fd920fd43d687a8f1f1cda3c9c7bc8b091e323dc47b78f371e623ccc7928ae915ae2bac54c8ab11e5e2a6456b8a6b019a24aa797ca73150e3cbc54d8a9915b22b5c53d8a7d01ca16344964f2f952a2a0c5498aa915763cbc5674f6f9ede2a8c5588ab89ee32ac47b88abb15a23cdc5754f1fa1ca2cca87acb47168a43d459a8f1f166d43d67bc8b051f023e24796d0e516613de67bc8f2d1e562b4487a8f7115793cb65738f2b15962b045618ae515b225f456b4f2ba1ea2ac455c50f99eda2a7a87acf6d1ede2a927b6cf6d21ea43e47958f2d21ee3cd287ccf1b14e143d68708a80a1ef43dc87a892d147e14b452050f7926e43dc87a892d148214ac51f50f79262290402e8a3ea1eb28fc8328a40a1e72fcc7858bf4a1e330b47848c2ea1df30ec8778c3b05da30f2877c93521de30ec17c8c3ca1df24dc3898c3ca1db43b44968cf7084e33d2876ccf5203e33da875d0eb1276353c4508d4ca1d724d4875893b1a9a228c6a750eb925e35342378d4ea1d324ec6b690a51ad53da66c58f131b19439e6c98f151b293dc67b78aa91ee243847998a849edf3dbc8738f1b1ed1439e8708a829e3729ac495808d14d9439659390e5164e3c6c49985f3165143964978b2902e624f2871cbad049e2eba870ca7b013e29f286fcc6f1906321463a8c7718d2269c62f50dd810601e286dc93906b60a941c850d9926206ac70081aea1af3be47828ef6a1ab24fc46d86511191434e49f877f214143462e88630a19f1fcc3f8894aa19b24dc3a487530a3a433477c8763129543363b087671df1432e1aa90c98ebe24d2742c9310c5e3a947428ef8a18f24ec42189dd108943163cd8938a18707844a44ea5926241a4752862ea1830d5c1a68ef6a17712e485d90bfa0ee42f604b8ef6a177050c83c50b9998a331c81787c3127142de49f88c113ca23227a8c36d1ea142d6852893aa1671abc2c950b1926e3e5477b804d1fcd42be1d58e27076142b630e892ea1570ffc49a50a9926e108c853c05306413ca679485f31265429646e84a5127d428e0f281e71de5428646c88271195427e34f8269125d427623184671291426e4b58212a13324bc0b49097925e04e40dc818ea12b08cc09c8214a1273e9c77b803b01c5424625382370421423e0a48222a11b079c03c508b8466079409a8214a11302ec4965065a0ca01644985087887e10f4779508588ca11a44a450838ede1dd477c508192721b843f3877f11b241f274bc92d0b2e3a5c2c9507f9f2a0c3283ec79d127141ee41f893aa0f308cc1155077844608a47019075846a3bda839c69f12561024838c08b01b141be69a887b1a6d41b63e087c51df141ae1078967042541a63158930a0cf2004406894aa0cb016c2978936a0c72eb41208bae9fd31e547f45061926617bc3318686a0bf1c5477a505d806224aa82dcd73097635d2822c47d2089416631989b90c61415e49986ad0cbe1a2a82ac6af0d11414e4c181b0a0a321f4440894aa09f3ff4460504d864a24da819c8112065412e5b18b78a0932eb411c8baea08f203c3f0504585960cb2821c9bb0b394106083892ca07f24cc2f4868ea07b1e8c49c503b8dea22cc7f9503990d2277c43650378bde40d62de85b4a0671aec48950319aba3c3c6af502f998a0f04663502d9a6a34dc44288871df140ae496896d020540a664c8caca04f34047868d02a04735dc8115025926e12141924f119e223602811cf111afd408643a88731295407e40c8425126d3f562f385d71fa9407647588e71295406680c8598a0371e4c80050199372166a80bc8eb0d6a244a80ac6e31275404e43389ed10d5404649b8485064d403e32985b4a01b17a4352863b0c65402e49884851f89402631d863f1295401e3a989bd0ea1401649a873513c21cca788cd7b1e2235f2801c5db10c9400633286631de93ff63c88ffc9fff3a4477a4ffd8f1e3bd27fdc1b512613fe631589cb0c593fde3ac875b12953fd65d6823d175d3fce49b874b13c21d227f8c35907e53fbe37088d9107d3fb62ff860b1ea93fae35786889fd31e4c77a4fe7926e3f944ce83249fcb0ca449b4fe38cbe24fa7f0cf11098d3f7e2e3893a9fbb09644994fdb894224fa7ecc2e505be3bca7ebc931029611fc79d4fad85de3eb27eaceff0cb216ec2da4fd391be230a7e8c14104593f3e49885d70c553f360f182589f970efc1dd8ef69f930ef425883ae9f8f179c7d54fc5835e24c27e1cf15115e23ac4894fc1927e234c4738fbc9f7f1d344ef87509f7b232449f4fbb9256022c12e80dc9f7320cc41a8ef49f6f1d743ab8ef89f6b23bc49f4fb3926a14443ae87369f5f1ecc7d74fb18fd21f8c4a54faf8f6a3be27d6c2e91de53eae2eb88350b693ea64988635139218ba7d3c10d021e3bda7d2c6df1f4721dc4204fa1845a26141144f9f87fe24aa7cec74f126d3e6e1b383631de53e6649584091f2f020406c4f95865e0cd477b4f939b3636aa79ecf3d18193e4679e8c0a9f1f3cf46044f8d9e7a301a7c5cf3d180939b67368b249f1339b45914f879cda2c827c2ce6d163d3e0e7368b1c9e4f3c9c58b4f819e4e2c527bfcf2716253df67938b109ef73c9c5874f199e322be27bccf1915ed)) (q (ReplayFast.packedGroup 6 0x2cfa91bd2371e5a3e247c08f771ef22c1a91bcf85168548d67c28b409f2736147c94f119af23c42874cd6921d144ce6b39132a063352c81852339a9240c27b2cd471ec943b66a28f649e4333cc7904f6799e23d9a813ccef204e43b467d5027a04e341a918ccb3245f327c916cc8f245731e488bcc631e8343bc6264f75983a3dd27becc1b1ef93dfe60c8f7ea1e330547c350ef9f1643bc8788c131e82308a878d0f1186143be8778c3e9e7b2f8c79e4f9197c23e427c7cbdf1f1d43ce5ed8f8c9f1748a47c590f317b2445c5f450f3a1e62fda914cbc3244f2ec4912cb9b24472e1c910cb7721ef2d847b9cb4d1ef7439459c4f8395ba4382872d0eb21ca3e0c7bd8aff15b63dca872d0e5165543ae5628f69953a2aca7b5ca311ed5439e5178f6a9f273e4c8738f691b21439e8738d989f273e4c8758f691b1d43ae8738d96a06340c46ad90eb1aa540c68188d629ecb3d946ac90eb1aa13d968188d609e433c848768cfe9e43409c6854f679ece43b467e4f67a04e342278dcf1b21da33e278dd0271a093dd67ba8f1b1e8230aa78dd0f118713dd68778c469efb3df47ba8f4118513dd68788c369efb43bc6224f7f9efe3df47a08c269efb43c461a4f7fa1de310a7c3cf871efe3d046124f7fa1e230ca7c3d0ef18813cf679e8f87222e2fc27c3d0f317fd3e467c88f87222e2fba7c3d0f317f93e3e7c78f87222e2fb27c3d0f317f53e367c68f87222e2faa7c3d0f317f13e167c28f871eee2c0c7bf4f85a1ca2cba870d0e11f0a3df47ba8b00a1c343945964f6b9ed6438478d8f671e423d9487b521f9e5624aa90ec82d1275486e6aa91051aad4866675840119d1407e80f84271259485e77f8175028a04c2888ccc5198e42e488852159e021c6437886cca24f0fec49c88d9224d484e77e854f0a994346498863921a1442649986af2211484677e80b5013201e2907d1091265426e11981392136425281aceff2069423677e908ca143428449f5079828241e2819cefd01020d7c03c4f159e2a40ca81dd03b126d405e78a9016a41b3cd41434fcd926609747e64f459e123d12905c93f11b620bc4614fab9dfe3eaa7e3ceff1f8d482632181d715b22b5c2d19119023624aa903c3b1133e0eca902c3b512de0eba901c92f031625fc0c652018d763c5445b8817122540ae81590409fab20d47ea5007a00e24da806d00d126147fe3448932a3fb3c1405951fb8c5e24c28fcc635126147de78586c2a3eb18c449851f38c6624c28f8c623125d47be1c48938a3db3c0436651eb908224ea8f4cf090e15479e3a48936a3cb037449551e38d1624ca8f0c6871265477e3cf89389f8720347e151dd9e020a7a7b0c09f1ec1476e3d08938a3b33c3441251d78e7624d28eac73912693efe7df8936a3a71d4c49b51d18e9624da8e7c74d126d473677f8130a3970e1c49c51c9871624e28e3c38d127147161c88938a3873c3421a51c1871e24e28dfcefd00f146f606b892aa377038449551b981b224aa8dbc0db125546d606f892aa3670c2c49a51b19df600ba8d7c309126946b67838160a3573c3c24951a9835a24c28d3c191125d46960c5892ea3473c0c03b51a1830e24ba8cfc18d125d46760c7892ea337118449e51999dfe16d28cbcf0b052146561918936a3270c4c49a5191862224d28c7c30d12694636421893aa317211449d51898c3e24ba8c3c619125d4616310892ea3071ccc49a51818c3624ba8bfc847127545f639a89349e273c4c486517b8e6e24d28bcc32b126d45de1908936a2eb231449f5173919224fa8b8cf15122545be460893ea2db1a34499516b907a24ea8b4c8cb127d459e463893ea2cb230c49f5163820224b28b0c0ff1259457e2cc892ca2bb3bf42a6515b8b3a24b28acc5931259455e2cd892ca2ab165449651538d1e24ca8a8c5971259453e3448932a2631a1449950f99276227c852907a9e57010c02089350a2624ba7bbcf771e562b845718ad915ae2ac4495811515822b1c55a90f91532031454d4f2b9e562b04898892b15622ad487c8a99017a2a6a8a6c9330d0e273c345514b831224ba8a4c2f305f63bca8a3c93f11e2197c85b51458192031c7795143926205d40a28f3aa28324b413f805101fd44fe5ae864116bd3fbe7f7893aa27b0414496513b9df61c4429385069e9f24c431c8f4ea27324c47d48ea50c7a3be289bcddf1ded44d649e89a508c143de87b8a429e573cac56550e9a1d235c2899d0e91add44c67958acc9e373c6c53750e1a1c229fa897c16b02e23d42896c935007a3784186512b813a09fc11151298c5a24c2893c93907fe100c49a91258dc21e8a891cc75066e31da86ecefd06ce4372890cbad0cee2eba88fccc50f6e331a88ec935061638a4186511b9f360fec1f951198c8a077c77c8f091ded445e5f38f3517c944565dc8bbb175a2ebc5d089951731444e63a875f18ed44463de894aa21f0c3c49a510d925603644ba80d6a2171abc34251098b061a12883c6970d0d441624388b5126d3d4e49a831312be0c3a7cfcf9f1256030c7a95103a0ca14b44965101836624c287fc92b01c2257c06e50fd846208aa87dc50d0e693cd679a90fb050a1acc49850fb8d6e24b279ac27b12653cbe2b385929e4b24c42ed90689e673f7c8354f31925e3f7c13381889e6f0f643db89389edf0c9c49b4f719df6) (q (ReplayFast.packedGroup 6 0x160429092f6a76344fc59b4e919d223a348ac53af809241748d853ad912a224c77c4e33880a10344a44e359c6a38cc1d853ab8b0214847b8520585860eec90253a98d9e1ba48f653a795b2045456b53a580a20154496880f126d4e8e36a907aa7430b2c20d83b4a73f15f42c08ef4a73b014c9cdc03323614e668af8e7922b14e5e82e804723614e56450893aa7270b1c8ee4ff99ff224c29c8c6f11de94e3e2d0859f12954d0649a8fb726823be29c6c82722e94d569aa91d6a7170cf477b534781224d1a74ec08124213a6674c8e9d22a94e2631c8ef8a70f18ec8fd538596ba073c5af5383a27e4e065a5922ca6ff32949beccb919993e065588f80a6f73cac8dc4f6b823a465a873d0e71e563daa9bccc7f26ef314c634537596ba19245af5373a3ca375c8dc537196ba07045af536f998a0f44663536d9df63bca9b5cd1d1a554da6496809d22c14d9e5ae864516bd4d965c28b8ca6c7043c496506d998a41b46634e9ba07a3a6c83e53618da647b29afc09323f94d765ae864316bd4d6e607901518214d66674929f19d54d5e2db9198a6ab26dc8ea5353926e407c20f91cf26a314a4496534f95b22b5c9a6c11b02423bda9a5d1991de94d2665e8cd0a68f01ec8df5345981e3d64608534380aa4aea9a0c6dd22f54cfe8d68ef69f67227c7d94f379e6e3bda99ece7b1d06455299dcb8d174140ee294903aa673143477a5337a0f63aa48bf53358a163dc2999d15b1382454273fd17d1cfe475a998c4b9029644aa997c92d019609e48b0532d8e4a1c9c8bf532b8ed61da44a552e192764b449705329927611ac49785c51146462a993c697207d4c9605f80c11de53d667ac82a912714c8e882848523cd4c8636c9214a63f24d4235803f23654c76113898304514c6e77a93071ee14c669609100a62f1a5c2f48690a62b24bc88e92ab23494c4e33292fb25ee4002988c12502462522987c5f902da44c2986d131139a478a985d08d21463bcc6fb820ca61308cc0a092c6a60f17dc2fa8ef4a60b05ac7795303813e02748ac53019276252c810889923194bfe49888ad0c7e47ea97ec6150c22431a742d1e7239e3ae474252fb8be217bc77a52f992623ea431f863b20394bde2868f70a5eb00cc83852f39de6428c97652f1828e4732977c92b017e4ada846c371017e4232976c13702c64732975c235012e089a974cf071f954b9e74c8e9d22bd4b9649d88e50dc247aa971c5ef20694b8649d917f23161b742e18ef8a5bf20a44158ef4a5bb1b548f652c390524b0a96dc26b12914b666ec8ddd23694b5e25a84bb22dd4b560e181c91f954b4e77990a3242d4b4643b88791df1484e2ad9212a59f236c8b252cd9e6a09dc8f152cb925e06f401e9202a59325ac8e052c7845625cc11650539262414c7e252a789464a9c8b252c585d6030495152c38dae4852838c92b04ce41c2960c2730502252295fc6a70d2a47fa95ec2a523b94aee01980c102ce46c295cc2c923b93e6634d892b017e3e6295bc92b04ce01fc8dc52b59e6a09dc89852b38d4e1a4c8f152b1837206f47e552af84be09bc8f152ada342261c8a552ab837206f477b52a98e561cbc83d508d813601fc84652a7a14a24ea952c92f04ce04dc8a552a3806a05ec8d852a18af6457294fc40f0fea24e294ec2fd05fe3bca94dc92b1e564a4c3f391b9011624e294cc82f10623bd294bc82f252b1bbc8f65293a5261fac2058938a5271fbc49a529199a2334c8178cb919363292947c9390fce41f2946c9330bd21a5c8b6528b926617dc2c39130a51324ac8dd8969236d3c6e6888ced1e354a1e6648cdaa50b328465d5283994232d2940cc7b192149fe8778c64a4fb313c63250f1989e31aa879d0f321e149ee5d98bc4a4f32ecc5e55221a1ee2e72914cb8917393e2e5c48ba29ee73dcc5bc50e5a1ca2d527c3cb3b16a93e368728b4ea45b2cec5a75231a45e48c4665522fa45648bc65b522ba45648b4651522ba22e48ac64951179e82445c63e4f41a1de3d0463350efa1de3e347c38f8b182d43be8778c509f1b489c7c6922917b9489e9129227178d489691192251769488e87b9223173d43de87b9221171543de7b990f716f53dce7bd8f7316c93dee8728f7b16a149de06185f701761624885892ca1cb3e0c8728b3ca20f05dc499816902fa441c4974fd99b5e36b477d80531fb200ba86bc3570eca1db41a690d6a233190c0eb9118a4eb24cc2fb86af0afe1a12807c5f510563bfc2eb85bf201d40de77f88310cc640da939c6bd0d4549c635e8558a4df23e42e5526d920a16c2935c9050ad949a64818554a4cf240c3fc526588520ada931c48b08a9498624582b4a1d312f41594f6989ae0a22875c4d508e5438626a82b09f033e0456390e121d62b7a7c1cf811f063da45645031a06243a2919d23321d1497e6998d40a4bb34c46a0525b9a6634fa92ccd311a7d495e68b8d26a4ab345c692525399ca3c82928ccc319ad493e6608cd6a49b330c66a524b99823352924cc99195d491e6388c86a48b31cc643524398e63222920cf7518b53cf65e88f3ca47f2f4c79e523d97562ef291dcba9177948e65d58bbe9ef32e045ca4f7797062e5a87ad0f516e13db687a8b6e9f033e047b68aa09f032a7455b4f939b063e4a7c4cd831b0d48de91b8b589e5b48dc5ab50f5a46e43d45ad4f859f0a) (ReplayFast.packedGroup 6 0x38bc77b54e997422eda7c1c92b15623e0a86fd0df278d3fd601c81bd0325418e8318ff512914d7e7d3935ea0eb08cc83a54e7925600fc13391bca5eb24ac1fd892b01824bd2a72c93b0b8241eaa71c7890f1a3bd2a70c0352365537e4998ef52002161489854dd926e0b8c7a654db926e3dbc4cd904ca9b3252479384a7238d406680c892ca9af23bc85052b988724ae2a6ac2a50629534e2f5913aa11f12e484754d1826e064aa67c26d04ba50a6a148932a21f24d48878999231d533622d84571f89532e6ed8ddf237953260ec81dd1291531e05a80b71de553162038948a25b44748968ef6a98733846968f672983508469054bf813a4052a5ec92f02d65242a5dc69911363c4aa5cc08b210152ae46c94aaa96f26648e354b58b0e161477a528f8116527494754b3a2c225d48b152f182ea4bc2a4cc9330b0e5262a58cfdf22d540561d8899b075d3d667ac9015126952be49c91c512d24722a56c657291d52ae49c84090116471aa4cce591caa52644995497a92e24eaa54cf3f0596529e43789c910d1529604e83b0a01724dc498804f090a41346f0900aa947013481554a1927623644139496a93f0274496549d811a24aaa48c92f08d65242a2ed45d1265526e8268fe5220a3cfc43254998d2e4bec8f05497a3d627148bf54958cbe23c446654939e060f2c77b5491807e452a83fc93505c641faa47c135046641aaa46c04d2081522e2f4892ea91300ec9ea548780963bdaa42c9390dae236481e54838de647b2a40c8db119951fe495811d04c646f2a3ec82f28e951ee115896d044d51e609b8267041951de49a8409263d51d638a92dca8e724ac01d8409236951c6794919aa8df24cc32b8697229951b6136820ca8c33cd43559460a8d71a7c8de803b125551a671b8e3d1291519e2f49428a8cb00ec77b53a392763bd494c93a2a8c7162c96c5459a8b224caa30c09d0445517e6fa9216a8bb1aac945545b904e23bc46653638b064d8c49554598d564a32a2bcfdf233d515634b869b23493ffe2c38fe8a89f513c79c90af1ded3ad673a8eb51ffd514e62f893718fe32048898c4b24f93b0e8eb8e7f1d863be2a28c8f122dd513e496810d012a44f2a26d1b91bd646da9c3c9310d524e1aa25cb5d16be075c0ef8ef6a893108c86dc09d07554b261ad82a52592436aa23c8db127551168a58e052349510e4969151137e455aa20c20d1c0e0842a1fc935054e464aa1ec52922a150ee0888113129150e609a813f239950de1ad82c9257950d67188ef6a62f1abc98b5033813640ca881c05d220624da7c1cf811f064e9c56054338afe17c4a18c52325ed4e4649b893111663f3c9c88ff2a85f24ec36a90f8a35f24d48d789a1232150b649c91cb135247baa15c4a323dd50a62c18feaa84f3c1c77c4f1b934a3fc2929d29925b93e169ad8b4b126224bc59b93711f0a2d4c5b35219a432494a9acd35924323c6a813d219204d48d69ad9234a1e74d1487950efa6b64d1487390ef18d53dfe9a28f7ea44b4d6c873922517953df69a28f7ca4834d149204f2da6b63cb2a12d35b1f094396873935b21c948de9ad9236a457439c9a2935b245632d27a0d35b268a439c7a0527fa1ce4d6c9a2927ea4434d6c8739220a4474d6c8739222a45f439c9a2935b245d445e873935b268a445c6484f8da1ce4d6c7c65227a6b6439c9135233a1ce4d6c9128bc49ee74d6c8738f729ef74d6c8738f7a9f074d6c8738f829f034d6c8738f80a1ef4d6c87390f717453de67b68f789eef3db47bb521ba43648ca818d21b20613d9690d8f64a1db486c8765257a6b2495a92ad35924a93d9e90c8f669e4348646738f20a8474d646895421a6b23452a0fc92b021e00e48dd541d829247327e6c93304f23f32a0dcef31ea20b241d55419a29637648ce510ba21624caa0bc92b07fe4dca7eec93312f63f72a0ac9391dea502c369907ca82741245dc54119df24b44375886aa81f4f7c8e18948a81b46d44ae91e4a6c31bc49b051dba3be27648ed540b8f0a1e1c77a540988fe051c79d540791e24e3646c938ca80b24b405d913ca8074fe4a00ce2b1ded42b649791f1138a42b28d4d1a913163fea86bcc7521ae31da9ffc92b07fe4ff601a91b8a7f724dc29488b323cd4fe61e283cd12914fde49a8335007646429fac93f0cbe23cc8b7537f92723274817937ea7e712e40a58224a7e34b444139038a7df3f7c2e28214a0af24cc32f893320ae1ab44e68684a7db209c968918aa7d74a649dd8ef4a7d341bc69d53e78dbe3be29d6cd35275a34da9f2d0e726b63dec8258f73227e2d2a9f1d3df231d4f8613391b8a7bf0cc41998948a7bb1c6c9edc8070fc14f667ca82c122f14f5e045808d20f94f5649591b712ce46d29e9c5150a123dc29e8c93d08d605a48cd53cf810a08d410a53cd925600fc2049070a797052c88053c99266453c8b6857f20014f1e6308937190632149e2d12318d231246294ff187f63fc29e1cc7f1902448c624927ca7833c448999023276d4efe38687111de94ef620d8359075543d6779813704294ed6045892aa77724ec46c86d720f53db69ad8f6d27762d249dc93b521e94eee79690f4a7734dc459a53599a1a4874687535b95f63f7c57e521ba43624f2873d0e712554d169a2935b12694866495921926b224d29dbcd891f254ed67c29236a767)))) (q (q (ReplayFast.packedGroup 6 0x274b03560f9f1e2edc5e4554b98ea552c63b560d86b63bcab05ce0b1ded58266fd8222ac0f0eac4d483acac07580c8b756059f9648141d880951ded3f760f18fdca04f48dc813935b268a439c9188cde9f1f48dc7c750f3a46e43ca7c8d2371f2148fe91b923e9e7b48dc79e4f41a46e3d0293fd23724fd445e91b9116ac07274c8b4560192723bdc7e582a7238157fe85a9168abfb12e4afdc097075d509ea138ef6abf30d6cafbc2bb23b957d62048938abe7032402891b0abe324ac01c9288abdf0d843c18938abdb24cc2fa9108abd7052c2264de9876a37a41d555e9927e237c3bd9174a1bf31bc86f4fd3927e1dfc7e955e7927e1e2c8b755e5994a32fc928921924b2486c78893b7204644cc8768d3b1a5a5304a9595e399a24a44af0d11f19614d965dc911522424d92aefd0b511b60832aeed5d1218d3a16498871b1d09576e5ae864b16bd576649885290d5e3a92aebcc750eda31daaead049176d45aeae8916aaba71c6c29391e6aba311b49ca8934a7171934a2c4e6d98ea31dc736938aa30b26dc8c255cf9fbe209c7f755cd8d2a1a744a555cba5261f9c98f53178cae4c5aae4c08501c5571e236846b27ce24baae2c47d0899570e2b19158a6bf02149af55c184f2088aadfce571cb6179c2de85d52b4556f64189034ab7724dc7ca9010ab7308dc1188948ab6f08cc0a1947a9edf24dc8bc89631edd56d634986a522d956ce63a908318ed56c6495810d2a29531620894c4ab5f17648cc55ad86e645baad5d2c7046642faad4c09d083e0eaa91bcbd729362f5292bd257246e569c5a95237a46e2daaad3cb5d16be2d2c4c88b48ab4b32341b98c8aab474a649a555a192761714370959fa2d656764f4907aab3742d446c91c6ab33168c2d48ef8ab2f42d424a9172ab2b4c1c75994a6a83b079421d941cab27022c1339591841a563e4c9820aa53724bc7958267234d45ee49a917b2536475aac6ce231c4e4702ac5ce311c5a47027cbc92b1de64c947cb5589857a4772ac3c717266956160b8939cab0724ac204803f2219560649d91eb13b6462aabfc57b0afe3bd2a8bc1bf037625226f6cef720ea02246f5cdeb1bda545c8fe557d925a107c79c557b966e3e1c4978b6716d24dc45a4922caaf3100449a55778da63c648f65575926214a4ab45573aa1e55c66668ccf223e32c49415065925e18e42e09184a207440c832892caadf14942919176aadb1494291904caad70ff44a4556992621ae479253e79276236496893ed294217049f355679a723d92ab2c21312d60852ab0c77f2ac1558e0e281cd1f95471649c91c112d64712ab0c8d92aad557e3569130a473134c49e523da47a48e45d68baf174a26545cc555d9276236c83d555b8fce1dfc3f04ed9a0f63b648c655599b6236d47a882c508360eaaaabc93f22ca275c8b4555581863dfea8f91e0a5d331d463b91230ee624d2852d2e112764b4485289c711ca46347a386e31df24ba48e253e3926a42749f1542192723c9c4a484a723914c6649883bd07724ac498c4f219e42508292acf2124a93e3e7c78f7e9e5b3cb45b55257a46e2db2a10d42124ad554ea108d229eeb409c6648cde9efb3df49a28f7518b9517e7be8c58a8473df462b5027a04e508a7b3cce31ecd526e136892a9fcf3f9ca4d55239cc6548aa80c6e92a01494e72e9252a7db4fb449d53eba7d624eaa55d0b5295537e66fc945ea76717ac9d9539d816e4e729f0c92b0a1a143c9f0892ea6c31c349b0555188360b841f9540982ea50229c6d38d127d501ea03893ea6a7106c9a9532190524c82993d32712654ace9598932a52f1e3c94b52a18caa154495052bfa57e24caaa7c93f11b2209c46152a385de4a8a7d2cfa51275553685a84aaaa5b0bcca96551d80a25472a1bc2e9087250daaa5c76521821db4a13547d8f2651f2a69c50d29a54bc621d92f0a3b7476c49c51a9a35224c2986d30d1265552632985bb0bde4662961c77d25853d7ea4e8f5eaa8f3d6449182acaa8b3d6449182aa9f0f48d47c3554386b60edaaa0c359274154fe4779168aa7b237c8b3553b91e6459aa9cc4392a6f10ec77955358cae4592a99c8d9127d54c63708934aa5f24fc3bd88ef271954b621c9392aa5733847b355298a5241a2a91d5231275549e495803523693a162938e84aa4b1dec49f5523a5a2170c8f55521a7be464a7d0c2791f41547e062892aa08324b489e89612081486690c9254aa3b02dc0b3939aaa3753f4a818948aa333dec7b9904b26e22d22881d1030a5624c2a8bcde31bce0842a8ac92b010a43faa89c47720993d767ac8f5caa233334a87d42319ba409aa86c88d1a6d542e5ae81d116bd37b66f68df3042137ae6f58def04214e2631e9388aa13197432d8ef4a6bf36fc6de8db720ea4d7a9f4cdbf1b7a4d3c495525f9276346468e8d2f24be486c78893b7204644cc9f490ecaa0f1ab4496550591c23c4a84fc933213e453c4ea91e0aa0731d48658c76aa034b7c36891eca9ff1b5c8f654fd98ee31d41a0835129f724dc8898934a9f331d44d38c76a197432c1a28936a50f4a1c9ac54f7926617a4355916ca9e724f423594f2a9eb24cc8a791e11e6a2754114505f8e2e417aa79d19b27a217e449851cf926e203c29491cea9e324b44079158a9df0454495540da81a24aaa76c2f905da24dc3898934a9d7) (q (ReplayFast.packedGroup 6 0x2df29e0d5a5192d410e821915eaa4301148d8556baad6548288bc93507fe4c7a7a0d1d52b4a58d47a092812ac6445a818d05b20624f028ebd0b524e650b2aefd2732bbd3e0e7ef95809da3373c196527391b2022c49c4ec9a3aa58d47c6904b27723dca744c245129149e693c8f8e9d9b3c8c834526d927e236ca9a526babde1dfc8e055c7a2ce27acad65673925a203ca1e4e319c62383c77b52679be2377ca754eb782964b1a749c6e12c4558ae09f965382664732a9ec93f0efe54f2ab1cc5f29f2318288acba722294b5696a95631e4d599612682491ded47565b981eb16e9597e5cc8ba528255a1601e918ead0f5a1c49f84cf12795706499914f2b825a12b43d6871272597c8ea940b0cc624cc269893cacbf24f4269892b126617dc32f86572cbe5a1c49c8ec5127a59948ea877b2ca658ac1b98e931d8e3adc73483ff07e602eca8f892d0a421abc8ff92672cbe5a1c49c8ec5127a59948ea877b2ca60dccb1583ff07e602ec49686af0a42547c32f86571d263b1c75b96732cbe5a1c49c8ec5127a59948ea877b2ca60dccb1583ff07e602ec49686af0a42547c32b865f1cca39a4ae38e931d6e52747af855724d649b47b0915b1d5a3b342d780cf2cc63a22b39d0c52ce6526c05d8e691dbe3b243fb87fb0ffa49ac9398f6122b63ab4b3186a0a4cf45648a88f610ad649a49338f5f218a3b7c76887f72ce71c84b3951d5927a133c8b4502da53e24d2b32d4ed05ea24dc4599664ac5758ac6b28c49126a395cb438c9b12723a4cb2f8ec518ee3b1c6638d751cd239948168d2906e61dec65891d5277e31847c151d5926a24f4b438ec51d8e07ac75b892b2ce647548eb90c50a1a3cac9ca949d1d1225dcb3086572ce95986497892b1e12099cb3091a1212a3fac8dd4f83ac6a322c6a1893d19b207ac5b98f83246a134c92b893317822dfc32b865f1eee2e145cc904917222e9491d8bb91e7a2f349208f91248e508c8148c6d2496320c64b8ca9197a3344a958f2124b2486c78893b7204644cc8768d3b1a5a3464a60567589a624ca744c92f12560dcc0f58eb71e123a2406189330cae099cb3091a1212a46f47f5d6551bba3bdab39c3731d6e4a7c74480c3017624cc49685f72a3e14847b8872d2ce55a0eb1a8f82acd30ffcb235665926e1bacb2e567b8d5e4f22b43c3592d0e3a241fd892a9d13597cb2996511279594e20f965312595a1e75b96871d1225ecb3d951f06b23a4c0f596652cd212d4b4189d11fd659d4a5356839d6e5a0c2518eb72cfa529c79f86ed0dd61ba4ad48937260e24b4170967f0d5e5a04b275669acca3a244bd967b2a3e3a4c0f58eb7127e45a432b9661127a39a4732966907f20d647848f3f0dda1bac75e89372b2a106c26484cb2d12526c130914f0d5e24b404e83b31f920ee4b36568988d6426cb338db71f4559a6b3494a6ad0f598c49756858d5e24b27f5cf3f0dda1ba4ad493071fd624b2b41c46f2ce55a06a4d914eacff00f419a910eacfb39a473296689f4700f483f56659d120fe4b3d81eb1d6e24f4267893f0cae5984b324e89acf624d475b962b127e195c0f583df1d123f7c7d14e89acca598c49756659256022c78482672caa426c77b96632ce600e49ca9664acf725ec49956538836594c29489369d273a4cb3d8ec71d6e3a4c74491df03d6199449f8fdb127959ee49984d122d159e6a608d2cacef1c6438d8ef4acbf597cb15893eaceb39a473292d112755706a3095c1229d538620494e0acbf597cb159168ace724ec43b917eacd71024b35530582e24c12b38d09b2ccd59be93d90f2ac9f3c2483a964f0425597eb2f8657127a134c499566d85c64f7c4a4847722f159ae01d8314acbf597c4955669a5a224eab2ec5271f39599e83a8ef701120852b2fd65f0efe24e41b981eb1d6e1024045893b1f46598c43b8fdf125e45fc1339655213600fc2379601234237748de565f8efe24e43c98ec503d63adc49a892b2cbe599c495965f1d6e59743bf893903d624f4b31825d011624bc0b6909512763e8c7e588771fbe45fcae89418accf24cc32b9001127a1c5cb33850d0f9a4752b33c08b125e099c84d8fcb12763e8c01c88771fbe45fc10695d106f659968d08ddd2379598e49d8877292d59867ef8fa2acbf24d43c583731d8a3b1c49d8f451e7e1bacb2d8936acbb199c7d1565b883659661d9897307693b1675c8ec5294d3e8e7d1893aacaf2e148248b8d29d13b1e75d8ec7294d595613393ceaca7407c20d893711661baca538ec523a159464d283f2ac9f39a47328fdf23d64b4449d564da556592e09c8192ac932b6456b85ad0b56252ab23c4212c8b02ec1f95643ac6a24b456193a71ef55906267893cac7f3bd4a7191ecac7b12d4895563b926e121417a9176ac7341d411656379f0658d654c951f15353b065c78ba12ba93ade75b8ec1294d58ce4078754ab830274ae05631a84631b2b17d43b205558b635888b122e158ae267893c9fb712d41ae84a3135a3f6ab14cef301360eaab13c6530caa3bd2b12c08b1255588e49c87e720794ece38b93b2ac43159c3d8561fa93a022c8ef561d9fbe41eab0dd2d10b82431aab5c3f52ad5509e1e587c1284d586649780391ba64682af8c92b021e57c286dc4b921b5585e6ef95f0ac2b0b2c25c9448ac2724cc32b914ca18331d48608c76ac23) (ReplayFast.packedGroup 6 0x4b269648938a4a7396492954ad83d652b2a02d21d08813f6605b8fd8abf30a8cafc538ba71624caa19c711286537e66fd8df8a813502449856bb8cb620ac2ec92e29eb7440c7ad4f639fbe3d8a811d02326fd38c66f98e30a1e7530492f5221a44243ca997d161265e5aea9edc7e727b550ee496943b2809528e496810f29455da62519592a66b145c99a576780fe4842ba1cad915ae5d0c9a75635ac6a34da8eec2b923b95d9604c9160aec71ab49cc5761925e058c95251bf811e46fab68ccd12a565b42919d23321e55d7e04491fcada7486466896d2a2e323d48b8575d9e6a09e4898575b976e49e2baad7551d815c2eb8590749f1f3f7c1065225a44a3e3a7eec93304b63f72bacce711de959b635d966ca4f7412c7c55221a442412493d56d19a5241bc92c8d192da15d5e2909068a6fb4df47b355f1abe23f2a8cfd19d12ba467a7c2cf852cc155eeabd96609fd732047f5563d89660dbc49695a90592107c04e963d03da07bc8a2914128355d56ba28bb6aea70ffc18a57519c965d3e7238948a72712e4165841b27260bc4b1456e386b20fe41f95379a6f25b8aba6cfb7239d5d2e28d915aa413412c9048b5eae2b2b6456b9715269d5d262098948aabf55fcaaf52a18ac24a8280ecad915ae16ac2d6901cae8f237c49f5717ae2e24b2ba2d1211731482659b9209125d5ce6b9c90f2ae873c24acc5741a34e3f7c83d54b3a96624b2b5ed6bd12595ab637596acae7f21dc375886eac8b107cb2254a5883e5292a59c09d04fe52cab9ece6b1cca39a4a0856c583765b12b9dd5531a595ce6b78927aa46f312c49a893718c2448cb5755d798ea31dcaeb9236a7f71bc49fd57379a5a3d9ca605453966e24bc4988b4b26e25c22a7ccfeb29f2514ab9acc692e315cce56c812515ad541eb9880bb2a0d5cc6a8f80c322615cbe8248bb6ae5b547c12b9130ae57331466383c7079e2522b94c3591e4e0ed2904d04b23aa48245ae57278072469a87ec27321f95c965e68f90a84f0f44a1357239bc253aab90cb672cc15c7e9758f94ae3b0e4c11356299ea258a2a1fc32f287d4e4e1658f51272658a2b8dd11916bd5c6663f8feaae2f09fc7ab57159e0e5662b89c87510e624b4357852922a23a5cb88cf4925a15c3e28e91d0ae1b532c77b570b869256e2b84d22d20955c1e1399196ae0b3cac01f917c9f9b24cc05c8fccae073314663968f079e0f1ca64570193260892b7fc1e52dfb051489556fb841e25fc10856f9ad8224b2b7bd04b171d5bd698e90af20e95bce3579528ade3412c91456ef86b25bb67e590bca5d331d463b92e90ee2252ab75ccc5198e4dbca135281a4fa552c94056e998aa31a2a13c7c5284d3b367668226adcf32e4b72cc7f2dc73fac65256e18432086c1d553c3a7863faa75ec8d91d795b7e5ae8b5f28963c149db56dd9972544285ec3b507620afc85e56db97923e3ab6cd04b171e2e828dfc07d237d50d61da8de928695b5e9e08cab24925b5665e925125224864b69d52b24b25b46a608d2d1a7643b481856cf858a4772ab5c93505c255aab66cfdf234d489e91390f2ad971b8446c8e9aad9334d443d8d36a8c33cd435594611326027411256c78c7217048c45023994e32e4ab8902319995b1613291a4ad87025482052a380a202dc95156c1aafe3bd4b5fc5231ee13f6601a8fd8ad7b0274a5956bb9e6a44c2b5cc0352361424ea209092ad6f5abc94155878a2e561ab5ad57f2d671abc88589d1229d49fe93f8f4125025ac68918c48ad5f49f49405051a0a21efc8f456ad8eca5792b55c6df10915aa6a59892caa6b24fc46f9534ad4f3ec4aca56a5975a08fc5d751718d6245c2b51c9330cbe53dab50c92d1026159c8af569fa61242fab4ec8e722d15a6e63a932b18ed5a6633091998baa466289ccf4f12623be428d9138a46308d491856978dd61d948e8568b96925a2c4985695a15e41da9bccc61126e24d4625912326f15a2e7c6968aad27149c7b852958dae4a52ab3d4c12acd3d967b29030ad23205c4029020ad1f4dbc77b968d998a0f2c663568ba0964ec48ea53c398c224dc62a8c69278559b640a91709f93440c7fd5689846208b2acad0670fc1559e6968d1d1a7634acab39030a9273314663936f292641b2b29c13d2ca53af6370907cac9f1b5c37891ecacfb12ec25a90a0a76f190c3228ef89eef04dca0e5665975a59945d75231812608b29add2d110de40e437585d31df1439e09b91cc9cf339e474091faa68b174c81c53599e0a3be2a90c5d92069417682e9520a04f49fc9405519998a0f1c663563590fe220c4a555e5926e3e744dd91d2a46f1d9477c5287a50e48dc811d02f193544ce8999022a0b7416caf251d5a3aa58d4a8c55a5ab4a4754b1a9026a46f5694b1a91d5246e4d649a290e726b648c466d525fa0b6497a9f2d1d52c6a4f92940d5a5250143be8ea9635246e43ba912d63523aa4892924d5a5249140a6ad29028a1cb58d4872522bab4a58d48ea9237245549feb1a91d524fd4886b1a91d52441488eb1a91d5244548bead291d52c6a48dc9174f8dac6a3e32913d63523aa489a919d63523aa48ca7b9d63523aa3dca7bdd6351ef53e06b1a8f80a097475482550f7a3aa58d487b4f79a3aa3de27b6d1d51eda2e045cb4f11a0b63c42811d05b20453faead28c94aceb47545bf5661a3aa))) (q (ReplayFast.packedGroup 6 0x106c02780551ea23bccbfd96f52ff2385c4c196e10336025c99f55bd899e24fcade85f10bde502caa7893ab093455c4e19154afc30b2caf55413a11a5fc477955bd899e61145cc8d65127e3d64242893b29422364a6b954f104e45cc658877f0f0a0dcc42895bd281648e449d94a110a256f4abf88531a523364475887310ea41bc41388d91a322f04bf392bf2fde49d434e97ff170a24ac5588b4b203a2d7c8248f792c6e3cb491d923517222d4c5d298272826595cb9296db247e517cc2391232cd249145608ec9245259bc62a90df2782350c9e896d5166a5f82c23c935189250cc9748c5318c2491486f8c691a865ecac22c93f228e20d441992392afe415ac21c57b20ad3d8e49f88d91ec5610649d889f0b7a20c47f7553b927e197ca9d4fd7afe63bcc02a8fd6b07f071c77b583d809e4132c1dce1b2a6d5a0679a9680a7a74f4c77c568984e65a22789c7f31e2560e608c9837823e3bdac1ad7f3233560c62c1880b306160ce8a283f2b063417caad582f838a46b2b73d50f2dce3332c16d43326c24002a36d6572db65b4e62990df18de59d49218cbd27824944b69558fab1e51b2a6bc93f0ef6535a789c8d71e2543ee49a871721f545ae704820aab3b56748b5582b9dee3e54027832cafe705ecbf95355a6aa24d2c14c24b048e3bdac13d38327725c82c12c92d00ae09fcc0058239a8643b2c10c0852ed9607e3b9894aaf5b312449a97192ee2540cbd6550daa1a34d28ddc0852375607649d85c110f246326f5c0851bd5606e49d9301113a24ec98088e120f5606670b9178b02f38ac83a564d85c600fc88e964d20fd605697b9813a206536a78cc93513c61e0478c905f21f5602ec05966eb0234b44a4b4ed98d2a3b64980571190e621d4b88580fa93646e2c06c8e52f21589e34b962723c1602e9f29228a9d32e34a7496dab0134c448cb53839f0e5c849c19660aff33704bfc4f2f8d5a3cbac03ce2922f160167118e2906594d5e2e79356b007388c7148f6eb00324b421196bcafff182c301907aaff741e4bfd57fdafee42fabfdd0bf2ff338ac85e57f7809e5fd619a94daaecb24b40bd81751de64514bb257f382ea3bcabf8c055258943a623890e908e95fbe32b86972fcd4d864199360afdb459c4f69164afd7213caf257e9925a02ec496827f013a107ca2757e7a3c2270c8b64f7f84ae3dfabf2c93f104e451a7c8cbb71f21438e09c8ef69d8331849148ec12db6314c9e38c6927825b548719770afc748a4b1b9452afc343bcb8c50e3acde5c64a7e90e2af13508cbc457dfa2063fcabe7d6372f9d5f7601f83ff236d5ec665c8c552f615f6e96891eaafb30fdc2099650a20b441449e57d792562ac4b2157d599064f02be9cc9b25054486b3791212edd4a1e9159286afa3444c62557cf9f0e5c82be6d2e91e16546aa98d53122f95f2e370873caf9324bc1339490af8f1f7489857c585e25b3abe1c93718be444cb5757c19cda3c14ad957bf9cc241b2bdec3ff2aa15ece9e097b2af7715943d857b9926e31848919734af6f107c78d51758cbe45d28dfd1bf1de55ed620f80bb2ca15eceb8c96d4a6a34d44a7857b198d25b927c9c92f2d1e5c0c01c91a09ec74a64aab526fa4de3d8a904c92d15824822788cf111f255ebe8819322a253191489457ada1c659babd5c56122b140ee49b8813207548962359752ae8b49e4ba29224af5314a474b55c38d5e17d4983957f2b855d4e01f9752af4f3cfc37a95a8af4b3a6c761903caad339cc73b9568a08f160c82357a3999a3d9abd0c89710e645fa7eec93304ee3f72babc9310d5e5d5abcfd45f18d95e7601c9202af37333c7b3521183de4842bccc09f2c0d5e3ebc78930a8eb40844a5889723193c9649886ab0bee1484792534ba60e4d2a873c16b21cd4b7e96f94751de93aee75d8ef89d535744235917f20f63aa4761579791b25252bcad2272f253dde0b58f76af27318449b8c552ee231a462491232e315e4677a92df0b7e41eab7ec4b503da5bf2ba7ce372e9d5e3e9838ef50a4e1aac792570fa88a3bda88bc93505d6445a99ed33d2e1d39e673c8ef8af1b2b64acc8ad6ae9724b44988e792e955e2e7c0922caf1331b4bc3cc832ce95e1601f83ff23715e0e251808b04215e0656c931115ad5dfe6669737ae6e34eabbecc492ee155ce9429572aef70afc1d65495904e5252bbcc04d23455b5684196d4ae5f2e145c68f8b2e5d5dde497826704125242bbaccbf19a1410620f809d208145068a29140aee72d740ed8b5eaee343c4b8c8feb2226318493e576f970a488c824966e9d1356e41a7970aa1c72eb45d790e31d115c6eb8d8b5ca49334d443d8d369efb146c8fd55778e2a397cabb55bf9cbe1984adf55019cb23974a80523fa47e3df279ecf3d1ef9490691f92409f133cf49204f119e223e229e0d3c12491420e9e08caaaceb4f046544f2d9e5a59d292bd2572ce93e465e78f90acc32da4b304f1f92723c1478f8e9a9d0b3a1449b555faabe24cab5ad6b51265586e49d889f18ea31dc3ba961b21055db6a4d80dcad5b5ab449b4ebd9d7a24e2b59d6b31265593e414964ead8f5b1c49756cbad9624e294ac779252959feb3f8934a9c3538449a55c7ab8e24fa7edcfdb127d574eae98936a62f160c98b55239cce548abb5c3bf09720d6420d809705960edaab0d561127d) (q (ReplayFast.packedGroup 6 0x49146a192650b061dfc90a967725f6411c95f8fb0a4cb3184bfb926518da38a47ca83010666320c83a95ab291e59349e091ad05020e147258b35033a071cb958c9b27062d2c5af924b2cea595c9168cbd2db6412c6688c5324524954bdc966f246e4a0c8118f751ece43ca932d2eb22f2536c7118ef720ea3d74ad557f99eb2133c49f893b11b256f490e93eb2cc6525c43c978d29ae32c443d906f1c364234bf984d31782346420d9049173235942428cd92ff251c4bf690a12cfa2e140f588531ef234a491d926522460ffca098dfb1bee5bfc9758ac11f0248d492b8b91174a2ee4b92923f08b2350cbfd8c4b2c9a508c59a92452706595cb6d8c5321be4f04b6a971921e259bc9148ab127c94cfe49a87e7113e43ec96f57fb927e59f446c97ed03d64baca6b8303305a5fec49f88d92fda0c0cc1697f722f2388c1d190751c795fee8bc94db2fee5fecb7a8e230432066c99f564d84ce5932932d3eb1732412426795bd2ff251c45c28f79247648747ac893f12762364a4b90a110a634a4bf681eb2cfa3364a6b8cb110f641bc70d908d2fe6134c5e08d190836359449a8c49113e60b47c4907b18c2350c26484cb24ca24fc49d88d92fda198c90e8f59292e428449a8d43305a31845cc904928e22e147bc923b18923e2444f88531a52213cb3e8cd929ae32c4439906f1a32386c6b2951f0cfa55fc7f88ab11e264b7464d95472c6e407487092350886495ca028b912dfe2e945608bb921ca5c94c1394232cae31b4b6d9243278e314c81496d518d25c6463b961b0e3a5b2a932d2651bf65bfc5608f81246a5dc492b8b91174a2ee4b92942318da490cae085e90bf617f45a58b5f166a4e0c916965720965b6c9148ec118a64f1c7288c692f5a5b5aae0c485229e570479a900b2ff6088cad583a3300d499670d9405264a11147f892652a8d5fe666c84cf127656f49f594d7196248747ac893f11b2525c43d887520de4234269841b1c3612143c3878506e64bec22c84c90996350cb1b97f907fe5fc4a09966907e6428c77f8dfb2a3e502cb8593eb09a6133c49f92bf211a56f4bf8983b1a52386ca098df71bf6428c1ff912320922e64bf78b85246a495c5c88ba517723de491d8bc12e4a48fc49d94d7196248747ac88d9292e21ec83797f31a32106c6b2848529361a749e792b50cf65514181943322f2536cbfb8e231dee41d47ae9308aa8b312cb269423166a49149c196572db6314c86f93c12daa5ee4b48852322a23a5cb8888af202d4ad620d93eb2b7a48742678485216e4ad493a954509764c2488094332d065feaaa2d0b7256a49d425d900b2ff55c2e8a78f350d5e4c249639143046a013c77b8e2b1c465962bfcd5bd099e24fc6a187870f0a4bec9f58e1b243a35947ac89353082502cabf8efb3076428c7798d291bf64e027aec19b23595a0e6ec907ea7034afc49a943317324124bf78b851ef248ec5e08c491f1224ec44f88d91a3248d492b8b91174a2ee4b9294232ee2453c78986b50d5e611c5a596db16a6609cb2b5771a0922e645c2923524ae2e445d28bb92e4a508c7bc923b1f12318463692431276227c83d8fdf1a32526cbff8613279e2d7c59a93832cae5b6c62993c718d24f04b6a97712e3259bca7e95031cda48a4adc9309235a412c0ce9380a7d7133cade921d228d38f6bf2954f2cfa07ac98e5471927e195c46f97ecb08b454474b97109bd741d46f58ef6ab7b56f4c12892aab7b133c49f84852b7a07ac3318665308a17c4a3892fb2ba23c0471e93eb1fbe485ca09892ab08b24ac49d8f59099e24fca50887b104e535c46c8e3d2b7a07acc22841b090a4234bf896832cfa3d7402797f91fbe41ecae8919b02ea068c7a897faaff3485cbfc4f5d9eb2133c49f94a112765a0c85088eb2cfa38f4bf895bd0cae42342698875104e535c46c866303d6611420d8485300a3d748cd84c9099605d4bf98f511e02385c800957f2cb255bc1969177257e0cd419983312e165fecba895451fbe2014c0d5683899e24fcade865709a62f0471e908d090a24ec7ac94a110f65f8469494d7196241bc41388d91a32448cc228b99170a3de4824923b0cc607ac20d8d650efe1e141b9940b19b255fcb4196d1060a0c0ca19981930695b4626592bf246a312c6a193d124ae3e2459a8b912706597cb2b97252db6508c629924521be4f04b6896d5009e5ee418f96590702326cb3a8cbd24a2486492c921b1e2244cc8768d3b1a5a5304a958cd1198e5464b4783cf261209cc0d192baada3350c26584c92fe24234658893b10f241bc68c841b1eb21214c0292610a463d748cd97f31c2e0a94b2c832d19360cd419983312e1659d465e925124325d447ef907b113a5a44aa293092176524cb6852bba13a466abf0c4b92fc1551679a92c1260612c4aac5751a0d6391cba892c104c64c24aa24f5d9eb21214ae8830120f60cb47ef8e1725a54986bdc94dd1a525b52aa2d3cf305538f649a84cf127e56f432b866303d661147ac893b2942535c413889f10f63fbc7ef92171c7a24d449d889f099e24fc7f78fdf28163beca19892b06e6106c242908d09923bcc70b917722f259640278e290702551483a926120d612bc723954c9c7b60b4b3e892b242e106c242908d2ff245dc70b97f32336132420d980529b645dc71e8e171de63d7495d90e8aff3) (ReplayFast.packedGroup 6 0x1e1497d97ef170a2e445d28bb91eda48ec5e09725247e24ec837951f196224ac46c91231a321b8444f98411fde598cc0e940b1fbe4154bc694332cae3184bfb964d22f25b6c923907506660cc4a2f975118da07ac64192772aaa4f045a597ff0c265b545af8b352f295b4e8b2953522d207ac5c284bb17222e945dc9725247e5b4c370889f305a3c4cbd08fef1eba528463097f72c9a40747ef82c510f6491c83a94131c7a41ac6fd96ff1a86025c87e95ab15823bdc14090e5235a1324c13819d2556066c0e3965716962cd4a6d8b5f2db64f7cbb7945f094e315464d90df20524982b69d049173258dc91a9257170a2e445d28bb91eda48ec49584d317825c9491f8cd9247234a41ff91231896389488b9423166a4e0cb2b96db2da602ec5608d4308b25ecab69ccd9247234a4bf883ff08365544b7184c909963d4464d8d431bf65b4c87e972a9ebb24ec267893f11b245940f5841b308e1214370889f305a3fbca5097f72c7659347ef887b20ea38f404b982b261205047ae5239887610e4a0957b3956258dc91a9257170a2e445d28bb91eda48ecb92923f1256312c88b91b328462cd4067924527062b5cb2b93e52db648a4629966f21be43c4bd95843aac2610a9c0c93b308e133c4959381127e4fac242841b07fe5fc491c908d2b9e4fdcbe2941325a6051409a96f51dfe1dfcaa7967d0cca4bac77b8f95235d5bd6495984707fe4fac267893f2fe224ec91c908d2b9e4fdcbe292d3282604d4b478fdf028a58dc88b8b352706389462594d71962134c5e0882720de2e6491a92571eda412491d841b2702359468c8cd92dea59f4a3890a1170a2e445d28bb92e4a48fca1196572db64bac87e8ef71f2a0afc7a984c909965774b948d4310a65d928d7d64d235e4b0cb3b921f25f65f2abb2cc9b1a525b4abe2c36d2f89573e49d8827113e573c7f7836d2ec95bd6267893b308e48e4a6b908d2fe20ffc20d9381127e4fac1b996cf2aa21324265941325a63bfc0a281352816573c9fb96f51c4a12c44b9968927be4f1c1cc940f235d5bd6b7a92eb21fa42f477b839b07924f1aa07c0cf281d573e49d889f2b9d4f1e9ef84852cb245e4a198e252b7a4fe41e1982aa4730ffc49f98430b0648e482b5843927e134cc21905706e64f1a9c0d3eb2fe207948518f512f894f1ea8f9550b05f24ac1339784ac9b0cbcb2657978efe5e5aa36d0292495389623183331ea5539649d85bd105641ea90bcfa51df1559ebdc9237194a4a0c65c8ccd1ece3dd4ab358479256609449d84cf126a227c3709847242e1f9c87d9546a42f133c49f98471276236490b921d22ca19940f589350dc2525c8b48ed52aae12ec6a1889f29ca41eca9a98411aca312468c848519b2132426984cb083642345e094d720de598c43d8853305a32c4bc68d291c4a31846248b99170a3de4824923b17823e2420d8cd903d63f7c49a8dfb2dfe43f45608f81246a495c5c88ba517725c94a118c6d248651b4a49972b046660baa36d46d20aa595cb6d8c532da64f1c6348c9b27825b54b8c97c12a36129ca564e259c4a013c02b805515823d447798f812dea3c0470f80972afe400497d91792cb24e04717933f82823bdaa36cf81246a3364a8f8ff11562326c872946ca42f611c49d84cf126a227c37092170fce43ecaa35217b08e24d4267893f1276236444f86e118924fac2698bc130864234850954f2942209c42981eb305a41ec6948fdf1a86485c71280551ea2573a712cb99209251c45c28f7924763e2449d94d7196241bc846841b19b2359468c848529b645dc71282c52fe63bcc9929343275e3fc459a90752c6e326ca1293831c7a495c5c9965f2cae0e6cb9296db198a4cfac21c93f20ae610c2bf8f62b08f24d449d889f099e24fc789984111b235943708c491a324fac3bf877b0f0e1e141b9940b09a63364658957f25f63beca198bc1257e132426590572fde31845cc8b85209258dc8468f79246a48ec92b8f8917222e945dc9725284631b492195cf243a41eca4b94e51a864154b2b96db18a64f1c63493c12a6e34a4837887510f65b54c23971911d61ad4be090b7229e05040f59770aa6f54b4a9b55cf92765b3cae792d2ac3741d419f95b8a80b05a495581b6a1c356147795547927e24ec37090d32a9e5284413884f2aee4002789c69d1e2543ce780955ea0474dd4aed8ef89c9724ec2e08879218d5f2e96196c0b02b605428683372f95593615f9178b02b50ccc0a4f199e325e92714cf352d51450e13f91429f634e2431b5265ac6e4e0a82ad2352706609c59a8b530bfa184c82a8b4aab1f526cac757fb95b216ac56b4ec3926a1b8446c95311d86143494c94e4a3e357348f857659fbe4b4aad0c8e52b4156f69ef909d23254fae17a848527d624b42118057300a56f470d84cf12765f94496842300ae121404e827f2e2e458cbb291451bf637f411681b71bba41d27e9c93f0cae3f4aad0c93b113e568299fd4232da55fe620d8057013a09fc8a2810aa8db609ca3653eb925656f490e8f59099e24fc49d88d9292e346420d93eb20922e6470d8d65090a134c8468bc12fe6535c43a887b10e632c4bfc877f21a651c4bf6967d11d6213c5c281eb0cc619947bc923b267e448c1ff94131bf637dcb7f90fd25d65fec5608c4b1f023e2491a925717222e945dc97252846))))) (q (q (q (ReplayFast.packedGroup 6 0x625e49c83fb0102625ca0691c71be25002c4bc93907f602048f7589585465622c49c2a52a596246235910eb11f24e4251836523dd60ce2109832a67f414c880804f267d3cee7ac91c09ba744046e98f3ab11b453c4e89130b1170224c44c3bf238d621e1fd9646aa7754ec49f588583d6195c84a5883807e24d29ffd32527fe3bcac40d3ef21f1609ec13957aac4f24cc32b94992c4d61fe49f878b2a7754ec4f593f4b0fb4a6449f580b91b2602ac3dc3730efe4712908c081242145d649f88f122e961e649c840900765802c3bc5c511b6462a7a6c93708363d32c3ac0892df561ce2de8fc6b0e324e41ad82a5238161be85a84a322e561b6451893ab0d75c8489f957ab0d305b42fc8932ae9b24dc387974cae132d24498892f166a44fcb84584fb09e082c7058e032351619e36a9482b0cb24b408984192279618e413893ab0c3447c64e585fa0ea3bdc8358dff28f5617671583b69f57198c7d5585b9266195c9465859a1ee5b6a761c939126a1f9c49d88d9113e3a4cb658ec2b0af333ca875855a9364ed41065853813a4c72a39cfa728e561461538314a903195ca40584f9bfe38148d450b1ab6e42c2c26d3731f9548e67ac82a520f648e449d584ba60a5062744c233046a3a241a583531ded3e8e49a846b1b6e36e47d156e1867256e2874cde123295e76bce8ef6aabb1714aae52159f723bd47f49214a1c3452487052bbab0245fc9ca9682b06b5744ba056d183725b42c0cc48505c64f42b68c1412201606e2fc919aad073f7c2e2919caa8b05a49878930a8b7236c3c5945aa56b4e548cd583b9e564432b85c933260e44228d7c93102d212148d758079256099c01c910ca81f3cd4a07500b9266195c8a6946f29365112b6bc47f27a15eb62eb934a9ca3099c83a8deb027241aa760d0212a0b2274a8255c18e1e556a8a1c931090a015c8a15583a9361a5cac1892eaee324ac0438405023246f27b1cdf11bca0ec28e4c64f233152de49c94b72391609e91a893116962d4cc135365971a597c5d39364a81f3c8c2ed8222a78f19040e38930ad13526c0f5825123c15f2e1df8095021a47f2bb2d1030a523d32abcc7f52af15d56497892b126a00fca269314a1ef58dc91a8b532e422e3c87b975524f15bd621d843926495b16b62892eab9f12e48468f772835498623595d11fde24d2c16c93d099e5f9449d579586e602ec1ff94f0aaab34ec818d0ed20615e4e26790b6b01724fc3bf9164a0ab05041198227044a07ac966581da11a3ddc94e527790a634a2ba0c92f037a00e4ba053f1927a11fc21b91349d4724ec73188791d464fc2b88c92d25a25c4428e91509d473a8c8f55745a4465d12b61c92d021a5b0a919cb99246558d6b1a8d34a33f467c49755f39de64a74af957b3925a2b0c9d38f8ca30b15ec98657c398925f0a8cac937232a268c7f251f1925e40242f491f12b9a46128f8c92f0bd240248f8583f868646aa9c2c40312554b7637892dca8972d745af944b125e44fc4989385307d54de0a0912aa8a324fc32f9450aea312ec04e90aeb057197c8b755e7927e23bcaf351af837a013c829577f86ca56b2ab6c8f10aba19caa78c77f083e5942ab5c92b0116099cac14e3d956224ac4968ac3274e5dbaa82c7e92a0949e6b1b923516a65c84916904b2e5e2e14911904924f1559e6259637246a2d4cb90922d20965cbcb6d976f18a6559a9c1d51f018647fac0ac51121594e0617a9380ab43568449d5531926a227ca985547a5f65fbaad5c4231e993d7649f88d91eb937de80092d6affb4c24b2697fca82750cc77a581f8ee2607a7aed29922c95b4e91b9282ab5f3ee4ad75239913e24d2c21c93b0dbe598a9c0d381304a24aa9f5d299308f40048b25381a7024874b1b923524ae3db4495893b099e24fc46c8d65308e448c68c93eb090a106c1ff984317324124269923b178248e4694906f29ae32c4b6990d30efe3f4c25d9165170a07ac331866517222e945dc9725247e3d7415f82c5282637ec6fb96ff21fa56ac49f877f0b0624ec44f87e72a8e417c2f89814ab57312c712911727ee508c59a90752b5649149c18e3d20d63cd41409657013e0e6cb6d8cc518a6437c9e0924b2ad6160c961831929e255b4800556baf72420c65e8cd124aa496426484592ad6350c253921b19363c44652977f22653d76267893f2702487449d88d92da61dfc8b286650cc607ac7e98583308e24ac1ff984329ae106c9f584851eba38949fb91af20ea38f426484cb07da116404b965923663d4cc15921f06624c24ba88f35026a504c78092fb200255bc7b887d726055dfe65c977f21d946be9f58485065e46bab69c4cf1276611c4959381243a0ffcc2194d7196241bc2698bc120922ac4b1b923524ae3db45cc923b083624fc46c8d65224634649f5848519b25b4c66c892b1276611c2679381243a0ffcc2184d3178241245589637246a495c7b68b9924764234bf8893f11b235948918d1927d612141b9877b0f0e1e14b2395512a6e1324265845919624bec560951f1a52350cbf7906f170a2e445d28bb92e4a48fcbd986e1113e61047f792772cc66074a059055057e0b14bc694332cae504c8518c612fee5b6c6fd924720ea517c9638c6d1e6a320c9e493c10c265b5459a980b2f2549de20d83730ef659648248b99156258dc91a92570f0e) (ReplayFast.packedGroup 6 0x58b43f053dbb1aa435ac50d8a11df158b6b168827127558b649e84d32c5a22cc49893dd27b624d438d8e71127a0bac72b8e552526201c72c89331276458429196c1243e5e5c49594cd1cae395438d8e7112663964b60852307e24f74738893d1276201c90f979725264f546e898f92c495336a6698f91279533649c808b07e24f548dc96252936377c6ee98a7299a463a8b0d62d11661e2c477893112764f749ed89350e3639c449e9293100e3bec49691612206012c4b08f71243e5e5c04e892b01764f54c7c8939099e4374045972907da62e28b0d62d11664582b12c92b0f1623bc49d8e71127a4a4c72c8939099e022c8b7972907da566cc0781eb314e4c247e5562dac5a440c293852322c158b6b16962512664f749ed89350e3639c449e82eb25261bd440388ef0f163dc48f3989d243e24ec235846308ce24bc9c0892b1272133c045972909960fc41f691b92b36098c793562dac4a24cc9ee93db126a1c6c738893d05d6395c72a92930dea201c4778efb1cb224c4bc785272ba64c6cb168755313a0cdc90f893b1d9e57442359191125e3d647608edf0c223b62760c92b23fe50a479a86a5125a108405d809d227a528c86e89391d825282b12c4d3127939c649e8e7109a624ca738c93b127a133c47790d31ce1437605d82a7054a428c86e96391de604f47d3579792664a4c797909f2f2e4434b128938b1f324ec26794d6b1fb24e41ac988aa2c324b4498827f013a107c1f89160ae035c04111589d926a479c3aa8f71066e6272aaed55d12755206477953f13a645ba9eec5871266134c49e5323aa1e63de8178ccca7b74f6c49984d312794f6e49d871b0b0e4f6c73898f726461c6c2c393db12721e2c9ee892b104e23bca40808b127a39c49498efb04ce63f40f598fb1fbe04dc7cd98f9125624e4133808b1cb2395472b988f117a62bc7ac907b300e1cb4b7c58f9aa7e63e41f89372b1fb133c8b75323925e50cca69892d126209fc495892d0176027420f91609ce324ac49c878b0b0e4f74949871b0dea201c4778efb1cb2395498392fb1ce224c4497893d02d24c8c1f898fd1276487449589392902022c838826700725dfc90e948104ce07acc7c9169093a62babbfd2a722de5dfc843849f2882625ac7ed1351276209ca40907104ce0604c7d81eb099e45bac7dc08b041a577c2519168b1f3099c49c90b531863e6cc5658f78e36161c88198f5125e1e2c9ee892b27b624e49498f711e560fc483858f58be24bdabafc0972ebd3f36499898d1f99460649792fb230163ce25c9628b1e324c429488b31f9d63bea4d825323fd405e4579016ab83203cae058ed899e24fac75d5ed1fd142f620d90bca02f205c80b53cb926211fc9e551d59fd224fa7a6c93f281654d2abbcf3f106655dac4cd8991e995a2eb1b968aa7cb4f948ea892eb1d324bc01b9444b1cf39a473393a72f1a24b2c72c84f10963fcac71cef50a424c6a796cf2d16ba495ca128b37166a263c5af58e1927621ec22950f7925e24d423788a6a72b24d49ca8470affb5ff449b55bd85c656f278ccf19127151d6a3a893ab1670dfcc595897b12e24aa95dd2bb12754cfe99f8930ae8b5d1493c57ad9cae5eb27ebcfd712615e46bc8893aa7ff4ffc4954f739ee643daad7ce572b5d57cebf995f2b0b33dccc2c55c3ab8624b2844c8072111622ec458938b0ef61dc49d58df92661a9c8c2575191de5d42b6bd6d712795b46b688930a5bb20a496e58679052619aa78c37329e1615634b9854afc31224bf0564dac9a24daad5d5ab126d5fbebf789329c4b0b8c71257ddafba24aa797cf2f12595fdebfb8936af0b5e1449557a1af4224ea912c2eb24495a5eb4b8936a2e322c48b84e939d2624e2c6ec93f22e6279c8b2588db11a24cab94c8cb127d48461b592109f5717d47d557cb810e5f2ac0cd81912793c4e4528f12b0936124496534385ee4d0abf3d7e712654d863c29360aecf079cbb3558585f65612abbce592aed3cde79b8cc4b0d761acc135749ae925ca2c6dc089296d54fea9f893ea09f396472f893f11de413ac6cc4cf1279635e6dd8db7289563566e08dbd2895634e8519638b1a300fc95258cf9e6a1ab411158cd925624bcbb092ef1de5632e49c82a707764712c64cf2b2371631e90a8936b18b24b413f957cb18742d446d927328f137de7f48df6b18324e41dd91c51c460ecac5fc4b70962545ac5ecfcb2cb156d6ada8932a7b71ddc9ed58bba2f237548bb557d925a0274abe52ada55a24ba970c93b104e236c970577daefa24d2c5cd0b523dd626ec4d8938ae13209ca9f56099bfa5822c15d82b127d3d9eab88f66b15f62bc49c568bad165c22c5bcf953169611ec23893eac1744046e9960ab16b24dc7f2896522f15fb6bf6893eb1673d641be8f8f20f562c615095f6b15f128c0f498ad9272022c8f791c7288238ac6f5567bacf624cac55c5cd0b724d2a7b2cd391aca3d92c43c2f5310d62a6adc90852a2e46aabacc39f07420892750cea12eb1422680f881321125942c53c2771e6a09fc9e4892cb14b08cc0dc91acb1473d64b0e4f37998e4dbc79b504b956224ac560892d20964f945ae8b5f26ea4f1cba158a18b824fb2859c92d0a4215fc859589f8cae236c8b9589da43e463ac4dc2a523dd626617a8936a8033f7cac94fc5809e3f12a06cf59292d)) (q (ReplayFast.packedGroup 6 0x58dc9165931927a11ac8cd592fa64a24aab6dc1c10c6d5756aea96dab25b388c71583b4a7f74fec49b55ff96a65c82bd5c92d2afe5eac77a5657acae24eaa57c9391e4e52bac55ce571cb6397c33198aaa8cf519c499578381160844bc195feb257209caf35161926a0bbca70503d927240f4abc9160b253236c4139878b16f24dc6df8dc1316d3b3698e8eccb24f252443d8fe0a9735274a5c559fab3e24eac92c40923ad648e2699130b2431c3c82351db8c8224ba8efd1df23b6641aa1dc2752875647e7bb8ef2a917547c133948b31dd40fe49986af207d647637386d12c7d646e5d28bb89be7222c447894aae6b24dc62f91132e69379e6f38df307613ec62f48fb0a96352c449d51d791b2475a9acc41707725962ae3c37306ba571aaedd5db26b162f61ac98bcae5f106cb2658b7883662da825d22d209557ee49c8fcb2bf65802c24c7e90fc6402282ad3b3200261cc7f44dc78cbe45caaded0b524e647bac22d8451259604e7828e971f2a604aa58cfdf296227ac8c6501390f217448095879897612d48b958ff828206e4c7f521f846a4b1a8ecc4132cb13b1649b892d1cca147474191d09d8f1bb47638ec51e8958ce02781bd036d5206a40893eaacf24d484d846b1f4650fc77b4e7b9cf6474ab9fc8272e7d4b1609091bca7b324c42e89756a5db051497651dd85464772a71cef520be538ac1ec9371f2a1224c1e93d8b2230cbcc8850df927e198caf35657a2fe271c8c65333a66624b27e8c2331fa164367008192addf106cb7758b7926e0b84c5b55978976565ab05d60b258d52de49c8fcb296d54a6a948930a11f423cc8658e98236021c8de590fa5aa4cfa73cd5d91cf1467604f809d223324b4357858326a15a965af8b5d175a2ebcb528679223159fe49a846b05c659fac44c939010e6222741ce9722a23a0c77c56278f261e5449992fb2c4d4e967ac893b322b4b4441391eaa8a758dca295547aa8e24cac8cc93b126a07940f38fad03d207ac41399191de6602c49c82a5322a64640f28f9b126a079c77983f903d6209c0f4914b274a312c5e090491266160c82b8b99233a2d2c796893503d2079c0f299191de60a94c878b8517222e945dc972528460fe47cd81eb2296632c96483bf28960f041de83b931d2327441395e7196250dc694906f205e3db491d8f89261a3cd47808fad1aca264c3ca87cd0fb61f5497d91e112562ac49da91172b1e58dc59a8d19216a12a4c3796572db6314c86f8c6f2cea490c65e902924a2334492a9259258a239c25d8d1912661a7483786a70d6a3cd42c19057178224d481b85bd1e46214442f885b044a462c04e95d111322b047a995cd203a559c99596330b1e4762962cfe9258a24c449a921f30f23dc4b608141220624dc8d484cb038656f2962c3f120e54e968b292a7313649cc4955915925e51dc4955919a33a24c40f381e51266160c49a8db132320dcc3bf87950f2624e4c8a92fb2d124ed49ff5919a33a24c4413893503ca079c0f481eb32324e94962892ab23324d4499916511b224e41fc8359319642d4c7e945122de12ec498817b1f5a160cc8c80471b8e370c77b991720e6415404f88d912720d6449a83f9126205ec2c19103008e01546e38dc300a24564c248ef71e6a3c1c0a0972f0992132c96a9101220a115c88791b32d2e0dfcacc9526b23324d449892c51255645649c817b125e11ac01b92cb322a3f2cc8bc92f08d606e490155559a5a496caaa5911854e4642b97d4ab1255595ec1396572e5e64445cc5915b22a4ab40fa81f3296d64560fc81fb296d644e5a58f2d304e2e4c88a965f171e644682b9452b21f07ac499914b24da0dccc875187939a461ac87c93903fe07f48f784091255452e3bf954eb1d307e40fd942ca33b0f8449981eb221217a449a892f08d6160c8a6949b24ea57b47f485f903ca079c7d681e9233a00dcc74914b03f624ecaa798fca33b07a40f281e707da132c2648935126607ac88485e9125e11ac2c1914d293649d4af68fe90bf23eb4779919d2a9e24ea8cec93512720a9478e91c51f9624e415291c5125e04e48ce81d503a63c9ac86c4b9283563a64978935006e63a489691a4b217407c4079650b21324b44098f2eaa631abc79a8f56b1a363444974e6f9b7e370449b82e31f2a0b0423e8f6eaa9324b42c1880f1d2d3dfe7bf893ca6f70fec9bd4f7f8ef61e141b987870b8a209c26784d31266195c34b92fb228e3dfcbc997e723c245b425d892d1e6a55f404e841f29e25d4489e83b1270a37c477b8233044a3c8caa495a31d6a39bc49583ff2a615576aae99079eb2445ac82c50d2a6149b649f882724d95676c36959cb207395482f98f4b20353b417198f512693f26498851b0c7a3ea270ac111024638547e49848b1ff24c488089651ff5421e0f4906a9bdf37946f78224a6b34dd49ac944aaeff107cb7156f985860eec1d75807925e05a4be458af84f25af2c47d29924d9538ea7198669db30d748b24edf927e1e147ae505d85fe41727a1c04b1e85547617f951c9d83227caae4ecf88f2120c4a458b98bb63ec2c26d84d238d58e604e9638a1bb24fc3bf8f5cac4b24d4235803f223963e685a849722e553361b98359280e24e2bcbc84d1a5145868ef949d237139c604f8567044d4f669ec8ef6ac5b142428c8f70a7bb1e2c403871b27ba) (q (ReplayFast.packedGroup 6 0x4f945c75637ac6e3e1a91ad63724693e067c08f86a0ab1e4c82a58b98bd262e28a2d145237d6476c8e8ef4b1b7636c49c559dab3a24ea70ace131c293a8e7338ea29dd33ba47728eef126a3fdc3879354af5f5ebcac04ec59cc63b12c71d57f31c53dce7b99744af5b397cbd64f3d8bd21a9434a8690b303660449959498f1665227d0c09d1f41663e2698932abdf1e2caf75709ae1224fac95d92b127d602ec05893eb04f133c49e589fb13e24faadec8d92b7950fea1f8934a977238ca5d54cd86de5332760cec112753b7e72e8edeb15f62bc49659039cae640a8a5d14b127d614e25d9852ab5f1984ad75043a08624b2b01d603127d62ae41898aaa5db0794976505d81924172c77d51f31dd38967128934a8b3146c9994e799d2e39e2cc8d9a7127e133c49e598d8e2a1e24c3359a7b34e6634cc8945915622f045a58f2d2c6e609ccc78f3d2e4a6664764858332255166a2c999117826634cd3945320965164cc6893d01760baccb6999ea09724b456097ef1f0217c4c89951f0af6412c59a8fb9279a24e4b209534a0972d2c7968ac11f02412cc1399a2a2eb209c8ba5459b31a669c49e83ff33225164a29986b2a3e0dcc5e08b4b1e5a667462597b52f7a24b456089372fde50cc7c085ef2816609c49c998f1e7a5c94ccc904b011660bc59a586b86e65ed44968ac11f02644aa2cc7dd28b16646269893cb31b24f42698932a8b3589ca29591396963cb4c13998f1782644ccd04ec9969624c44968ac3274e3b22ccbc3632be9412eb1b904aa8a72d2c7968f85331e2f0479e972528a66662cd3d9a71266195cccb85e92c6e48d492b8bc115625fbca2c998d332261accd25997b32e58dcabd5997927a2cdca129257334e2f04cce8c4b331e3cf4b929997333266a455889332a3e1aac497826708d600fc32b930f201652449529777040e2cdc1ff80bb325e2b049f2934f054260b4a1659a9b35224cc355892f04ce195c9e6893924ea4824bca82eb254265f4499865724ea24e446f85832bda1f9c8f1866b282965f61ff97dd01e265f47ae893aa41324bc1338ab12c6e2cdc904922d1692601c1039784b3532cdc4968ac3274e2ac49f259a789a624f2ca0d23d3281669679e99972e49668eccc998f33435c9479e5941b2823cf2ccfd77f1271665e5c9965eb33b66747c48bc109a624f2cced99d166e509492b998f2c6e55eacced99d24ae58dc91a59939732412491d599d9eda6674cc99996b33b2e4491e8f891782134c49e599b9f0248d2ccccb93171e4452ccbcbc11f12663ccc8963712662e143269459304d66565cc90493235664e269893cb3232e647b690492475663e7b68b9324794fd67fe93f4b31b24b456193a721c9662e7d380e2ae573cb45c28f6d172248f28c3d187125d5c0eb8181d303aa5caacc4c82730f1661e267893cb30b545c8d25983a936097cbf3597f926217d4cbf59818bea442acbfc93122431abcc785223a4464482be1d7c3126940b656c85ad15ad43fe49590ff205a4792919c5d7206d3bc63528ef0a2434484919597d89360fcaca6c1391dee3e9cca65897b12e0fec9b9597b811651e2cbcc4cf127965de707906aaae34a14ab858b991661aacc5c578f926222ccbc75401a80224bacbad3611de95c5e49680572e2d65ce15f8e2b075965c698f892ea0cf24dc7fb906723a565be428918ab2db133ca38596b9e6a09dc986596992720d64c655575aaea24c2bb1c92d2afe5d8acb3cf590dc2445aae0c5832b81659620d8f1aa313399473086ab0bb63ec2b87c92f054e11acb875523a09259bac7bcc9d12724a14c7b56d5926e24d48898c5f1892508c6368c83278232c46298c692e325b52970c93b11b6209c9708ef913b6548a8fbc92d0a421abc9994e7b9cf6479aa7cd37112615ee6bdc94f92e315d7e11a83bf2ebd5e9699b97a49dcf133c49f52dd8e1e1e4c96e527d8bf244d28dfcf51237d37566ea8ddf20553faeb8c8feb2ac649f2afad5f5313554ee49f87912a753bb60f58f350ce242fa9a8c92d0afa15849a84ef19de23bbc7768ee70c7657348fb562191ee58828c3d1872311658e1b383752a6624e2880c6dd23d21f041e08938af5f24ec2de94970daa3bd2bd0c93b11b25e827fdc9311ff65ebc88053fd9256022c204825d27f954f613390949fa724fc7e989ed2a7965860459090a5cb24ec2df92e4b2bf24ec44f8e4aa30324bc72c8e55113e14348c054ef95b253bc56b595daa3e095c8984e739cee39cc7d4513d925a107c89e595b998a1ef46635959a43a47aacabcc61126e490c92396b128455556a609554b2ab043c026810ab2a74b1c83a995186765b827a5c93708363d2aca7c10f329b00e4071590789a224ca75ec9391d7a2364c83594b89a624caae4c10d2b91641ec83907cb27724d401f846b07fe0bac88e55efabde1dfcc9d9658b29357bc3bf83b3077e24e2ca3c93320025c2aca2c937058a0bcc8bb594392622d2489f95feb2834d94b92593f913e4012bfec93708365ff2b79d6f31261636e7e598db1ded5a2eb459228b27b1f9cb65593b877624e2c7fd8ff126138861628e212cb164e690e84bb09325ca2c9bc2e32fed574e49b86f51166574a922c78b06e65852921d243248a558c636543da87a24b2c9ac9370a5222cc2fa9307126e203c378967723cd55d64599574b267) (ReplayFast.packedGroup 6 0x24ac49a803f08d65894b86918ea51b1abc9468b372c6d3e06ccd8f8116a62cdc5a586af25195f065a4893133323e34be053a9b30e42dac86c13932195ce65cc90492e715386bc393c52ce953a682494e8a71744fcb7b913f17824a849c58b991b9b2e846e4d0492c1d372e65e924d19a2555690c952b2aa94a865c292a0aae355c4a87554bad5e1f14aa54dc582fe61a46e28dcb02f624c4a14892b22da3cd46e496bd925a107cb5e4dcb82f624c40b8817f126624fcc348dc51b9637246e68efb03d6400432b8793127653849d48fe50e32593c9908939327a24aa7f2d86902f624c46e2817f126653846e48dcb1fca54c43ef91fe9fcb61a40b8817b126224fc6e2817f12663bec8008657127653846e68dc91b9607ac9d4882f0f263f94c34817b126237140bf9429125a373479f845d21513f968f68f590dae24e4495993d88b645829d4c82f0f2650a4496871528fa3cfc96e9867275241947ab809d084642a4c9e8275050640ac7f284772c0e24ac71d84bb043612c496d9782a9c305fc499893f1df624ec49b900125ba05fc499893f1df624ec49b90010e321e4c6e6892b2c9e4c8449c845b29c164f6c9e8938a0cb24bc44f90652712605477c4dada4aa55526e2c17f126605c44978dcb1b9237146d88daf1df636b49da893b127e40043c9882f335624e446c972929361b5c81e8ed70cfa24ac34a869d335a52e444f87152ab651f4c0793ff22f60f6c7708f3f1fee607c8ca59ad91b21e4c36b882f125624d49ff93d70fc666b29dac17f02f624c44958dcb1b92371477d986912764ed449f9109125a602c76f883129be3cd420f96bca76b24e49da83fb301d66b64759021292d66ae49593b507f6603a8ddc92b021a46eab30d11f196232e273dc9370de239eaa15c08b285543b679a86ab045138d6cbc97ecb11f623c49f5149926e11f48a454fba7d2512a777cc531ddd63de495892d274e2ac45618bc1125e44fc59a8e3d24424e2c5cc56fd927620a48f55211a4225bf477954efa9de3d02878cc5521e1400e4789002a64f24cc32b9326aae355c4c7b560d86be5832c88d911126945ae707916aa18348a4b7893e92e354b3e967893eacbb24dc459965ca52f1b5494b58699e5205f44979869126139e649685291cf250f2965c92f02d211ac96555d79a6a224469b55b3ab66575c49a9123126d39b673690c129f560cebea97f927814516b1b9943166d584616584b90846584290fd13f1be35e2cb785875846a61d2ccccb4933314cc6aed96f0a80b334465e8f63af0e59d4bfcd56318d15826914966ea94724b421094a29e7324b404e8f38a27324c435785e922713b466ed8ed0ab4f423477957c1adee4ec47c3507192560fec83858199e6a09e48a74f43925a043c7a157859272133c49f978513ca1dec3c284d312664e748a398192f82027413f84cf127e1214ad38057084612ecba895592c125fe47b1940502823e9c49557c1a2e607ac800842300ae133c2698933228e3bec9c097c104fe4c2422c8169090a0bd4ad3805708464cc413f84231be2487c710814522894cc699882bf065a499cb2c57c1b0d624aac0cc4cf127e24e4bc2877b2b4e134c49982f5273a451cb0a8d2904fe32c43bf8cd913ca326c5e08d4302d21214211919b30325744232893b1a3224d462486e1266e5f04ba8809d0976556413f84c9099605a417a95a708464bb4b8098332ff2050471a8f632b723bdcc29905d21455f06837914717324e0459b94251f163594c4f9173170a07accc9904924ae4c247c4991b29265f04b9294232052492c90c925924363c4489990ed1a7634b4a60952b19a232f4bc38eef18a65984b075331a5564cc477b5661974258dc5c6539d904e24eabc2d78512554cc66eb9202aaaf555c8b281eb26615e1649c978505ea05a49ce84cf09a624ccad382c512765f94bb39660af0b133cad3893b29ae428425d95a8ab4f24f41ac893932960dbc49f83732b4e197ca03893aa45b0274998899327e5569e49e83591272652c9c0892f06e20db41b99661268624aab30cef32dfe59f449d5637ac6e5c84b3095a732653d765a5978aad573be496896aab1b3209cc6c893ea6f7022c9bd54159262121420d82c5076a643ec878930abdb3f2c8e3597dacde512cb7852a1a4f64124b0752099ffa54fac97d7212772644aa40cffd2901402e20d8dbb057e62f2c87c3bf0776643a987c41b05c25b8acd4c8032af71f943f059a5ade24ee4914586b84fe027405d810a9fbb05947ee572f926e0b84b9759a3837a06e4b7751f3909621448f95535a5560f0c1e49516ac834c344975101a2023be2c82d90512695d5e49885f72ead63b641398ed12794526165842322915b86b70834320e9586eb929956adc35b84b0d50a7a37e597a8a4c9372292429c779599f926617dcb59504bb2665bc2a29cba11f21644e7c097212cc2569cbc54ec9966a5e2acccd99b16a65984ca18b372f155f3e4978b35227e5f3aa7ccf872dee2cdc89f94f9166965067bc9940b3433e2c8df923d2cbe6682c09d813126d4396ccd90e4aceb3214b3a5083990a420a9e0cc852781490e6419082a8bf517c9215745a8be31baa11d42324853bbea118c6e9e5b3cb45c84ee59e5a2e4a7b6cf2d1ed9495e92b8b90a37f495c5c94f8ba4ae3db29f2d3e51f1548a69f292289f0f)))) (q (q (ReplayFast.packedGroup 6 0x46fc91e8f892e1633644979371126a34a4cc390a72e4a508c68c9067126e4d84b6a92b72afe403c6a18b4b336d5b56cf7893520ce24dc9b0893b1a322f046248b37284a3e2c32b944f251a46fc91e8f89330e429cb9294232e1641bc66c892f26e234a46a1980d1aca42a4b6a8fc11b9a2d2cc99580d899e24f2833d9ef127624d437088272f4234645e08c49166e50947c58657289e4a348df923d1f12661c853972528462e649d4970b20de336449793711a5224ac49e84cf08360bd4cb68d6521521e14833857f2afe3fc4558980d201e326c44d8b4b2f0a40a480e8d4332662b046e6922118a6578cbbe905aa0cf67bc49e970b32da1e1426790a9127624d437088272f4234645e08c49166e50947c58657289e4a348df923d1f12661c853972528464ea447588e719b224bc9b88cb125663f048678b4b2976444483399ef0cae24ec46d88272752513c49a86e12f4223ac47392b3219e52ec80e893d2e16555c495996d0f0a133c8548fc1169635942428d191782312459b94251f164a348df923d1f12661c853972528462e64cc4906f19b224bc0b493711a5232c4c4399a331fe2b048298f352f16440c9578ab11b9a4aec9108d4318a667a4ba293c2a0cf326c814924b2432419c6e6978b2f0a2b02833cd2920de49646b28c492bc632f4668952b298234b469d8d432061670ea8f9964b36f64cccdb4fc1a60e442ab85c935289e67bc32b8583256624ecb858fc1127624d4ce1892e9f835a0cce3c70f101e405cce3882711b6195c936993d1f823fdc7df85231fd216fcac088731096213c8335683899e24f2b85c935125e24ec49b99c3927a1214cf788db0cae209c495944f0b063f4c49c8ed93312671c0b49889338649b4c9e87950f261f54475970b31fe414c79a827f04e60a0488192af2606611480a958107720ef48429682b387133c49e4fd38cae133c7e9544fb3de24ac49e892d289e02ec20f8f1b1272670cb9bd79532d9670e49e892b125a513c05d89353386107c78d95a11271513ece1892d013a09fccf7893b289e673632b9499292a64a42e2926d0f2a1e4cce6544f899e24f2ce1c93b338624b449580bb127a107c78d8939013a09fc89e99ef11b624bc0b486573312661caab944f2f6a05040dc80d501a6089470391a6b38724ec49e99ef0cae670c49799ef0cae24ec41388db127a05a44958ed92e6e00fc20495d72eee4b2cc659916b38724e4267914ab22f645cc6d57379a3240bc561999b166e644c8df892f26e267bc32b97d72dee44547c5923d17825c9491f893b20de24acc128c5f126e34a449e8cb1126a312488994232c625f5492595d7193a5e2465e8cd124aa4964b9b84cf12795cde6b299cb1b9a314cb9a8d432e6d575e267914aaa1b5434aeb8f4933855e266248935126e317c8899788b3e3133cce559ef927a133c49f59ed98964ddacf5cab12f65484695192109b5b24e424282e3321e466c8e08f592b394cc6998966ea523314cb9a528da51a3e12921c93722265cd465897d524864a4465e952b249e36b29d1c93b113e17bc2f893a2b13312e449b98990596106c02a9628a45b09fc91658ff86b2106c8d798ff2dd93ec62e88fb0a14b2b6456b98e70b520484852529199624a42bfcc41b268658a26f3c0971bce4c72948d291197a490cbfc90829b97517ccf090291b9567a6b489844ae6f40c49bf9736a28324b404e841f2281679e3938fbeb3cb1ca47df5711ad225c42cf1c3ff2c89678662f89372f3e673a98ac097077e4052c5bc2bf316d62261fd8359334606f40dc959731124c527f8c5832a3e3fc2aabc36f06e651c2b1ec14b125a58f4bf483732aad5eae35697aab3bf106c7f84ed986d23b62ceecba11f0e6704b7b5755aa3e4ababdccc5518d25ee2813d7d1204d58161ac841f2c094c568058ef6ad8b24bc8d281bf12565b1498a9755012e4fe41f283b0b3b7674cceb9714b3b32ebc11c8bacb3af37046df8e6cb3ab398473195b2b3a739a473595b2b3a336dc6dc8e6c9e7724e41fd893901163cec76059cfaf0e5f44af159cda5f6568c7919700a2eb45d449f59cb927e23c4c9e59c9aa465f0aa4ad6bb2929671e3f694bab38b59bcb8a9228b38734d469b950d275a22449c758e9b1d224aace0d8d52e85548ec9996f12a4566feaf19348b37b4c949a359bbb2d624ba8bdd17b174166e656099129be324bc59a93751be157a649f88ef2bd166de6e696d4b36b08ec8cb59b3a4f63722cd8cfeb19494b8673192e0b35f2d4cc97581f8cae24fa9b4c92d04fe4da26e6cb991b9945ee7c393b92ded5576bc5955d166d66b626991e2aabb5e2c7c68b35155e1804aae54959fd2236ca4a545b8cae516acd5cc492bc54ed6b8c9082b01b24ec370980cb02b0b9c95e5555af3e5382af1cc531ec53736b7b8dcca4a35bdc93d583387b2512aa29cb8d28a54f0e6308c55278660cc6349083197a4944af195549ec75d147b152db927e502ca384e3b927a54e4b6b50a98f0e51c2b7ecfb9228d3ac675896fcaa63448cbc45405ae8a5012c9ec93f104e627a971c82b25c53f6e0f48fdaa5c339ac97052b7b2f23592952c92f12564a9495b8ef2a17f12ec83c90bea52f1c3494b4fe588d60fe4a6a5891b12224d26ebcdcf1bae40aa9edd2292cde312c49a96af27b63d02a1ec6af2879661ecc397e4ae1b) (q (ReplayFast.packedGroup 6 0x3f4cc138827327a214cc3b59879256661c49c83fb06b224f4497816933de24ec46d8fd308fe133c4d2993d10a665645e099ef0cae4b349468b37284a46fc49e893b33e2597cb928fd3099e64f442e886110a635944d28d43330e24e48178c9d125e05a49b8882711b611fc4958cb12b023f7c92f89a50992132c49c8359125e05a40a584b908fe0b2c20d98892c2a670caa093bd26b2467c1de809f08b2119484295c526324b0413286af2eca58cc8ad8e313011497e49b925f265a579438f87232cad497e6249789197a334492f85832566671a92fc939205e32745e094253342317c49b9113248e40a492583fb06b2346466c97b524322b04a9594c124be543c9bf973518a63734bc58b4b0a522ac47f98f7b32164294b7a92b4b2b324d488b846b007e64c47ac844932b2515c0dc92b12bfa44b2966d98712720d6449e892f02d224ec7e984b9125624b4966827f013a132c05d841f0372619489e920733e204441de93f3210a381c8cf5987925e24f4495893b32ce05a4cf7882711b63f4c25c847f0cae4ea4cc3955710a6218442e91eb2cae3f7c2df95d1233e06f40dc81bf037658f489a93f1087610e42248f4d31325fe477d85232a7263cc04d901f083a0ebc7f991170992500a966c3592fd15a0e25484a712913f4ecf7893b104e195c7e9893911b63b6483796830b8a4b3462f892b2e1610248178c9d289e5fbc2f885ef1a8666446948bc1127a32c426799f11aca49b4c9e8fe919b25ed4560999b1f0264bc8df965f2e4a34646e590312746637c95450319a32666c8df965f2e4a17a45a58c4b2c62508c814924b243249648188d3b1a5a5304a958cd1197a5e1cce999d72e2a576caae8dcca553209c2e288db126e3b0495495810e4a1c7ca5d9691109e212c8e952cdb3de24ec46d865733123f4c49c88271db24c54b41892b01161714a27893d3386415c34b92cd2e160b8c24284092fde17a479484cf220e49b4b13996509965fc426480bf1b5a50547798459028a37f4a1f960a9fa75a0ccf7944f2fde17c42f7893d099e4b6ab41d68333de195c49d88db104e3f4c49c8ed912565c2c497893d327624bc01f81692eee4b2cc8b56839fa624e4495970b125e00fcb41951f20e15a0e495970b1fa624e4204893d33de24ec46d8657104e3b64b4197b515823364c7f8937166e5094a27928d237e40bc64e906f125e4dc4cc88d29178232c426799f11aca597c68c97251a86372c6e68ab12e795a0ec7f944f33de195c2c192b3126e513c49d99ef2d06671ac7fc93b33de236c32b99891fa624e4413970b125624bc01f893d08d605a4a2799c331125154966961331fd3f4e7e999ef1276236cb85892b125e00fc49e846b02d2195ccc48e3506e60ffc17584cb0992099cb624fd3b3de24ec41388db127a5c2ca27865712563f4c370901d2a3e15ec2bf99792f26555c76f92db2f7a5e4497287270e46212cbf5501dae1624f449599ef289e24bc7e982eb1276209c37097a119b234648378b37284a4dc4cc88d290cae2f0494692b3330e4ea4aab91bf1732597c47388eb33c65c948678ac129764074c0699ef1276209c37097a10cae236c9d488eb289e4acc47390cf2976444480e893d125624bcb85846b1fa60bacaab99e315822f049468b37284a46fccc3965f2e4a2e64cc48cd91a3241bc01f9371332234a465884cf32da359485487851f822d2cbc58dcd28be3d8c49e892f02d2668c9014f63993640a4925921924b2350c8188d3b1a5a5304a958cd1197a3d8c62a8ab12441603649b8c5f26c2444c923980d1aca42a47e08d4316965e2c6e6979f248631545589220ae175c2ccf78ff1127224ac49d906f104e236ca2789351e7624dca19911318be40bc64e8d43189234a432b8bc1127a32c426799f12fde3b646b2926d0bde17a47f48b4b19b2664c1fd8f892f6a491c56090291f02492cc978ee52cbe5c94bc48cbd19a254ac7909259206234ec6968d1929813d1637587571e893cee7f88939289e67bcb858697126a195c495893d338640fc49d9107b3de209c46d893d090a24e432b892b32d6441c76c84cb0992643c79d59c38b06670a7f8d70b126a513ccf7893d27023fc2cc9cf6d33253fc649b93612a8e133c85450679e7e62f2b85d70b19b22cdca128f8b189224d4a278d2933de195c5e08cb1251a46fc91e8f89127641bc8338939193a40bc68c8ff1126e317c88992472052492c90c925932f24adcce590a72e4a5e2465e8cd12a5653046968d3b1a8640c2b9ec8272f163dec5a58ad915ae639c88588b30c4a5cf27f8cd192e1624f4833893906b224ac1fd97b5158240bc64e893b20de67bc4138bc118922cdca128f8b0cae513c94691bf247a3e2466c892f26e224d46948cb1099e106c17a99f11aca64f47f890a711ce23ac9599725284640a4925921924b24b845a5910b2c262ac46a186250c521a6481892e91a7634b4a60952b19a232f4af197871b9a58c47bd8c6115b22b5cc73973ca5c334a449d906f1a325c2c66c9067127240bc6588c9d1782312459b94251f1667bc32b944f251a46fc91e8f89127a0d6449599f1214e5c94a1190292496486492c84cf1aca0fecbda8ac1125e4dc4bc58dcd2bc632f4668952b298234b469d8d4320615cf6b9e92e12b31419e49d906f1782312459b94251f1667bc32b944f251a) (ReplayFast.packedGroup 6 0x552c94157bfaf7e399c94057b998be5ee2bdfcc9b12725444bdf928198be4a0449b56dbadb641a27a7d0d113723d3a862d427218936b687899b11971589e49b847b066645e2883d3b52fa23faa8a0d7192fa2412a841d6e52fa266c2877cc9d2dc940d6817924cad0b41d47449684a2f743948bd5633a4a258caa84d509206955065c295409ee73dcc9118c5521dd400e72c8e5d2005496e91a925b228966beccc999b335d608e69e9822a49f34ecc11574598aa5d1290dcd4324355f56bea924ea7834f049275029a052493a925d7d5249544569e0924aa49b4f049264f879f0e4452b7bd6f722293fae7f59082a0973fac6535719ae32329acd9d49b04ba4782c64d8c9125547e679a81a923f149fe93f9026a9f353e4cd94fc59f8a24c2aa0d4f92a81637ec6f8938a183430482552a1a9f24a82820d0411259481e903893ead3b5a7449f54318e2e50c28c8d19112656696cd2968a9b5f36bc8a054f9a1ca53e293dd0e516963e34a7c927b1261569691f95a4a7735c94ca095a4a4f749ec9dc93e4b2634c14c985035a06a3bd2861cb5d16be5dcc86151d3927e233c47491689d9b43b47665461828651829bacc5f26ea24daaaed29728254aa620d9044b1b765a4c6d58df8106079cc0b5899927e1e3c4179728a6eb4dd4813540598aa50128d5c33323555f06be09898a7470a94a9655bb809e56ea872d0e5228940c69658ef6a96f24e41ac94b69b971a944a5504b92622d2c825592fa05e5e8aaf5c2c92bd5529679384b129494d66658902f26914d4649886ab125a4d449ac52a1a5424dc49bf4f81897208841d5504ba6e2412a81ac5d5206963ce49f98f322dd513e81797a2a8a3514449f56ed897211f416598bb2dd9396e72d8e551bed62960a098a4ae1724fc477882711b21decb9458f393d6459aa96c3632a59449649c88d9224960a6ceb9828aff30b2cc5d54659f0e2e82b52d8d731aa62f2991d6871f796186a889861264566cecd9913f2d4a2cdca32537d996240bc9be589997425752991d28526454fc68179774b14b04e4c525817adf6471cc0b91eeaf575eac496563da2064cca9a2c8792689555e9c08b369c0f36dc6df92eb13065a7a9f9c27703c64c22c14d9d13052546a903c6650f2245baa7dcb8517324124a7d966ea27b32c49a453e9a7d24f92afec4b925d560fe0e6983ea8af24dc244805505ee3d2a9bfcb85166a4f949bf50a5b3b2583a9bfd0492c1d543ea259738a45732e4ce896e4a45f48bc9158c9b205e3dd2af7c2bf2bdd671e5cc9049277a5d6a8fcd10323f157961218f26a033157c80c561586e61decb0a569d91a25a72cbad9752ab16026bc394e133ae6744b32960ea77b2d249de8930b2fb2e149b7968d33b265f2718cc5f126e5c94b1899cf33b2583ab19d0491f214d66cbf978ea77b24bc59a913f20955ee6bdc8ca4b2eb12ec25a90b69f9f24c44598fcf32e94ea694c93a8a8a3209ca2853299a3e4ca2aa0cdc933664ec49f2502798be24dc8138f40b38741bca6050038de23ee44599002a5035444c2b936f25024a0ac44c9310bb622cc29486b91ff144a6498851f2251451691a9144a41724fc3c9920aa4bf3b94b2f4f659a76347469594c11ec967c664d9788a52324e404383bf238159ae19a966aad8724b420f96c2af735ee4948549596ba2d7ca85944b03965252946c397238d408e7849022ad6f5adc7ba52cd88460274caa5465a7ca583aa8ad3d52a2a5192b1fc7af2c7d3f1696a8fc51f95656649c8f271c6647027a4cf491df1496e92d9636b39b0a8c77b54fbade253eccd25781af023c3cb2454318b0250c2908cf2b22f952561e983d71291551e9418f74a94724b405d94a2a4b74ee4aff59d599726754b7250e5b2264ee487259efb3de24ea774cd1d1dd13ca60bb8f292fcd569662f8937248e5f44a115735926a3124b9a522fa45e333cad24f75999a3dd2aa9d55324b54ca6aa98d2ea983530492d4ee9a98234bab70ccbf19a5493e65e924ea47732f46694f8b9f1648ea7bccf79247548f67c5923c9edb3db491e521b9aca486a899cd6522654576a4e915cb3d367a44964e799cf224c2c26d84d12713f067e089329fcb0ba47f256fdadfa24fa9fad3f5127d4826904893ea903520449f51419b624502a1ed43d125950aea158938b2a36544b70500b9b82402a775ceeb1dd15eb672d97acb16f62dc49b581586c660527edcfdb127d3f767ee8932a7cb3e1c9f24edf9cb23b7ac81c587320556be72d95aeaaab5554cf04f87ac6e3e1a864c35721915c8612e937ab36b06ec1328273022e66d2c35c41f30d567becf7893ca1cb4394b90557b8ffe55ea758d02924993f4e9c283ff32094a4649a8c49252167becf784cf127e195c46d98d931b961461979850ae6b314cb9a8ca4a323160c356930cb0db61b48cd5375a6ea4f6a995cf5926564642c13c4cf327958062049600b3df67bc269893cb0ef5e349145987a8f624b2cf7c93d33de24eccc3987712723dfccb65877b30e67bcc3b9827126a24ec2e2882711b624f47e9847f12565fbc79484cf24da64f44298eb123d64ca4aa38f59226a3bf48b09538b0ef661ccf7893b127a61dc4959827126a102449e8fd3286e24b404e827f330e67bc49d882711b6195c76c97b52932525490899ccb0ef24e47bf996cb04f24eccc3889f33de))) (q (ReplayFast.packedGroup 6 0x66649b28b49126224bc59a913f2f1658ca89bc137264a038aa26d2c52085660e558976ea72f0bfc0bd9396ac0b4504b6e5473a6fe4a04c6a934ea40b0d6490280bb28e65812b6cd63726765b645c299833265482eb7596c924155f76bee944d226d4eb69c08b48a58b00e4962529b821e00e4133941f27aa4e149eb4df38bd237caa83c9332a0e4f3298bcf2b125e099c98b929a9be717e4be4502d925e11ac01f91a0aff75fec81696491be62224bc650a59892317c6588c9b2f1240a490c925924363c44899924f2cf254ac85293aca88b24bc1338935007e11acc6894452152480a8f2c0bb07f64792b21c92d274e590c561954130b2660ecf78b48aeef4df4bbb53e9966e4fa44974f8f92765604a5c8f8eaf0b377cbc259779c1265daa3bc08b04d612a410859efa5c267bc4995499899e24f2ccfd6e92d614456aaa95632f0d5ac69da96b11fd54f1692593c52229487e5a4921f12615cde2c394d2a62f26248d05411a8224c5c1b992e1126665b449e541192720d6498b5129a2525042890d35927595dde92c9776b0c36184b6e5317927a24d498b912125c224cccf78931099e24fc32b9737125a667ccc092daae6f4b84b9b8932ad2f5a5c73c512187fe4b8449999ef1262547c267893f28e25e543c387852aa224b4abf9307224224da905d34924b254acbbbd21b2cf25ddc78855d5a5c224cccf78b49166e2b04bc5999912622f04aea4e85926217dc74253ada6ee32c49d6554baa965e8a98bd317127957565cc95d4a62f4c5c970893333de24c490589392932621c49686af126a0b8c2048657241e24bc01f8fa328ee24ecc4882a5201e209c267982724ea660ca4084bb0bf24c5498797552da94c5e267893ea41f4b8449999ef30b624c2a4cc9391fb64b8449999ef1262482c49c94991276403c49a82e328ee483c32b88db32524c5498b892d297e0dfcac196131ffe38d2a4cc939125e3f6c970893333de24c432b99792932511c7ea520fa5c224cc49c8fdb28b624ea98bd2e11266160ccf789310d5e24d417184090cae4c5c9079613125e17e4a4d803f1f465c3ca3b520b927a24e47ed89392416133c49a82eb19b24b84499865708123274cc88c4b33de2d244988bc112763464837882711b664f4ce598dd173232c4bda892d15821abcccc8ab130b6497c4978b372e4a00fc88b846b312264cccee94231eb20a94cc198331c6217e490c93592a56530490d8f112266493cb3c92771e6247aa905c93b32f2482acc1c92f007e4b8449999ef12621abc20497e72e62660c7cc944d2c2e4c14b87520ba5c224cccf7893107e2482c4978939279a24d2905c9330cae482c46d946f293216143ee93eaaf0b374419659b7add2378ecd896b12dc95c8606197209bcb0f441d68de51bc6038aaa8c3730efe5542b6ac935222e00fcb8751a383be468a970c4d312793ece7d98934a77724ec41793baa56f04f4a3d4f3b90a645fa7f8cf5921f1552eaa58cc6a89f24e464e96e5289d490ea26912ca4575ee4b6e4f49a71e3d229d6d80d1cc648eab17c47709020c7418d962ea03324b4a8690192759619604e98649fab3f547f497eca7cb57448d9571b8ac6538a90fc92f166a487a9f4d60f27d25c6cb074f7d926218f47be52cd817209e4966571ba5025c6c9f25779821e5de291dccb1193624e49a4923b24565baabbcc03b066a5de27b1d06f249d42a67d6912cb01b326caf1937733ab326c49c93492476675483657ebaf164a02a32d145169224c47c69464a763512416290e0abab6774aea571bb1ce5c6aaf8d5f12cb15196a3293b12db143065a4978b2d16639c86059ddb3ba4d74b6c5959810e0f54cac57a9925a203cbd44f6f88fa0b2c7b75959823247f2b70cfcd12595b76658902f2db9598649a89390efe610482f8ec2aeeb5dd4b3096e0ade33e34b7854af811652bc2539958af372b0459a978b1be25bc2ce0c24330516776560991333ba24b2b78cac1125a5bc4ce099a4ac430f04b1057b199365ec2b69cc9b18c2312c9bb96e519725e8cb69979aafeb027449b84232fe9608e8178cb1276a4d64a958f212dca608a972cc5f2f3e546ab73d8a51ded5b16a8896c4b2fb65f499896e6af231e1c3c2978e9b5b578c814921924b2486c7889133249e36b4b3c501dadca4cc6ceb99d32cca4cc2b26d5b930a5608e65c95112e75652604a9948ae775cec92e921b30463c429b5cd291ec95dde92791329e2b23ac78a5823a266493cc11977726d55efe64d97b919725efa7b2d73b127634648378f64afeb5fd4b269076afeb24dc02697f4ad8b3ba4927573daa5663feb3c924eaf33407cbcc5917aca63bdabd8d349247665f4bd85777a0de346a7b6cf2d1ed950fe7728f6ca82b66bc7725281a4a23722b32d9d733a25992ce7d745339d43be658902f2a36448c925544fa50a4fc4a27511fa6924fc488f90ee9fa305047e8970103d66622bdfcc9b2f7d45c64049170ada765f4b6953c1879641d26d6d52b269248eccbe8dac9f172e648248f8aaba724dc40395d2aa37317c49b911524965f46be89376a20f317c49b96e9220d5296a818359294a546a6e6c3851939418e88a924b26ee53f4a8190632c1d416682c8930b06740a4a3695e3198a331c9b798331b9966c687899b0a49b4934af093c0aa97317c49b8c9b12725e8cbcd8cc526de) (q (ReplayFast.packedGroup 6 0x67bc4c981eb0b06099c045893b02d24ac41de83b91f9604e40a0820b216a4a9c94596d108f23b3c96091971fa2027c70a56d1828204e41dc83bd02d24c64b688e5332d65f4a87ad1c51c2e0f9cb2c5025abda4fac1f6901b33de5244495908d311624b4133808b1276209c26483fb09960fbc2698169126e121420d900b204a013c83a970503d6428c16298bd2cb245e409c8141314a082c953928b1c824c62812c937090a67bc812994532a2428c87a528b8d5e4a2cc755705842a425409b8fcb317a3bcc70b91c4abdb4fac1f6901b33de24acc45892d04ce24ec41384cb07de134c0b4996711b257b4b828db7037a5becae08937270260d2b7dc4c912560fec0458935222e64642359685070a5beab82c92b33de406c9f5970504ce022c49d8139310a5da48a5570587da622c49695ed0efe24ecb3e97052dde5d42b82d9ef1256134c13391172c2e64641c281391bd560d6c1a979cabdb24acc9d900b2ea3570449b588b9256099c045893b07f602ec20f84cf013a653cc45975121a66302c45c09d04fe67bc133808b127641d4be58ef702723f4485a820aa037133c495901b1272197c47883ed3116197c478893b2bda63cac45c92d30c667bc133893901160fec05d994f238e3f2c09c9592abdb1f6c3e695ed1256406c49c83fb01160fb4c45901b1272197c4789862b117622cb5f91c71eb238ac958979d2ba25c141f89070af3b099c0b490992f3957b632f92e12321406e32f88f10efe133cc79893aa923133c495951d125a4d0c49b9491125603049cb8efb07da04e449d901b2e3e23c432f893928ba61bc04595eca03704e4495951d125a4d0c49b80c1272e0fb4269901b323207ec0fc95c12bda24e280dc93b027224ac060939700663bec13383e1203652e48dc501bb2763bdc80d9799105e4004a2e5491ac2e570497a8938a03767bc77b8deb2f32381c85a9989203645a29f5c93b27d607a40f5992aa7d74fac267893b0dea24ac49f992b0f164f74331866520024b7c9909116a063099c0b48935206204e4a485031926a64ec81858839d26620c81e577da972585a9f5d3eb2efa24ea9f5c92b33de099c49d8dbf125624dc9f5878b11de67bc133901132c624ac01f83ff08d64d0ccf7826702d24bbcc4b892b07fe00fc977846b05ea099cc9d832f29725d4ca3c82a127fd625e95581932406534409c93811de63e547f28938b2c7133c49f5011926a209ca5c90952022133c05f970b2e5224e4cb19896a02324accf7893726864faca5c947904ce0bd477984cf2e1624e41fd8f9b315a47bc02794cb1c2e4042bbed0b5099e560eac1893e9b7f36dc6de8dbf1bd54fae267893eac2f24d401f993b2822099c23584d302d2064c95593cf03d23e66c8c893ea13f097484f597d970a65f2718c92d15864e9c87257d3afa624bac19c5bd21f15f4ea8b97d2ac03580449c5937926e1214c9b53f7926a0b8c9fb4ddb9bb6377c071523ba6b248eacf8c935126e444c62f8c49196258c492597d5205e67c2ceed8412866502a90bd4af12713c7e78f9216b323134c49e4fd5ab3638acade4f1591623c52724c939094e084472491c6a88f233c49f55ed87f657b2ae3c78b127d5d56baa893f1272618cae391c69c6b24fc32f8dc72b8e566aac1c78b2e115d5649c84a306ba471ab31c93b104e598ac6dc93907f26354c6b835931b5520649f916922ca07acbccc4bb11e2381ac1bd13f126160ae5c2982aaee31014bb8983723795f4e842919ead336764b074ebf9d7e525aaa4c931116624b429486af2a9244e2b78cac12de14ce699c98e2b0575b9499899b6a7d32d2459b978b333224c45c2904927d162e6cd790e51696639c29498b8ab7756ec77b4f19926a24ec44f959f29ca170478c51c9aeb655526e3cdc7127d579649f98c32e115f4649f87950cca45baa29d04917322e14ccd9257332a514a6fbc93f104e3fa41fd8df722d24c848eb5675af0e59d4ab197d0a7734d949dc4dc791e2371ab8fc93f0cbe23c43bf98f2a7cf227c7e493e69beb04d46fa971eb1a324bc23598d09c07380c6ff9564a1ab24ac49e90d511e2197caf2813930c6564aaf2d5e5126224bc2f486ab0cbe648c8e4951f32c965e62288fe0a1ab4354413893aa1ab4354267893ca1ab23c486a893aa3934724413893aa8bb4a643ca98f2af4b526c13397a4a39324ac478865f30de5794498808b2392517412e825528815176af28931239223c432f986f28ba17a449781392b25517632f95e5126251748e4808b11e261bc355916d32f260ac7f496991fbe563a8e4c65f11e24b84a4c960328ba45cc3c987951fd219bc98391c8a967380c6ff820aabcb24acaf2892d00ae108ca5955e59256197ccf7808b2bca1ab42c191e311e25f4cc31d86330dd5f4e11982110416078c09c9191125d579649e83fb33de022c356865f11e265941ac84d3099e547c26584c923c64c34497909902724e74232914730de57948e351e3a93609748f14e059c0a5f4aa21d4432f32456ac2cd91312622d2489f97eaaf4b53dc4974ed995623e32a75d8b5317653aaa29d91328a55796af2820ab19724e420482a73196475c76c5385a70a0fecbd28938ad7f24e41fd942ca73f3bd49cf96beafa7382c1055857b0ae5b74be950a9926a24ec46c889f2f4b24ec49a86e12f4958ce5c2999b24ae) (ReplayFast.packedGroup 6 0x2b04ccd901b3332429c5a4943f20922e645c2933b1f2248fc498911932ae19943318c61126e24b41f78cb120165dcc20d8359205e134c9a796ed178234a4b07882720de4284b3e979f278a4abcb7795671cda3c0cc3a97392dd2667c91d925524b2486c7889133249e59e49be97192d5e3124235966b070a3e3c427885110965d5c96f4ded870a37b2c3acab11f1942bebe3892b099e24fc68c893b0cae197c0f5826721366534560999b203666648538b49287e41245cc8b8526763e4491f89312232655c630893707de327485797c71256133c49f893b0cae07ac13383fb0cca406c498994d223224dc49683ef101642cc80092992a7e663485a9874a15f32c4805841b06b240bc269934f2dda51b45e08d292c1e41bcaaa935924aa496490d8f112266493cb3c937d336e59bc558968aa55f4c5411a84bb2f055dce8058b5d16be635cbb9944b03c25bbc83a809732b212dc4a45875b0ea559abe3d01b1262653449684cf127e5f1c269928aaf8f134cca6901b099e24fc4958931125a446449b97c70976160c35792af229a42bc8b288ef278224ac267893f203624c4ca69119125a160c3579545126e5f1c25d914d215e459447788eb1db63b4c85a930d10065b5423b84812c46423449d927311b2563cb5f89391fbe3d641fd8359262a1324acd94451e4e3c2ca3a56d5899e24fc495901b126265344969119126e5f1c1f790af22ca23bc25d841b2daa133c49f88d912755b5649c96d531760b1449d83fb216a1abc2c192af11b649ccac9813729055b5680d8931329a446449b8359262a24ac1fd84cf127e24b42c1914d0d5e4c34aa292af2daa24ec46d9490a783457cb1190b5127649cc46c958f127204e41fd92c52ddd588e498858322ca19b48a65483a64a4dca857c9ed127d5f1ec79893aa51f662449d594db29a107c49580bb099e24fc80d893104ce134c9d8907d12720fec1ac808b329e382c94787930f161e543ee9307229a5f1c79a86ab2d2a662449d528f899e6534bf656958176099c1fd808b329e107c1ac809d2d2a428c019980ea8c312e4a304e0b9272022c133809d127e621449d8fcb26be3bdcac198c0a0fb24ac84693b1260a099c05d893f07de1dfcbf695ed0cbe198c332907d1c1624fc20f892b211a4ec43bf94712fda57b483e86650cc6099c04e80bb20be4a3c85793611066520c49b916921c255dc25d8137075a56a4b03821507ba588cca793c0a15f24fc3bf841f125642349d894712fda57b483e928f0cca198c133809d0176406c4989001296a4c1c77d8ef3026e085485780bb253542be83a893b29ae59f485783dd06b24f84b11913b07965dec49b4e0b926a11ac1ff803f2b92382c49a803f08d657b449f8e59106648548b489370976438483f8233256d382e8008efb1de653448968e011c16594cc9c947aa0fb24accb3893aa83f07ac32f95b6a76324ac49f83ef06da4ec43bf97ed283e5274045907d1256659c49d507da0fa572c70b893b29ae59f4ad453b1a7620db4495908d09a6099c04e841f017624fc80d893112720fec045893b329e673449c8db11e021e2c3ca87dd1e2e4c1c83a97050cae64a4876988cb39b5fb4c428fcb26be67348e0541f8efe3c04495826701760fbc80d89310cc61994c429001296a4c1ca0f8267013a107c05d83fb329e3f2c9af8ef72bf20aecc9c9542a83f507c3bf892b04ce107c05d98830efe0db4495993b12760aec3f3905f2b0e4494aad94270f4a5962c41cef712764d7ccb383d131054ec61b68db51e0224ac84684d3013a107c05d893f203624c40f593b1127e1dfcaf653b1927224eccc495ed0f161e543ea87dd2516581c9d893071e7e385c49b932f222e22ccbef594d9256133c49f994d12754fae495893f1276653685a80bb11b649cc46c893904ce0fec1ac959331fa3f54ca65491a16a52e47ea90e32b1d40960b880c12735406e80d84cf127d4e5e0609396a03724eccf7901b1256409449c877f292242d4af6967d27d604e4a9e95372972585c49653eba0364fac495902512721dfca4890b52bda59f47039967104e0fbc1f682672fd260d49f5892b07da409449c877f2cfa5fa4a4890b51b7664ec74995c1079642f449b58359dee60d49c089372b8224d4b0b83ff040a5c32c1ad2ab04ce05a4c1a5491a04a24e43bf93eb20365244495908d09a60fb449d88272cfa659c46c90871fbe04e409b961d2fd23bccaf68f1f32760aec74995c10796596c49b4f1f8b0624e446c882723d621d443c92610efe59f4cf782671bd6381c78181bd00724b4478f979d1d3624dc300889d0fc6405c95f9300a10f1dfcb3e892b33de099c843823313265fa4bbe820ca10f41ac84381eb229557b60f581e92fd94096495902504ce022c1fd83f126e5409681295ed27d60fb480d99ef292224acc45892d04ce022c26483fb21ea42547248fcb238a3d6470a86630cca4854be9892b07f667bc0458267302e423410183e72e095f4eb3897d32b1a4762be9c4cb125667bc1338169042a585c11894332fa53856af683ed12560feccf793eb0116099c87a90951f964714c0b893b104e618cacb97991dee0f9cc9656d1877a471a7b5c1bd04ce119484292c12b723daa958cdbb1b725dc287ad3eb07da406ca48892b311624b4812880f2bda24ec41384c907f6132c26990a321ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a488193909baf547c1fd808b26e60974499858326c624b49ea841f1bad3c663ee8f191c320fec1ac8fdb127656f4a1596e1259e1f7c3e89081125e641486e542ba8565fb270cc9392dc24b3c3ef87d1210224bc49d990521b93c6678c858325c224ca78ccf191c2e38648a884bb125a56a44778ee69e3342044978f5922a212ec87d8583125a3c649aa99ef25c2133c34b8931127e53dcc2d8f352d7a027420f83e107da388c83b81f703fa428c6e1910ca6ab3d649aa893aa1f7134c4994f19a16a4b3cb7087dd1f9a161c49d8f19254e4a647ed4f198fbe1f448408f19125d617611a935f2f960f447494e239c4661729aad2cf0fbe1f44840892f26aa5b8449a889f21f645f486e89391fb64b3c49a94b922a223c4795908d07de12ec3ee951f210224bc49c83fb06b24decb9093d531fa471ca4d826b04c624cc71c83bb077a160c2c2892d2532617c26584cf22ca079485189491da62354af98dc523623c3c49880530bd224dc8b687591dc6372a86ec4cf21b95b862c2857d2dc14b3e8a884bb0fba420449783ff099e24fc47889ed2fda42d449d88d9259e49cc8eb8939282e52dc7ac82a5211a08ccc398233026a37fc77993ff27fa07c4cc35873841641ac12e90a312663bec6e293fd1b5e161449689311fb261ccc63541787fe547ca0b94891259505ea8f858312660974a0b53fdaa3e160c9fe8932a913043ca4457a584ba5e928a8c4cf22a21f748b7893f0b0a161c7dc515189a624ca7b3d2851ecd41f69bb982aa91b043ca465081a102134c4995081a10241f4495893507fe3e8ca0884cf127e454449d8827329e420483e892b126a0ffc7d194113276133c8a8893f1276514483a882704ce00fc235994d013e0fbc0f58e51216a560c8b484bb211a55641139305321a5bbc9cd594fafda553c85a927312723a2ca5b508187e24202985d0b52b7a386c98550819276133c49f9151329a49b4a289081099e24fc413892b2972653c496994d203624c41fd974d21be5c6c2fb93aaae9b24ac8a884cf127e52e4413926d1d160fec133907d20165d347429075007246e2840c93921025c2c74a8e871ec215ac9348f5eae9b41f449583fb04ce4dccb774e8b84ce04e4c4292a72b253a1625d92d703d65e0a83ed94f125a406c49889370a52203c35785832ce6133c49f9151329a24ac83e82671d0a3a2cba68f071d4a490cae08ff3324224e479f929301164b141f3943aa487406c49885e9329e24b435785832a8a24ac13383ef126a11ac1ff803f24060fc4921574db29e24b4ca68e85203624c435784cf127e160c743907d126e5ea48a8892b2e9a473c49a87cf007e24ec1f890711d793a1680d8931329e24b43578583126e5ea4407907d1d0a133c49f994720fa653c496901b126224dc29486af326a3a92ca3d1cf0e32134cca351cf925a24dc294880f239e479c75c8e82a877158cc5e507d926e406c4598930b303198ccc053af82e24eba9d5c56321be538c82f93e12755377e49a9117327611ac01f82a5221e428c7798ddf026e59c2ca7d94f099e24faca7c4cf329e24ec46c907c9c9f394c727943ab29f133c49c8359083e24e449580bb04ce0fec045994f22a24fac70597eca2a324ac1b99151017663a4746877f117e22ec49c83fb0116107c133994f1c153a36267893eb1d363a44959151329a3a343ee901b12621dfc3c9878b12724c1c26784d33246453479a86ab27d64ec49479694b1d3133c49f5151a03624c4496915131d2134c94558e9899e24fa8a8d01b12626534746809f12564544267893ea2a324b435787db0fba1f541b9877f0f261e2c33189392002638c1fd808b0a423cac133988522a241c4c7492c507d2630477b594da03624c4267893f329a5f1c33198310faa42cc7f45831927624ac267893f2f8e195c1339831310a527484d813903d608cc83590b523be3c1c49c8665203624c4ca6892d0d5e160ccb38ebd0f9e1f2c859939922be400494c8e9f1d7647b2c18d09b127224ac267893f2f8e195c3328663329a24b42c1983122323c24c9d893b0fce417c84091252d9666a41e590d31dae1f1c3e492711ebd4466267893f2f8e195c495909b127260c480d8931329a446449b81eb125a1abc2c183ef27361f9c754893904ce24b46db8f05010a08d4b2a80971bd624ec7ef90b532ce44941e891fd0236456c413851b2fb53aa677b8ea911b224ea754c93b07de406c498994d223224dc20d892b00723c0c267893f2f8e198c332905f213624e43f3908d04ce24b4cb391252d96209c75499152c3255dc16293393095586649898bb220a586499c9501227158668d0961921d164567ef9914aff324dc23e97f8a73724fc32b908d1272099c0f58935222e11ac1ff803f1eb23e8c8c7907f1bd6595404b90b5127604dc9cd8efb1de659f4aac539b927e195c0f59655026e24ec846841b04ce199480092991e0245a49828ef3264a12ec9cd903d062e3792c18c92b099e24fcbe3865704ce199433181eb203624c4ca69119126e24b43578583101660c4859915f126a400423583ff007e3c0483f80852caa046c89b509b9256133c49f97c70cae099c332866303d6406c498994d223224dc496909b215e5dccc189117327659fc6f65773899e24fcbe3892b127642bc46c8d190cae132432f81eb04ce426ccb083fb329a) (ReplayFast.packedGroup 6 0x198c332967703d6132c84683ef21b642044979495221e42d468c893b127240bccf7808b07f63274407994b09a624cc72595e70cc61994b3b84cf21022cd4a128b8524ae665491e8bc12e4a48fc8248b9921b624bc80b882720de560c65890c9097612e46fb8d290be250cc2918f71126a312c7959969284658dca25946d2676583caf1935924aa496490d8f112266493cb3c937d33625ce4c998b4b28ce533c34e86110c2a4434b89918aa19324ec725994b09a624cc840892f127212a4a4a835901160fec40795e70cc61994b3b81eb099642341f790db21924584ca584d3210224bc7258dbb1b7224e425484a701160fec40789332bce198c332967703d6132c1f790db0f263fa497d94330a463dc449a8f2b28fe455c98e8e890402463cbb8909ca2c3458449c84a9094e0d6404583fb0cc61994b3b83ef04620804958900125ba4c8449a8f1d08c652ba8b0d31d22c224e478092dd26423bcc49a91c51e3a37e41dc846321fa50828b0d00125f6148c7b88f2b22ad432649c83fb101e652c26989331c96579c33181eb21b6420449790c91fd250cc291893532d241d48b0969ea193392c41390b5292a24e41fd880f2bce07ac267994b09a624cc86d9081125e5ca48648e4b329624e425484a706b2022c1fd95e703d6132c84683ef1e024b749908ef3126a47146fc99692c020ee496a90fd20ea04d4a1091ad213a39048c950c9a00250cc291893532d241d48b090bea21f471c8f783bd07760ee47ac92150be250cc2918f71126a3cacc4d8ef3291e3bdca3f909d20fe443c8648fbea56324e41fd90db210224bc2f894330a463dc449a94cb1e56463c958909ca2af24e41fd90db013e02748ab812107e24f528b0d31d1e6a4c0aa4ac93906b20fecca584d31266392caf386630cca07ac2678efb272e4a648008fe9292a42d425384a92e524b749908935238a4584cb483b908c64b0485f54959272022c99091eeabcf133caf3914b1275579e725893b104e133ccf7994b09a624ccaf38cb1127240bc1ac808b07f632747259081125e436ccb5930d166a50945c29257332a48f45e09725247e132c1f79049173224eca4a8db91b82635498482330282499499d960f28be51b4c8c80bb013a13247e882252b36475c25d839925ae4b547ac97d10f9a1e4c97d99b323ca63246d786af01da46a26d7cdaf31a64c2c95e993f126964668248bc1170a420459a892f24ca4cecb0781e5127641bc4998d192bce32c449c902f06b2022c1fd8c9d21b64c34846892d15826464357903722262d2c1e08ab12a463d14ba29715222a3dcc9ac96e524aa4df465c94c124363c44899924f2cf23ba46948f7525063d048138c4931263f5aa4ac4cf2bce24e41ac83fb07ce525404e98c11f4e61acbaf9486a92b13241f899ef3296134c4999081125e346426795e7196224e4817808b07f6327472590db32d64c3459a9425170a495ccca923d17825c9491f84cb173224b456086af206e644c5a583bf292a4cecbc58e6d2e723724ba2945f222a492c9ac925507764d3c1df8e6d292a4b547e583b9077a2d2c658902f33de022c8248b85166a24bc55893731ee6526c13196e51e523b3c9be8cb91f8a4f2c9b590272a8d410649680bb1f4e410281bc93b12720d6449991c5238e5d54acd8f59254e525c3ed87930f2a214497d903723c24e7c30a861120f5652e7259081125e652c7a184d1320e197c8c84f43b31e392cca5893b11e2436c840892f0cbe1ab4b8f919131e6478c49c80c30fb61e4c3ca83fb01164becc6496bb2d81652e725893b099e67bc496994b0cbe420449790db04fe02ec7a188f12e3e63cc49c87db0f261e541fd808b25f6648c84f86ab31921e4c3ca92fb1272197c47896bb2eaa618c7f48fcb1ee2440cc274e4b899e24fac76d8ed1c9541968328c4aacc30ffc1fd9660a1b7436c2c184d31265436e26790db12753ee649f8fb92a7d436e4968fcd21f6436c7478587127e4004331865f1e3207ac3ee87df0fa252141fd83590116375cc2f893f2532236436b963f3131617eac190b52b363f54c7e839f30bd521649f8939290a23643d39898a1b724ec4968fcd0b0e43ec74787dd0fbe420449784cf127e400494c90db1d8624b49d387dd1f9a24ec2c390fb1d1e133cc478b8520925b845a486831782420459a892f126244fc5618ab1127e197c5cc8f7325324004c8997d7271650948df8f872e4a63dcba2923d247e517c68c83ef013a107c3ef87d906b243bc26584c91c9e52949da935924aa5ddc378925323da3d6436b921708c638947a990cb200d5dde59a892f227e3dcc49b8c612c2249fc694971920de5dda86dc93911b21b5cb949497109e47b2761c92d274e1f747e6893b0b0e43ec74784cf311e2e1482496e116921a0c5e09081166a24bc498913f15862ac449f865f17323dcc80099132fae4e2ca1291bf1f0e5c94c7b9745247a48fca2f8d19013a107c65887df126a3124761947d1e823fac1ac90351e7e1bc482593590996132486d8c6119724df492a8e4f294a48bc9b556e1927624b47e6858721f6547cc12827f2d86631449b92c3099e24fa961c1eb0cbe40049848ef725864b7449c893507f665a2967d001127d3c66a4c981ea1f743ec78c92cf21025b8449a87d92a3e24bc2c1858726c624b4c62957d2946107c4988f352056)) (q (ReplayFast.packedGroup 6 0x5cb426584c92d0a07ac497893b2a6656cc7919411258e37dc4978d1918962d24a088b851eda3cb4cca924118be491c6588bc12e4a58c48248b991582666499d960f26ee4ed4bea9219127654cc1c28c9b301a5b94a958cb9323e2d245608b372f1624bca08904917822e145cc99992676583c49d9183189624d471b8e4721865534b9c84ad2f7e3da49b5920d10aa3844b8891eab23f3314b2c95111c2e647c9b54df7842639447819914ae233f7c8165697926222ccb4b574f926a395c72c8e55127a0bac49583ff1f6e405c49888b32eae3c8c29185f70d5e3ea4bc7857f2822106c49d953323065ca41b995512f2a132ca45972d270613240f590011d5624bc01f846b1f4664eccb3918f32a6394419983192cb25d3c708902d1fbe58748f58edd2e2143267ac87992389462628f9188ac374d94ca0961a9e2318248fd527b956249eac2ccb3530b155065a489311f1a5502899d1331e215cae5a5893133de5caa887cb4b126267bc5c28f2ca82350444955133b31644ca713ce27127d6406c80893e9f8f3f1c49f5001a00224fab30d661127d3f0e7e1893eacc7598c49f541fa83e24faceed9dd127d435686a893eb22b645449f545da8ba24fa9a0d341127d6196c32893ea7534ea449f566dacda24fa9e9c8f1127d5546aa8893eb197632c49f4f159e2a24faca4d949127d5e46bc8893eaabb557449f55efabde24fa801d003127d3f3e7e7893eac2b585449f5297a52e24fa993d327127d48ce919893ea5bb4b7449f57a1af4224faa5cd4b9127d52c6a58893ea3af475c49f5925b24a24fac55d8ab127d64e6c9c893ea48b491449f5013a02624fa9d2d3a5127d56f6ade893eae7f5cfc49f58f9b1f224fa7bfcf7f127d405e80b893ea7bb4f7449f58c3b18624fac53d8a7127d59eeb3d893eb10b621449f5261a4c224fa7d5cfab127d56bead7893eaf2b5e5449f5215a42a24faa78d4f1127d3c4e789893eb083610449f5361a6c224fab51d6a3127d49ce939893eabbf577c49f526ba4d624faacdd59b127d568ead1893eab2f565c49f55bfab7e24faaadd55b127d52aea55893e9fff3ffc49f54a1a94224faa3ed47d127d494e929893ea9bf537c49f54ada95a24faa05d40b127d415e82b893ea7934f2449f53eda7da24fa97cd2f9127d4c4e989893e9fdf3fbc49f5127a24e24fa830d061127d3a8e477893e9ffb3ff449f579991ce24fa948c78f127d4cae3c9893ea52727b449f5047905e24faa7fc833127d4a663c3893eab831e5449f564d8f2224fac7ac8ed127d4b0e475893eac8322ec49f50cf917224fa828c665127d49fe3c2893ea70f1dfc49f5183904e24fab55c8d5127d43b6418893ea9eb236c49f58218cc624fa853d235214e66548a292571f4367bc5c255b7ab6e3e9c04e90751dee3e84c1094f4a93f1abca4f90ec9e9f24fc33287872fd93edecc5970b1275389e49e938112621abc2f499b73362318462585291c4d64067d890011f8f24c42f4967b22163f1cabf5001926217a4357893d1f622f0432b86650cbe198c8008b852cf62e64abf85212eae4124c808fa90c1618343018609166a4ef4c71966f1276662c4138fb7125624c42f48f4f11b21abc7e488272d56639c7348fb11782197c32b9049170a45145cc933b2c1e2d2492f97252e8a2ac491a99a128be41b41b9877f23064e1c3a199e31cf1460ecc5970b0cbe195c3bf8cd906e632c4413904917322e14498913f16923ec45e08c61333e5ba49e293492a563c848c18c6119b224ac89199e3158249fcb8c8cb92a225cec6948855218d460e9a089349f6f428442890c6b2df422c9ff52e392764b8c2de996e9f8f3f1c2eb860320b1484e3018636a07f0bac1ff92a32bb33d44b22569f9e6a1abcb4f89309f63134c49e4e6b9cce39ac7d853878bd21abc29492ff11664e1c8fd95d9202e65fc49a8f1328664d847e79001281655fc81f92130c16182477c8fb70db61bac8c187f120a2433aabad6e533624ddcb9c957518c1389ea198fcea3970ee41de8f6b2f39662e267893cb37b66f477954c7a98e662ac02d80507f6472c7178e27065945ae8b5844ca1f743ec8409640acc324b480b96912e2548e677f85bd24724c9273cc931125a1abc73c50418bd2442a76cd9af17823b649404fc38d623f0ab39c92d0d5e59ca818d031125d4da69328b49178264cc94058c58a4e5a4c3048fa8a4f32cd45a48ab124f15b0e7ca94dab0cb24cc32f86ab2261525649d88d930863f24c50566d91de22c4b3653419276227c7f74fb39f664d02af3d68512695236a46892cb093612474d594b83d607a4c954e4b9c96436c840892f3296134c1f784cb1266133caf381eb0cca198cb3b9495125a02ec20f827f30ca5b0cc6293692612440c820893b2cc24b0c2f88f7131ea3cac49a911d32d2118c233877f2c9a4282a4ace4b09a624ccaf386630cca59dca4a877f1276570480092990de253faae0d081125e436c72584d307de24cc26795e70cc61994b3b880f292a1dfcae0904725261f8c3f493810be2148c7b892bf1e5624ec80b90a11f7e4084473932b2941525649c835907f6652c26989331c96579c33186652cee07ac86d9081125e24eca4a8f0531fa4a447039799216a3d6425c8827242a598c75185f127a5525649d893906b267bc04583fb101e134c4998e4b2bce) (q (ReplayFast.packedGroup 6 0x12ec7a693bf1fee5e9cb2e596da5c224ccbf7893932da24f2cced2e112665fbc49c99ef126217dc2fa92dab3d324dcbf78939127a133ccf459a7a5c22f047c499a7189167a6cf7893125c224ccc0f927532fe4b6abe0d2e1178267bcbe0514d9692496ac30ccb930c1447e9da911eb317420466c57ef92565fbc05d99ef12624b84499998b303e5fbca8f914d0d261a6449b9411125a14a43579017127653d4c6c99e90cd25602bf7c93733de24c4459893d25c224cccc5981f282224acbf7892d0a521abccbf927507f60d64c858ff30de23bd4748926d12755fbe495893d2f6e4204bf74e67a5c224cccf789312822403c96e94b4b317133c49e57efb3de24c449797ef331651babf7d7ef3317133c49e57efb3de24c449792e1126617a4bf7892d127a547c49597b7127a436c49554c1a982662a8c6cc9d127240bc7584eab966a64caa74cb9929d1664699d9990a1f3022c119944127de43e2a33cdd11b9e46f2c51c93902723f2cacd98a323893b5615191c4aeff24d405d977ead035e2cb9c5991ac1e66445e04dcbab9a54146e5914eb0773f2c77b959b2901671e4978b35284a650c498913f169264cc92899c69cab3954c1d931aa7e74fcca20968126115b0e49b82e32d8557be15f95ef25ae581aa5ec92f04ce04dca5e5605ad5e5814bdf4fbd9276511c8b28fbd2b823b54bd756e790f65b9abddc8f72f755c9e13381bd2e4d5c1e1189706ac8b317c62499f122423e7e90c973cb1ff4964c7f573da4b25cf2c7fd8ff22656616497826702d200fc23599849e234ed4b3a9377193a4e0462f573dae7a44ca73bce77127a3c44b4b8f9f126222cc2918efb0afe1abc2fb901709a647ec8ff892b293624e41ac893505d60fe4a08808b2c8a4234a33893b23063aac305869d0c0667a48c5918d1eb256f2a33c92f007e377c8de4f1189a624ca7cfd697127224c445985231cb2395472b8935210224ac497808b0bd64e7c7cf89330d5e3c44a334f9f84ba3e7ab4bc9311166148c72c8e551cae5a5c49e9081125e17ac9cf8931210224bc2f584d324ea519c499867b1e215a5eb4b84cf12795a5e66c96971cd2399cbc68e6120da50448248f05170a2d2479689311166148c72c8c4b126a24accce893d05d6134c4998bc124ea15fcbab8f250d5e17dc80b8fb7173266548fd91ff211a32c4b928eab2846396c89f860d0c16182434e860320022ac459a93bd1ee2317c9b4966f2c624ddc9729107247654ac7908e790176107cb7197bf2e7634a442a8859218d39e662f893111662d24a088b8518962b0473c9027100a1cfc825963518ee32e494395112651396e49a8c4b333a2f04a088b8516923cb4cca972528460bac1ff8cd912623bec4978b37288a396cb129117260a24ec68c95d92dbe0a948378ac119363b64bc595e328da5ce49a49219336254acb625329a652554ccc5d24f22655b16a608cb92d8a44ca72dc92f02d65112745c08b1d1624faaddc93705c656ea72ece5d096a396c49f5133a266662c90d5901b20224e2b69d4112da5580eb0198fb127d4816902892aac5f58bc49654f9a9f24a82ae7d5cf12555a7e356969ea8874ccca215515aa2a24aa9c2c3ff2709628649d98a1127d54262f49508ade35bc4495579daf3a24babb8d77112554e7eb3b939eb26364c449e520fa41e24fa860d0c1277953eecf794faa17f4f4c85f5489a91224aa7ead2731faa24fac76d8ed127566064999981127d618e2519863127d546e962892aa78b4f14a8d552190565482950d2a12a81662625a9989127d5266a4c9929127d3e660f18f98ad6b4b84b5a50c986d24322812c2ff20494ebe17d93aeabab5754495511fa23e4d628bdd17b28c9516ea4c945b127d4c9e9709326a97752eca084ec1a8223b0449f55b5a5c256d2827d4ff209d614e9e99852b0b74b84c2d893eafdf4b84bf7893ead674b84b595613a5c2584c49f546fa5c251bc49f52b3a5c24aca6f1cde32f71667eccf9106b36f66dcbdc55a1ab425042cd3c92b334e24fa73bc4cf12795a5e49e96971cee5d3c4958935126222cc2918e591caa395c2bf978f0d5e17dcbab931b27b23ea442b885110be39f477c989d08d65254aee589d85d60ffc4958f2b097624d42918efb236662748c78f59203e204cb56876523d20c643e084d32cb23d448ff81e51bea526c30494bc9cef24c473b8e752d2e1abcab481eb324555a6ba7892b1cee5a5c49888b32ad21abc9ec8e7309a639d48ff949b2eae3c8c25d92eb276e5d3c25d8931116655a472b8e552cee24ac2678fb52d2e5d5c79192eb126a134c73a8e770d5e47fca4d908d25260ffca7685231df61d0c98195591de624eca998fa51cf244e4b22892f225e51129dbd3b72e9e133c49d95331cae3954b3b892b126a134c73a8e7712625a5c35791ff29364a4c1ff94ed1df63e94c218f512bb23a929dbc935126244e477c93b7125e3c0c816993b21c53e96c218fa51fbe52f2ba7c93d2e9e134c499569789a624caba7c93d099e5d3aa4ac605125d5d3eba7892b127a148c49885f70d5e3ea42bf8935127654cc8c1972906e65e549c384d323fe3a943059495127d3a9649886af0afe17dc7db892b126a395c72c8e55127a134c8ff949b19b224ec17583ff2f1e423429188b31d4a5d5c77d892f007e11ac88b993b32ce463cb4b901f3216) (ReplayFast.packedGroup 6 0x598aa0fd503283d6776a8199dc9d17540c74550d5aa064352a40d50329015f46a8197d0ab07540cac14dc7aa06371ab8fd5032e3d5d3ea819582b22b540cc8a545daa0651727ead5031fa94d06a8193409f73540c7dc5981aa066602c32d50330c94ea6a8193a8a7cf540c9f3893eacdb540cb3655e5aa06579271ad5031c694c2ea81930b127d4f4ea8193d2a8cb540caa85929aa06482ac65d503319542a6a818939215224fa852d5032149483ea81920ea777540c9dd893e9e2b540c78a5949aa066522bc8d5032f2136b6a818dac9ecb540c7b25823aa06608ac50d50331413f46a818fd1127d474ea8191d2aabb540caae5899aa066262991d503264563cea8198f2a8a3540ca28570baa065c2a903d503240d400ea819002ad3b540cb4e4fcfaa063f3ab0ad5032c2945d6a819174abd3540caf459cbaa06672a6e2d5031b894b6ea8192daa17f540c85f56fdaa065bf29fad50327e964f6a81993ca52f540c94b5327aa064c9a9ced503273a24fa904d503241148cea819232a5bb540c96e57a1aa065e82a9dd5032a7552e6a8194b8b1f7540ca5851d7aa06475ac92d503324962aea8198aab273540cc9c5709aa065c22922d503248964aea81992ab017540cc05589faa06627a809d50320254e96a8193a4ab7b540cade5055aa06415449f4f99aa063e62b9fd5032e7d63e6a8198f8b0ff540cc3f526daa0649b27a6d5031e993dfea818f7e9d83540c7604edfaa063b7ab01d5032c05486ea818827127d405ea819016a297540c8a553ddaa064f72c61d5033185413ea81904eb14f540cc53567baa0659eac3dd50330f624fac42d5033109611ea819846b1bb540cc6e5553aa065ca2a9fd5032a7d4986a819260b0a7540cc294fabaa063eaaad7d5032b5d5e56a819794aadb540cab6893eb0b7540cc2d5215aa064852b62d5031e2551c6a819470b083540cc2054d7aa06535abf6d5032fd95f96a8197e4ad47540cb515273aa0649caaefd5032bbd584ea819612ab37540cacd55a3aa06568aacbd5032b2d56b6a8195acab7f540cadf552faa0654baab0d5032ac1556ea81955aa957540ca554fffaa063ffaa50d503294151f6a81947ca4a7540c929546faa0651baa6fd50329bd52b6a8194aca817540ca055057aa06415a9e4d50327914fb6a8193eca71b540c9c65407aa06501a9f8d50325f14c4ea819312a28f540c8a34fefaa063fbaaa7d5032a9d61f6a81987ca24f540c89350d3aa06434a850d503214142dea8190b6a0c3540c83051d5aa064752751d5031d453ff6a818ffca59f540c9675799aa065e62948d50325214caea81932aa08f540c82354ffaa0653faba3d5032e8d571ea8195c6a533540c94c55c1aa065702b26d5032c9963d6a8198f4a587540c9615641aa065902867d503219d3f8ea818fe2a0a3540c8285525aa06549293fd50324fd4e1ea819386a88f540ca2351dbaa06460ab55d5032d5543b6a8190ecb38b540ca9954f5aa0653d28b9d50322e545bea81916ea2d3540c8b45167aa06459a8b2d50322c95536a81954cb043540cc10581faa06607a8bbc0f701f645dab32d9452fe555ce2698bc0b0c35abcc309719193655ca937cf112c894726019892aa987493cbba94c2b0ab3d04825524da49a4632a2ccb8517324124cc859ebb3d624aaa86c60f0c0e567aa98c93718c254c280cc92d20325434a2c5187925e461c8568fdf30a96766322863d2aeb24bc133902ca75b5f0cab85557ac6e555c8a257b3925a4e9c5618f7b2f664eb459b5861a0966182c1cc4173072470aa98c935189654c2c2ccb3516922e14c2c978b2bc655d4bba563398c22e145a48f6d196258cc90f923f32ae40a4cec91c89d4f32c449c8c9b2dd651b2c04d809205143de62f8937126a31248899377223d5b6e49790692db605a48d24edda2fe47ac76e90f71d4e49bc45450c78c06182c863516ba96645aa8e7c937116624b42c185291cd6473abcec92f25565e72928d631170a4944940980922415a66b1b8b8526764d644958cb12d324ddcccf911f33ae674cb3299c4b21b643477b51a3809a5de48d191da9ec755c4ce1cee933863d8c89959c1b38239b27b7cf6f126d5dd6bba93f112713b665c293b526623faab6fcb4b335e24bc59b97eaa0f324b4abf9908af832e64be04fa19f422d22a81c4cf127953f6a7e95031cda4b0483c57eb92622d2c9b897eaa6532d2c92d4dcd9b9a326a943d4e91f3d3f1e9be98feade35bc4b375859b0b224ba800c93d27023ec48008fc6ac6b36e46e896c2a31322cc8c4507d970a4a0483e5027b2ba4f52af0ceb12bc25f529b4d49b27dd60dec1b9368ae77547cc1755a7a686569a73cccb12d1e4d227b8d5331e9d4ef6af18eb09cb75ef462459d599624d64cea512b926267bc5c28b4b29d244ac7dbcac1335d3c9659b9680a34700e408791a2acbb4c948dc57a7a05257847585857996224dcbe191411972615acbed97d2f7d581662f93771962581449b58d9a692667668c952b253f4954c7f596da27e2e645e096d92c1d63fe694893b1a3241bcc7f57ef926214a43578fa89f3f32c462f99e1224240a47cf59e9927a133c49d893d33d2609e97089332586609acf4d2e112665044495893d33d224b4bf7893932da4e1c1b997b5253e52ec94c981f33de24c4cce95b5126e609cc6c900f2f32)))) (q (q (ReplayFast.packedGroup 6 0x3e6649599ef170a134c7258bc118c253a4aaa545bb3de2e1449e908109a624bc5e094e92c535554af18e7d9cfa318287cc92b20be2e14c6a97392f162d2c2f494cf26721b5487c5439a16a5c22b97c92b18c2448c1ff8b8518964ddca2792372e7265a4aed54579256392c49e57fd925624f47258936b3a724ac5e08b852f725b94b3799d733a65c5455892289e9724ac0a5893d08fe420449782eb326e632c7f181eb1c9642347a595fd09725ff449b94572e5e068c9c082cb083654e477b8939302a50e4b145979894e65e2966c13525e15ab64958dbb1b7224b472c85f10a464f24999934d28d564de495893d1c9664dc49e57079256098c0e4811d2e0d3f9e4958fe712721024b568e4b12793f9e13f98cb1fc607ac49e93871fce24ac725893c9fcf24dc17184851276428425d97f4b19724acc65893d1276452c49c8fe7304a160c966996b28b63e6470e8ef7326e24ac725893c9f3324aca2d893b1fce60942c192cd32d624f424282e3229624e4204808b23b6632c0f18f992322227cc058f01058a61c415291d72fda45ccae092e320be4bec8ea92f7286255bcadd83951fa1602e4958fe7127a5fc4851545b925624ecc958fe7229624e4204808b28b6025cbaa84bb06b24052966c92b127664ac7f3893d229624e4204808b319624bcc0392cb02723bdc7e580972eaa12ec1ac90149fcf24ac49e8e4b126d3f369ac999cb2e724ac49c8409011650b4cb982a5291e5832c65c93b1256452c8ed98caa17f420449e59bb925667bc72899bb217d631679a827f229e6314498509392565ab45a489371262424c59a9425125e44fcaff8ee5127a3f34171912318c224ec68c91db1fce3e54966938728e2602ca6b90a12ac23ec45c28cb109762e64cca8bc11d5660dc7b7961b2e4a5ce4bcf999f2faa3bb464d97b1336e495465c98ff2f465b4ccaf9492a59b24ac49b96ad1262527c8498fe71f2a24bc49e8fcd127648cc2f4893901164b348ea987b07763f2c7d393f728d6468c28690aca59b24dcb568931293e424c7f392cd12753bb6495809d084617a40459607057e3e9c77b8eed2ef14b3649589390116476c49e8fcd212624bc2f48423013a50b48eb92a72b06554c25d9607057e3e9c77b8eed259a5de6bbc946328d6453a7f3c92b2d5a24f449b82e326be3f9c4958b49166a5094498892f227e57fca1f8ee5127a3f3449d935f28b63f8ccca9049303e2e145cc933b1f2248fccab81eb012608d4086936f1e0a476c68c85e918c24e1ca6b90a1338a3ec465884bb30862f0475598372ebe6174114947b27125ce4bcf93c51936312ca9892371e4647e4cdb91211ece56ac94f4fe7877e24e2849d0811279516e8ed980b077e24e2a4fc93b125624dc49e8fd91f9a476ccb9949f2b8e516ca6b9709127242d41529093291e5832849c92b23b624f47e689371fb265cca4f94d71272571cb849273054e0a94a2d90b5212624ac7d38fb5126e5ab4498893d1fb20b8c7e68423013a5834baf94bd1dee3e542f4977928c60134a3591951fce453c1d4940eb2e707ac851980b054a24e2a4fc92b013a24dc21196ad126224f47ec8fcd293e65cc04582a7054a3e9cb06975f297a3bdc2f492cd2ef2518c026946b285238a48a759739256527c04e89370846476c7ac96ad126224f47e68939270e5a74c0590a1338a59f4cb99081125e17a48f98eed92563cd477686af009a6002a4fc92b23b63d64b568931127a3f34119949f1b8224dc49e8fd9125624dcb568931127a3f3486a82a5046602742118f5905c65834a5e813d026a17a4760822d28f641acab294771e6a37fc495808b04663f3479a827901ea03acbb690331de63bfca5e813d026a616c2f4947b20d6453c25d90b51ffe554a6ffc4b106ee0df4a67948b1bfe58bc1d94dff925624dc86a808b0466027421194db06660c0ca0894772a7a24bc2f48dff050609d479393df094e12c4cbb8fe09bff24ac6dc96a92c72533c701549f92724e1cb4e90a12ac26714b3e949f28f637fc7008df32aea47ce9618939270e24c4a50984323e661249c44fd9925637147ec560d92563bccb068e9cad5b24ac49b805704fe5ab449e92a31f9a0b8c24298031276108cbfb994520ea428cc2990d312725f2c70e96c2ad5b24f449d96ad2462531a70ed0d52611424e495825d04ae078c6df9092a46324ac7e68937270224e4951923129360974b06892b1f9a450c2f49429304948c64958fcd06e6514404592a304fe67bcb06814503ca422c9188937090a015cb6154c7925624dc24282e304fe015c4979807297a11ac01f8267263e04e449d831529720cbc7ca8fa7298e024cae484231c3a45dc8b156ad92565d9cb5695dd12565ab48f4893b27a63f8c8ed95bd22e547a6495827f126e24e449e91c505c6121449d95bd013a5fdc7e88fcaad5b24ac7e6893cabbb24ac49b842300ae24f4951848527026514a5e8ef2a92b3f2c9645083a1065d1488a97749ecb54447b2589da76a493273ed55d1895637e49c836731bd4f66bba999ca03b2e1480e99b6a003540c8005901aa0664027b8d5031ee13d3ea818f4e9f6b540c7da54f1aa0653c2c51d5033145609ea819826b34f540ccd35361aa064d827e1d5031f85399ea818e66a963540ca58583baa0660eab30d5032cc1389ea818e26abdf540caf75663aa06) (q (ReplayFast.packedGroup 6 0x37ac7ef8f05216a4e94ba78fcb273e540c935539f86b24aba8e7c92b28a624c48fa892f0bd2608482889372cee203c8e78f2b27f64e7a8e7c92b28a624c449b9051304259dc49a8409011647d449785e9299e1abc88691cea3eb420449e5515a69a5452b53c92f0bd26194ca5500d9256514c80689310bd25bcc9c396a70c7e47d488196bcb29724bc89f8b8517823aacb9c56b1ad62441a8c0c92b28a624c449e998b21b651bc49758239962517ca36979f2dd2608a725c92b0812424ac65c1eb03c64c32a29c93b127a514cc6589351c964204497918128a6560c49598cb127a514c49a8e4b09a667bc840892f329652e42c195c7326e42d4830892b216a514cc658935127a4204497938112720fec17a8485329667bca5c99373206440c79990751faa0f8cc025061a0c224ac49e9081125e4e0449c83fb06b23f52830d0750422526c83099bb20a2538a8c0c937252e50cc967992ab37766ecc794f3392560844799949b2301392e495893d304a392c49b5453925632c4a298b9933de2e148248f793196312449a893d2102436c72584d3211a24bc59a893718c22f049c09425304a3e2449c8c9d24ae40bccca9725284651b4a6d98692cca5fcc95f910300ae06540d28f0112763464c818ac116ba2d2c96791db32265e2c87d8f292d6e540c7de56b7a4a25ce483e86b50d3a49549be8cb925d25adcce154db925632c449e8e4b126e42044979381193a24e481798cb1892514c5cc99ef170a41247bc84d317823e2459a942524ae6654b92942328da402c63083ef326e24d4a6d910300ae0154c818ac1322653a47cc937726b260ec2f485ef16964754bc5982b26fa3c8449d94e531fe51a48ed98cb126a42d4c23955331fe1c544309252a8d33f2c49583bd33de022c49b841b090a132c84684b9059654e4c5a919b22d613241319468b07724acc658935127a42044978e4b126e514c9c089392016536c8819903326e67bc83a835907f6022cc1284850996134c86d893b23b660ec6de94e5261266cc885996b267e643c2548e04b07724ac49c808b1f9660ec8e390c930664752984c93b33de07ac967930927e650bc79a9369229d5396495893d210224bcc6589351276227c72591db126e4e0449c835907f6022c20d9659238a566c79f8f5929ca51f48ea9846a9b724aca299937127a392c49b9081125e4e0449c835907f6022c20d8485099642341f784d321b6632c49a94db2c76651479f8e7f125624f47258937083658ec79f9081125e4e0449c835907f6121486d893b125617bc2f891d50bd2022cc9b98cb126a476ca3e983b259e436273fc93b23b6227ca3e8e7f12566094cf78141314224aca4d826b2d12629cca958a1a1163bcc77d92cf2216436273fcfcb1dee60ec864959b1e0a1f343ed8e7f2cc6628286cd96b21b164dec9b8937083624ac8c8893d210224bcc9b893705ea528c26990db009e121449d98cb126a58ec8268f3f1bc251f482986af0bd24ecccc094dea32364dc49b804f127a59964958937090a423420d9664b26f24ac725893ca8a724eca298fe3127a64dc49684d3232164de49594531fc64f4cc7995c126564becc658935127a54848ea827f320664dca298fe3127a134c8c85937b26e24ac8818423013a5aa2c9bce4b126d514e49e9081125d37f64958dfd32f561c69be96dd33853f9eba29107222a4e0464e58cb927624accf798cb1fc62e147f38ac13336495ccca892d20922e647bc982120a224f4c389453322648fcc9b980b127232749718c9d28b667bc5c2893d28be55cca74545ba8b64632971ccb1205e51b47259956b26f24acc9b98cb1fc607ac49e92e3198a331c9b7902f2d1a54641e7968f12724c2414082731c3a427449b93812f394b8ec3892e330163f9c560991331963f8ccf79453127a24e464e8f4b127a571c840892f1256632c7f18fe71582644ccf78b85127a134c5e094e928a60ffcc9b892d304241440f58e4b316e24dc63091db22464e04bcf8939193a538404583592eea60ecb7299b721f267b27a5cf9926b14b8e971892b1fce2b0449698cb1fc62e64c10905103d667bc8248b85127a54acbd1998b09a624bc59a8bc1322653a47a59457169624ac497893d1fce24b42f494cf2ffa4e04ae398cb07fe64dc0f5892b127267bc1ac94393159515e49599ef125e24f4bfe93811272022c64e91232b8e632c7f18fe715822cd4c898b8509a62f04a74945307fe64dcc1090512f16515c82f9677189654c4b978c6126ee3c24a2792372e720d64c6a91db3075515e4958fe715822cd4497893d2ffa24b4ae398cb1fc6644ccf78b8509a62f04a74858317324124a2b956f31963f8c7f38ac133de2cd4a299913170a24f42698bc129d224bcbfe9381193a4144c10945718c25554bc595c71cb2411cc8e98672e5d55beab7966f15625e6aab7c92b259e31849c08c9d1272121417599b7250a48dc20d835926265c24ab7839d29553d2e6588e4b316e32e449b8c6123b6448c9c08939193a5b94cdb93772cde312c87c934f156248a2971cf21125624f4971892b31fe3d2cc65893d210224bc175993727025fc449c93a3307a24acae39709216a52b48468ef2b07b392cbb5892b2b8e0ffc77b983d07c63f54b8452e39c9624dac38cb35210224f2c05ce1d126e24f49c09081125d38764958e4b1279) (ReplayFast.packedGroup 6 0x32c48908e6f24aa5b4cc7f84d326fa652c91b904aaa6324acae385871df64b7449a981f23ea514c498892f227e533c49693a71fc62b0c93c8b49166a5e2c2f481eb127624f4737953123b654fca6b8e4b216a65ca737c92b08460b8c23e8e6f09720b2ca6e97f92fea42c4b1380f52b6e0a0c13a935f079a5312bd1cd1912765e8cb3c925d22665b2492752dda3ea24bc49d945312624b748fa892f331a491449d86e121a6214ca505245927224ec8ed889f20a2608482f94cf125a514c49885e903d64914b0894e32a7e474c8b885870a1a42d4b55957b20114b7649b92dd2e6e4b3acc6c93b23ea24bc44f90513042417ca2989310bd2476ccc694b5259e143498993872ab61f9c37090d32d3a3ec4bd08ee10e7a3b2c6e553139256533c4969821331a52d4a29893123ea24bc96794d3126e108c630905120be4c4c881850d1276476c44f8b491fc6664cc0f8b851e5a66548248b99166a5094ca1933b1f2248fc89f93a7158649e4a2f85e903d624e464e9555231a62bcae3957b2a7e474c8b890b52d564022c57c92b1a324d64c579255329663fccdb937ca01340248c3598d9256514c498893b303e47d4497913f299e24b49d38fe320922b0c93c8b49170a3cb4cca8b99166a5094ca1933b1f22346449e86d528fa4b74cc6958318c224e464e95552c664d6492a98ff26fa134cca599b6a99f24aca29893123ea24bc2f4982120a207ac49d8583299e473c82f93392766227c99590470daa51f4cd48f152b0624e4b0190cf109e5ebab01d6032aa63f7cc7d94472d5621cc8f855839276434c42794a0a39f24f449a91cf05d6514c5a48fe3303e2e148248b9923ea24bc59a942532864cecac18233046a487c495893b1fc6473c49c93872cfa24d4a29893123ea24bc2f494cf30424144b3b83ff233a3ec4a148f551e465c047b380bb01de46dc795964f31c53d9e495945323ea24bc8e7893912623ec45a48fe33326607c5c28f2d332a41245cc8b35284a650c99d8f91247e312ca118c9b28b2578cbd38d19329643c4841925533622f045589583046644fc5609251269e3d047b3905931fd487e49b8f95243e24ac49a83ff2125487e560921f2f165d6ca9882cb08fa106c8bc55319272514c5a48fe33326607c5c28f2d332a41245cc91f5125e2cd4a12994326763e4491f8c4b2846326ca9897a71a324de4bba925512766714b69974f19614946a298f092a915456a8a892aab07514c49891f5125e17a435795831e4649444599528a4a324ec8e78939338a326ca298b491fc6664cc0f8b851e5a66548248b9923ea24bc59a942532864cec7c8923f1896508c498913f1a3224dc63095312f4e49448fa892f239e416449c5251ae9e3ec46588bc11d5660dc92892552da53d5649886af0bd23d547f686030c124eecc7150599276476c82c558392763f8c8e78939270e59f4ce28c9b1896607c824945316922e147969995173247d44978b35284a650c99d8f9103d63464498822728f64674ac18ac118c254c4658921f2f1658ccbad912124aa5b4c8ed91cf127247d44979059a70e24ecce2955328a624c42f4885d10c6214c7d89059218e50a2b69c935126e448cc7f8fb117825b4a8e7c92b28a62d247f19993303e2e14796999520922e648fa892f166a5094ca1933b1f2248fc6259423126a24c42f494cf03d6346449d808b239e36e46e082332882380c85a96391582487cbad8eef2d0e12ec25c91db2e9e434c99190ef193a5524a98937926b24df494f568792563f8cc0f9453126247d449785e9299e07ac8e78e0304664b1cb4389351b723704045908b288242d4b1c893b27de51dc783840921221abc2c1893d044e027c04d919d126e4fb44958935127a3eb4a2989310d5e160c7808ef31b8a00d49cf892b1c26049472693e2a73f456c88193252d714fb69678efb0a4242cc779915b100650dc8ed8fc90b4656649f69323113a4fc2ac1d58312755a1e495981f1fc647d44979453126a473c6dc8dc10466022c49885e9299e07ac7019441216a58e478396871256607ca2991f5125e24d48e78db91b8208cc04589310bd2533c84581eb1c0658e4c109051013e4e7c795803501363bcc78092cf31c61f5c8595687844e12ec25c892b303e514c49891f5125e17a4a6786af0b06608482881eb1276476c7e497832d0e4e7c99591d51df23cacc7185210fa63a5ab1ccfe303d658e407480ef045958e6b1c892b0812022ca29893123ea24bc2f4827901f25db4a14539f9256102404591bca39f24ac8e7893d126a0b8c204939f3222607c0459453126247d449785e9299e1abc2c181eb12763c547e496671b6e4fdc83f8f592ba2118c233959d216a5904a2396ab2bbe0844c7d823925a221cc9c78ef120423c3440195b90902604c4958f5928a624c478a91f5125e17a4a6785833042414449d96770a525c4c9908e552429604e7259812ab3b24ac49e846708c657447ac83351b6e514c49886af23ea24bc2f48fc91276476c20481eb303e533c04585832e9e525cace98b325a23f7c9f79839041a56e41bb8481096e52fcbd49635099a51aca145667925624d420496671dee37ac7ef8f05216a4e949f293eca73f24ac49a91cf127600ec9cf82a720166494ac1539f9256514c49886af23ea24bc2f48fc91276476c204981f0116533c0f596671dee))) (q (ReplayFast.packedGroup 6 0x24baa28d453126224f4a2885e9210224baa28c93d28a224b4a2989312a62134c8845451a8a254c449d89373256108ca298931013a47d4a3e960729322d245c28f2d332a476caf792d73292512c9958e5d260e61e4b5594471fb2415449590db127941569709131228a415435286b125d151f6495953112763f6449b893d1e7e0b14a3e8efd32aa436cbae59559fb224ec79f947d126e54c41628efd32aa3e9cc6a9453126251445a492e1221245147ab8ee52cbe0c5c63a9055aa6224ec82a914b193a47d4c95902f19623184a298b4928a2664cab58c492482491ca368b99126e346449e8bc12e4a58c4bc39359333a4954cc5918131fe24bc755907d26f9655605d892a9dfb24ac49d953128a624c449e85e90bea17dc983892f23aa3bf4ac290e12fda428cc614fa7925624eca98992b013a476c8fa8937084657bc7d3975f1dee6554a4685832eb95146495893b2a62476cab58fd923ea24dca29893127a61aac86a94511b8e5f449959273260e5e94cae95ad057e52a47d3883b107220dc87f8fab20be484494455ad925624dca98945312621aac49d94512656476c9e997d1260e6574bd28dc724e656b48fa90d532560274211893d28920eccc3f8e431f9661940269955232a09c413e83431c66376aa84d52b338561fe4959453126254c449d93d331e661fcbd2932b2b820dcc2c3945d2a1257c44975055926e47d4a98893b32565842ab5d56b1256436c49e556b925647d4045893b2a6210247ec893728a624c4ab5892f0bd248cccd9910d060e475cbf6905523aa640cbae910330013f66495893d21b624ac7ec90fb23ea24d420495311276527c8eb97ec9fb324ac49e8935126e43ec7ec994323ea504404584092a6224eca29893106e6571cae0932b2ece4c1ccd991db2126422ccb98ef32b2e0b14a2450fb9256514c498892d0d5e54c449e84d321f5650ea98914b127547d6a98893b229624e2ce3cb8528a6671aa98c92b127a436c4959531303e3f8c824945316922e147969995173247d44978b35284a650c99d8f91126244fca67892d274e2b0c93c92dd18963bbccc9923f28be489c6309377126a24dc891989d1a324ed4a6b923b24aa32c4bc585e903d624f473796d2aa6324acc0f91f528a624c449794cf125a3f8c96e9227126a24dc49e8fd92a624b3c78085e903d6022c204960d212608cc845813d258e526c86d9818a9af24ac96e89351276533c496922729ae1024c10953123aa41447dc949f23ad535ea6b8938a44f24ac49e90db125647d4497893b28a624c482898212cee54c4967987d303e3f8c8248b49170a3cb4cca8b99166a5094ca1933b1f2244fca67892d274e2b0c93c92dd18963bbc49a9993247e517c2f481eb1a3224f41ff9227252a02ec49c8c9d2cea46347f584d31782652ccd8908324aa2ac4a448f41250a64bcc7f932132d256da7f5d0f109a65a9a913c92b25ba312cc0f91f528a624c4497913f299e24b49d38ac324f22d2449e922721e2134cb5352279562489a990c92b2a624b3c49d905130fa60848ea84bb2aa64c848eb5227925647d4497945312624144c1096772a624b3c8ea981f1fc641245a48b851e5a66545cc8b35284a650c99d8f91227e533c49693a7158649e496e8c4b1dde664c91f945f1a3224f49138feb249a48ec92a84d317823d048a0954b1f8e593c49d4fc7927258447e3554b925632c465c91f5166a3f8c5cc94cf1586607c5c2892d274e4124a298b49126224bc89f922725ba312c49a954b12564b7449a893d1fc6533c49684d31782312c9d38ac328a624c48fa892f227e2cd4c0f904917322e1468c893b169212e4a0f922f01164812aa5d8ff26fa552a917cc5f1e82489c6588c9b2a964a0cce18f75245e6744b47523ba476398ccea55319256607c7f1904928a62d245c28f2d332a2e648fa892f166a5094ca1933b1f2224c489f94cf125a4e9c561927925ba312c7778935332648fca2f85e9304241440f58d19127a3bec2c39531126e317cb3b96932c5a4ddc1ff8ab11e56489c883924d20964954a779453126254c4ae954efa33a24ac6588b99274e41245589227126e346449d80bb211a134ca448bc129de450465c92371256107c05d907326fa63fcc0c908ea46f24e464d954b2dd64a0c7ba99c2a09724ac9d392272eea412c91b94eeaa6324acc0f8fe32092514c5a48b851e5a66545cc91f5125e2cd4a12994326763e44498913f299e24b49d38ac324f24b746258eef126a24f48918ab1244e43c49da95312eea412c7a084d3178154c6a9893dd1256607c7f1904928a62d245c28f2d332a2e648fa892f166a5094ca1933b1f2224c489f94cf125a4e9c561927925ba312c7779993247e517c49a91230b0e4144c1095312cee2ac491390f1313a346492a83ff0a4e17a4b168cb12f4624ac9d39049227e489c72c808b2c223954c7f825d26fa2f04c2a57a39272326cb728cb92f464e1ca29893123ea24bc2f4858720a26084b3b9693299e24b449d91db1f8622cc869969d1f62214c43198c525fa541480657a3926234a445997a321a241b291bc4d3178154c649592dd126a448c2c3981f1fc64124a298b49170a3cb4cca8b9923ea24bc59a942532864cec7c88931227e533c49693a7158649e46258eef332648fca2f978b0bd207ac68c893d18c24ddc9da989d2a62) (q (ReplayFast.packedGroup 6 0x5a41339507126a4a5cabf90792ec65a848818ef9258a414c78481b9269956cecc7893b23b624dc9e993452b665d7c5e099e9170a54a48878b4b158266bc9b2972527725e1c496856726b6557c4ef88ab115e317c8ea8c9d12663f8c4978b3532662ac4a3999e1231a6674bba96e526ee312c94b955d2afe5d8cb2697bb22a63be43dc87bb2b99541e49589331fc6541abc3d98f1cce24ac49b955f115622bc49d9529221e2d2c8ea893933d2022c5c28c5f23b634641fd8c9d2ebe24cc49e8fe317824f4c65894cd205e5ed44968ac1335e4ee49b2946d2e4a5e1c1f2892b1cce5d7c499893d23aa24e47f1972d1e355e1ebc3998f193a24e48178cb1178267a45c2910f169666bc9dc946d24324d94b92893112663f8c9e98e35156243cc59a993328e667849ac952b33865b74b9a97b931f245cc8b698db1db6511cb245787a68a6674ad993492f125e1cb1898f922da312ca168307301d5926b249222a8e72e14a39902325014d6e733892b23aa24e4baf8933127a3f8c80f972d1e354226733892b127224cc49e8fe32e5a3c6aaafc92b1cce24eca9491d5127224dc8ed83fb2ebe24cc49e8fe327a65334bda892d2abe1bd4844856726b624b499e8936a6b74d6ca908e34aabf399ccc7892b2ebe2f04cf48b85127654a48878b4b126624f48ea893907f63f8ca6697b5158266bc9b29725277240bc8ed8c9d196251b4aaf95211275557eb6f8e3533c24d64cce55219cce24acbaf8933127a475449c83fb1fc65334bda892d2a4224dc80b808b23b64f4c8b9916f2e6245b489898632abe3b6ca238eb53216526c34a984d1d663c1c86650f39256052c84689331fc64bd4a9c90f325e538d64958931029611fc49c808b07f624cc9e9892f02d2132471a971f08ca4c62a94c92b1cce24dc8ed91d512720fecbaf8933127a3f8c9e985db116654a4a6697b5125a62ac4958e67126e22cc2ed893d12720fec7f194cd2f6a24b4294863733d2476c9e98f0323123a044979039125624e41fd808b10f662947e59754a07340e443884b91e7e1bc4a2191992afd62ae96888710dd61bc477c98ab2abd54a64958e671166176c8ea8939127a54a449680bb2f6d4756baf8933127a3f8c9e9893b23b65e4ab7ec9331fc64a6493a96fca8e724ac5c29472aebf134c49e598f99b2399e49e8e67331d4d364958ef7269a5d7a80ad59b3312405279dcf3b3339395e429999c9ec75abca27cc9d2dca513c7b156f1af1a5bc2a28d7452f0d5176b9a9774a6574484cce4db7925636dc6dd979cab835cd4b6e539d92663f8c9e9939d216d5e467f193d3271a65fcbc8571f9fc64f4cc7983732e3d3cbe3d58f2eae3f24ac23f893901160fec4978267226a426490e96f530de613286dc92b017653c4bca940b126a1c447e95453993a67849ac89331cce3364cce5531b0de61f449d5871a6b25ee4c384dbf925624cc73383fb06b25ed449682f533be547c82b58819256022c11a98811b7d453e495949b04ba453ac4dc92b1272022c20498633135399e73395311276514c49890db27a65c7cc7989392b824cac983945d127654c486d93d331e65704a29932b28a2395cbc7545da8ba46648ea50dbaa6224ec86d914b1271436e495808b21b6161ca2989310bee54c4b3994510e365a4c79599b307f64432b39c92b28a624c42fb858728a21c6cb498f2b2a6266cc496927504ae59cc04583fb237159ce4959451125a514c498953124ea095c2fb85872ce666cca3e893d270e0ffc840951524a224ba86dd0db127254c48a5893aa70f24eca988939270e63ccce2945128a624c449e89350e1e1f9c3708e9321023b5c4978f3d2d8a3bacaca50dbaa6224ec86d8e67127a4204ce350dba296399ca298b491262436c85f9081127942feca584d31279436e49590db28a651f4a289531126242fc4958c9d1cce022c86d945316922e147969995173241247b6947d28a254c449d893124b64cec7c8923f2e8a517cb3a918d24aa2b0c35783fb23c6476ccbf91d5254e02ec1ac984ca4ab24aca288c9d2e8a59d455893a701164124a3e95311a3224ec92a992b1ee949567338b852a62346449d9453169224c449e992b26b24954cce98ff33164df44978b351bc6134c89f8bc11ee542fe49696730d5e0fec85f892f261a095c7dd934d1e1255227e6d46d1f993dd6658961126b240bc25c97b924aa4df465c99c31eea4a0c90297c2a1b724ac86d893c9ccf514449d8e6728a624c449e946f210224baa3ed453126224f4a3e95c728fa5144733893aab8f51bc840892ea8fb24aca3e93871272022cae3902f2656514c49895c1260e32746588b49170a3cb4c6a94512a6224f48ce892b21b624f28ced9b3233a1aac35792e1332a24b45618bc1228a5184ccd9725334253a4a2f946d339e24ac9c3893926565704a28893b28a624c491991d52cee534c293893508123952ce7c92f166e662cbc5999d2e72673c9ac519d925651f4a29893128a2467411993871272022c99595c1260e54c449d99b32262078c7019441216a662411782272eba4d428ccc92b27a656fc8cc986f280151f649d953128fa24ac49d953131e64f4c25d94531262022c8fa91091e6a1abc4e7892d3366476c04e92a729665c02a3ed14b127147d649590db1279442649d953123b63a2e49591e301164a9c74594413196) (ReplayFast.packedGroup 6 0x4c5409b81392b4e5bbc1629559235e62ec04f86af28994c56733892b06b24c54cf78fdd32ca547c265841b099205a4269848505ea46fc9a182672b265b3c495816909a63f748df91af20825c9ab67d67121460b14aac9659043a0df4c8796cf0d5e1164986979cae1f24ac49d83fb2686099c170803f2e1e07ac0f290a31f360a94ade893d02d211ac90d966b31ba45cc25d99a32c965bbab87c92b33de022ca9e970f127a24accf7826732c213247ca8331066666d42658948ae1f24ac01f934304ce5c3c49e892b007e0b84c48892b07f60bd401f846b30a205a4cf7893b24364d0c1338fe5244a3d64c4092ab29a23e5ab87c93d02d23f9491294bd25965c3c7cd99bcb36b66d449550e19256399cac2988706ce0d8c1b990a321c1461682891849cfb608482899b71cfa66c2870c92b2bca43828dfce671256663c5588e311586666c8df92e1170a4d9468c893b2f66487449e923d125a02ec9d3971732ca2d2449c8c9b33d664e4a9296152f2a134c6588d2918922f048a3906f24825c94aa08b9928be36b2c9cce671256663c49d893d125a02eccb28939338a5c5c5a499eb193624c4970908d013a2ac47188ac3333646fc5c2936520925ecc90e923d274e528cc9c955327a62e64a2c917b334a3e447c3923f28be4454bd38dfb1cce24accc78d19127a24b405d99651272326cb8b8b4933d62ac471892e127a65164561999b237e48f45c2936520924e9c5cc917b1f2248fca2f99a51f0e4454bd3921912766714498908d2f66487421d843922924384269892f166a652c5e0913f1ee6378c841952b338655c47a08c4b0dc2227c79d4dfb89a65c2c5e095592bda51c4870999d1bf639e4119947aa8e3663c49d970b125e2cd489f8f732bd348eccce52e19cce24accf789311276403c9708bc1303e5044bd9921d127a2b0cccd8ab11c6246fc49680bb274e659449c8c9b2bd21b84658947133964b6cc4f94f12c2a5e54be085f7258655e462495b5297656827d0d7391f4248827c3d7452cde134c5e057b39cce24ac49e892d01765ecccb28938af67399c495893d125a02ecbd9996519355ece495998f127a134c5e08ac3156224b49d3999b1c6246fcbd98b351f0e5c9491e923f125e4e04498913f2c86517c5a49049294624ecb8597e519622e649109745222a5e9ca0f8f7f28e1507e5c28f732476378c68c952b333a32e490c99c32c2a12e4a88954f283e5a3abd9c92b156224f4bd984d3178224b49d38ac32e8e399c495892d127a561417a842101760fecc43911b29e20de449d81e524da65eaba3cc9b2e8e4a848ea97c0ae8f24accc7892d127a56142698bc120922b0cccd8ab11c6246fc21080bb274e5d1c5c2936532825c94a2f893b2e1632c4b8b809d2b9e5f94b348b992d1a5a2ca36966f280a6672b34d98f1256399cba3893d12765c2c49684212b0a0274ae78d29196241bc8ed8d19156238c4561999b237e134c5e08b8532824d94b92945f04ce5ecc17a80bb29465f94cba8b991b5a31241ff96692b6257648979916b2eb07accba90a2ae8f24ec49599ef12625d1cc0f9411125a24f4ac284d317822b0cccd8ab11c6246fc21080bb274e476c370952f19620274ae7926d1e9e3b7cc9e94f12f2a4c1c9619579189256d4a5d95a1b31e666c91e99a728225684bd08b371f0e5c94a2f95e322225e9cc6c55e5abca24aab12c92b126a0ffc05d892f2f92099cb12803f0272572477b575f9256475449c83fb2ebe24cc49e8fe327a624ec8ed96bb33be547c1f59173327a5cc498690b524e656f4acd98692991677e733892b127a24e417a99dead77399c49591d5127224f4b5d80bb2f6d5aee49d91db2ebe24cc7f193d331f25aeabc3d9af32262d2c2f48b369e5f24b47fe85231e5d5c1683a9704ad7724acbaf8933126e5aec8ea8939125a0d64cf48b851582666c92b893d2f0e61a4045893b23b60fec64e8bc123de471cc7e8e2b28965324c4485e90be22d2ccd793b926ca5c9476799ad10f64b44c528b352f164a04cf0918d125624e449b835907f624cc49e8fe327a645bc9fa905728a6547cabf8eb5109a642c73d59ad9256663c49b988902822f04cf48b853336495c49985e9169666bc9b29725277224f426589cd0be20ef47ac902f06b2405cc34808b1276476c68c83fb1fc64f4ca4b94472d561324cd6916f27ea4b54bc0951f2afe3ad46588ab132161bc47fd946d1f1a4a8410f921933c254f49ac8b352a565dbc91599c29d9f24acbaf89332f0e24f48ea8939127624dccf49869125a0d6404583fb23de471ca6489cd0bd262247e5892b2e0e132c1dc83bd07f624cc7f184c9335a4b54767951f20a637446e791b4a99324ac1dc83bd1eb224bc13384c92b2604e47e58f0300724b44a5895d1234a132ca6456bb9256475449c8937125a0d64cf4808b1276476c1fd975f126624f47f193d32d7665fc49784c9099663e48b99593238e3f5409c92d51f9663f48e55787925667a449d91db23aa24e4baf89331fc64f4cbc396bb2b5e24bc7ef98f92b255e1e4958e6723aa24e449e978701765edabc3c92b2f0e557c49d952923aa24e404591db07f65d7c499893d1fc653349ad884d1c6a42241cb91c52b3650329adc92b2f0e24b42b3975f126624dc9ad955f220a24eca94893123aa24e404591db07f624f49e993452b66))))) (q (q (q (ReplayFast.packedGroup 6 0x5e6caae923316953e86aae8c60ae2b2ac4a7d4ec792563ed45cc91db178224cc89f85e922163b1c5588e7d2e2a3dec7d053799cce663c49584d317824c54497982512664e0449c8dbf33de429cb928b35284a2e1492b923d247e0d6417a83fb2c8e2b04c8994e928be40bc64e893b2e8224d462599692bc64ef4cce892b18962f0459a8ac1322653a45cc904926b25dd47da9379336259bc558979b24522d2cb8a88b32e7d5d06ba0892b1276106c98a892f127a476c17a938109963f7449c97e107f6022c1ac976b10f6562c26497071cce24ac264996501820d64cf7808b07f65f84265893b211a4c544978e09089e4b4ca968f59292e42d4acd90972b215c1e77b804f2e0e411419f8e4129b15d0649984d31279425e1318f269fbb24ac7339315125e4e04b7a996512714c5649e892b262a24e449d9967338a3f749c0816904ce476c84b95d12e8224ac49d91db262a24e4b85936f32ce671417a95d108b245fcafb96e6a12f24ac84b892b0992132c9a1841b26de134c98a89391fba4e0449d939d338a05a424282f5221e0dcc7a895ed026e4bb40a29953125606f401c816904ce4bb422c94d0b2a71164bce919f057e06740cf99530659425e264893b262a24e47ee8f712e16132c20d938126de40c40b4848505ea443c8df8267212e5e7415f96592a6a53ac8cf91a526c23f7c79593071f564efcb60536f9256663c04b99ef08364d0c98a893912763f74b8595cf1962476c265936f09a64e049ce8b37284a3e2c8248b8524ae2e64c8d8bc12e4a48fcce28c9b32ea5204b2a8e0706e604dc25884c92b4e0b14b1b965929d20f14a2f998528da3124af198d8a21f24ac8878935127a0bd401f83ff08d6463c198816912763f7498a89392702480cc689031012e569cb859559099262fa887d98f125624f42698bc133de2e148878fdd262a24e49c08f8526ca5c94ca0893b273a53a4a2f9967338a46bc0b4848505ea326c9a199ab1b7a4dbccda841b0996025cb8591db2b9e65d4658965528da3f7c09b961d333a132493095812b4e4ad473c887b1c42578c9fc8c49037e46aacd5c92b331e24f42698bc133de2e148878fdd262a24e49c08f8526ca5c94ca0893b273a53a4a2f9967338a46bc17a8c9b26864234b8591db33565744235917f189221ecaf198a52f4e39e477b95f72a726672cd5c92b331e4c5449c893d127667bc7ee93432e1632c48468d1909a62f045c2910f27023e149b2972532824e74a74945f166e46bc0b482f51696326c9b88267212e5e74b47946d243257dca9c8d293356450ca5e8ac118925e2caf197391cf266c4a958cb91ec966aecc7892b268667bc846893d05ea4c5449c893b1fba5c2cafb953909a62f045c2910f27023e149b2972532824e74a74945f1962326c8d7968f28da0afc20d8f512b4e596470d8e2f333a4894cd58e78abef24ac15f841b26864bb47a895a72cb238acafb5315927a24ec8ed892b33de24ec04583fb26864c54b8798dd216a564c09b81391f36566c7e5892b1276438404583fb1fba46fc13391af2a364dcc357951f2e62189c999570f9256134c5e0970f189267bc49d931521c22b04ccd8b8524ae48f47c48169090a24d40458fdd237e4dc49a1826703d63f8cc109885332a5c94a118f971e6e563478092cf1ca25c2c64e951712563f7449d970b1e0255fc1b183fb23ee3f2c76a934caa2f2d2ca8b99af2e6653a4c518ab12e11545e49582f52b1a132ccf784c904ce07accb095171fba3c049678db30116621498a93431276134c7cb8f372e1e31245e090e11582666c5c29257247a3e247f199952e4a508c2428b4b335e53a49a3892b09a62f04cf78b853336495ccca97252e1e31245a599af29d23bbc24282f509961324a8b923d1f12508c49a893b1fba46fc9b8934318c2558ca198b372f165ce4878989d23364b048415347a68e628c8cd5709b31e2e14ccd9257332a5c94cd794e92bc63e34b9c99b12eea6672728c92b06c636cc17a82672a7254b4c4a92b51eb23944b3890b52c39628e96093bca68f24acb878c4933de3f747f184d317822e1449d931521c22b04cd794e926ee56341b193431f2e666c92b99952e4a022c133988503d624d41fd93472f162cdc9c0889f193a578cbba96e5314659547365347b3de134c5e08b8529d23bbc9b89739333e66debba970b193a66da960d70b1939466ecc78169333a54e49e5919b08ca4b02ac6c92b1fba4c54ac6892b1fba4d0c49d93151f2e099c0f5808b310a0fec94895e51f363bcc99293471dee3f54b84558da59e569c4958e6733de3f749a1893b1f2e099c0f599610992121417a970f126a022c1fd91bf026e4bb4af296712aca0dcca9284cb2b1a562cca898a9082a0f4cc5a8459238650ccb28892b019e6332c54c23131513e5e49581eb21c2022c1fd91bf04ce46bc01c8ff51e024a44af28f969feb24acc10957f259e4b148fb5315925605a424282f533de022c1338fdd20164c540f58ff51256621420d83fb058a62f4bc2803923793fd6ad3813725da59c422c8ff4a62b24ac265934306b2106ccf7893b201613240b4848505ea5c3c49a808b07f6099c98a84b112e661e4acb901523ae4c2cac983b907323d6495a8139317a52c4b838f6b10f660fc4a453159cce24accb280bb1fba547c20d848505ea022c1fd91bf04ce) (q (ReplayFast.packedGroup 6 0x5d0449886af125e659c8f598e31a525e5c23e96f52eca215493e9068b1c724accc780bb15825d045a48b372f164b645e08b851e5a66bc9b29725328224ecc438939338a24cc6e394e928be2e64498951f237e66046588c9b127a3464c7185f72816611c7809325297a31248378dacb1c7663c49580bb15825d045a48b372f164b645e08b851e5a66bc9b297253282517c498951f126646fccc08cb1310e326c49e86af1a3224eccae905120de36b46258c490e621c8ca5e98e31e024c927f7cfef20f6462c9dd89351896659c89195e3125e40a489f85e930b24004426999ca01724ecc43970b1271621e733892b310e24f417a92d9126646fcba089310d5e402c23e96111cce24ac49e8dd92a3e6592b08d611083665941ac82cb09725d94c5e9607017e547cb7a932509964e842648143013e0ef4226915b089e3834707974926224c9c49793052c56099410e9196a64f24aca8f91bf2e8224c435785e9264e022cc77908a9bb324ac49d92d912663764a7a9741126259b48df86af229e022c80583fb127a42cc21d814921165dac1ac82cb09723f2c77b95c52e1638b48e250b39cce24acc43893d264a6592b36ce67125624f496c893320165d0449885e9125e3ddcc43932532c9402e49598871bb20fec49e92d9126646fcba089310d5e24ec805970b1f6a59b4a7a9207011642cc2f485f50bee4c1c4979209209e1bcc87090b5288e5aac0f58681294e637ca3c887310f221dc7798f492c7a4092859d0b31cce24ac49e951f32c942ce733892b2e8224ec96c89331bb2402ca7a808b1f6a481cc4383fb127a46fc49886af330244c48a781eb2d4e4384c42996506b23f2c992959b2bca42cc90456a7b31e5d045a48b851eda3cb44989865332a2f04b92923f126646fc3579131330224ecb858c9d125e2cd4b5398372c5239f4a2f918d27b1402e733892b310e37641fd893d25b224cc8df974112621abc49d900b32ca0d64a8f93252d66399c495998f25b224ccba089310bd22cdc49785f7169224f4cb280bb158266bca1f91bf2a3e660426484cb310e4c94060902f201634a46ec86af178224ec0458137214641d4a4594bd2bbe59c410b89351b8e669cc0f989f304e4accb098f4d0cd2129cacb95811732497c55897990d323274b7796612ff65c94aea97cd31aa31849109822ad675acccae98ef03d6022c83a95650422422c09b90b51dee3f2c4978f05255e43247e49810b10f24ac7338dd9127a4b6449991bf2e8224c43578bc116920d8cc438ac1335e50549d1920f170a4d94ca097252d4a399c49592d92e8224f41b198871bb24e8c9078f0107f624cc8df89310d5e24ecb858fb5240e4c1c9e4949b2b2266048988ef503d662b485a90b32a7d5a9620d9965205e0b14c5e96592d4a547c86a998129d2517cb968e671256663cba08931126646fc357893d32ca522ca8f902f1962022c5a481eb310a5104b5383832e8a32747e6572dae5a3a2c495998f17825d045a499af282a4d94b92994129d2517c658893d126624c42f485f7125e2cdca0581392f1632746f9973928da3124878999d2bc648ea7e6d1151f9942ce3d587ad2165483e733892b331e2f04ba08b49127a0d8cc438ac1335e24c449991bf0d5e483cc0f913324be5c945cc8f011276403cabf8b37287e669ca0884cb29ea49b4c4f92b32c263f04658929915624b0cbcc8699083640bc1628c9d2baa4ba4b2c96a50992517c1de946d2f026674910945126b14e8e7808dd9127a0bd496c8933237e24ecba0893108fa10e49d1952d126a3d648ee900f327a5ad44299869256a595a8eec93d06c64b649d1952d126a0bd421c91dd058e3c046ec907522d624ac49991bf2e8224c43578fb5240e4c1c9e4949b2b2266048988ef503d65e0cab296411fbe560442688552ead45ae733892b011611f496c8933237e5d0449886af0836659425c98bd2cb2522c1be916aab2324aca4d808b0cfa55fcc318fab1fbe5642a7ad81f29ea63726ecd1db12754b66269893ca2675d7c2ed86752ad9530ea6191329bbb24ac6ee92d91bb2522c8de5741927a399ccc7892b2e82609498a8b35284a67bc5c29257247a24bc17a84d312662f0449d938123b624e464e83fb32ca0d648178dbf2c8e429c5609725322648fca74945f26f24ef4733892b331e4c5449784d312664e0449c974126f22f04c128dbf33de429cb928b35284a2e1492b923d247e0d6417a83fb2c8e2b04c8994e928be40bccb28c9d1276476ccb48ec7125667bc2698bc1170a2cd4560991329d22e64499951f011624bc8248fe72aaa59bc6308ab128665e6c9148b4b269e17a4885823326113b1e758999d1cce24ac98a892f09a624cc9c0893907f667bccb493791b7e2f045c28b3506b20bd4b238ac1322653a4cb2951f193a24ecba0982526b25dd47da8ec716965e2ccb597151cf965ae733892b262a24bc2698933270224e426499652a3e0d6404583fb1276132c242908d32d6626cbaa97f3321d4ef662495e3277a66749ac97751f6a481c7ee99d707763f54b7291c526ee48e47d04fddb31e2f0459a8ac1322653a4af1902f277a6674bba99b126b22e64a8f893b125e3f747638f5d26613f76cc7892b17822cd4560991329d22e64817893b23b624cc49790492bc64ef4cce93592eea3ed490399b12dca59bc9bb8ab118c2) (ReplayFast.packedGroup 6 0x5c766588e79269208cc09e971d19895ef64958e67331e5d2cba08b49170a3db45e08f2d12725bf4cca9725247e2e6449991bf32fe24ec8ed841b193624f468c97bd2ca224d462495791ee245349df9423215253a459b9614ae97399c495998f2e822d245c28f6d17823cb449c96fd332a5c9491f8b99126646fc49888b3193634641b9927f2f7a64046248b37229a508ca749615b26636b27fcce6712564b645e0974116922e14796988712725bf4cca972532ae24cc8df997f126222cc49d91db2d2e3f2420d8cb12016671464d893d0d5e0b2c25c8ff92aa60dcc93f92992c2a5ef41d5957f260e2b04624809f335e5d2ca7496eb337d5a5ecc7892b1f92423420d974112624b6449991bf32ae14a449d98871272671449e86af2d2e24ac7e499572e822d245c28f2d1276621c49c893d25b224cc8df8bc11df645e47559585228a2b049b299412e4a398cbc894e8ad2f5a5c4958fc919625d0449892d9126646fccab852916922e147b68f2d310e326c49c893d0d5e2f047559465332a5c9491f955729d2517c753946d20525a3caf18139189267646f98fa8ad2f66748bc82cb097254e472c85f70afe476c7fc88b32d2e554c834990122760dcc79195c5286a38247069316aaaf621c49c893d25b2555c4995465a37e24ecba097909cc73f24658900b170a621c64d893925b224cc8df8bc12e822d24498945f1d4e40a47318e6526ce578c88a978d18925d14c3a94652e713aaeba08b491e5a4b645e08931125e2cd4755913f228a60dcb7b99412e4a517cba0893125b224cc8df8529125e17a435792ff1962326c49c893b1d4e51b48148e611cca3df4cad90b92bc622dcae69064a2f3663c49d99c5127a46fcba0999d23b63fe4cbf940b2aa54cae837893a9f93621c49c970b1275655e733892b18c2402cba08b49170a3db4796893b310e24e4ce28c9b127a0bd496c8933237e24c43578bc12dfa6654b92923f32ae3f241b9952524fe4a64983841b2f7a4f24b288935189255e43709557265611f416597652c2a12e48bc96591bd20eac7178ef7013e476c7fc8fa92f265ffc0f5867d125e54f48ad949d1d0243127e4d98f2e822d245c28f6d25b22f0479698871272326cb7e99952e4a48fccab8c611276671449e8933237e24c43578d1923b65c2caa98cb11ff234a47e4892b1cce663c65892d917825d045a48b851e5a6654b928b992016621c64d893d04ce606cbde846b007e132c26498092e824512c04d4e926765554bcf9809333a39e49a481392e0644bc0c9581b993624f45e089331892606c9954fc9925e2cd4ca585e9306e5d14ccf8fc92f4e4732995d98f2e822d245c28f2d332a5c94b188cb1173253a499d955530124caac0dd55712713fe6495893b211a106c8ed99c505ea46fcba089310d5e11f4429885d10c65d948348ff930d224bccb391eb22fe5744798981b239254e2b7ec9331fc646fc49d974112625bf4a03546592563f8c9e9893b338a0ffca329166a01724ec8ed893b310e24e4b8583eb1256663cba0893125b224cc8df86af2916402c7ef940303ca4f3ca0e8d2919622f045c28b491e5a02ec56099af26ca5c94ca0893b310e24e4ce28c9b127a346426584c91b8e53a4a2f93c71b825c8c294851b18c23a9caaa91ccae47663c4958e6725b22f045c2974116923cb405d8ac1335e4d94b92994129d2517c5cc893d126224cc8df86af29163f7c0f293cf1a5224ec8378cb1310e326c49c8d192e46422c06880cd15622b5c8738f8d08be11646d68f31189631242f493e72a0624c42f4893b23063c4c370953312560ffc7d497ff2706554498797291d361fc497c5723b31e24ac20d8cb1310e326c49e92d92e822d24498968f1dee51b415f999d2cb239e4b918e2b2f89370649581e52e823704119813d235a523c9638e452a9a12bc25692631ed26384729920ca78f663c495841b1962621c64d893d25b25d045a489312d1e3bdca3682bf333a596473c8e2b1c5e5f128e6d2193251439e09e81e51262439c8e6892f0bf24f1c7d457c5abc644546249745244a652aa01d98f12565074694893b127a41bc20d8cb120163f7c96c8bc1170a5d045a48f2d01762b04cd793652e4a65044988933237e1abca45951f0182621c49c99c5193634649928f511e020b1426596590992371ccc08f71173253a49838ef528be4e0c2908fa90c0624bc59b978b1b5a3124be4902d08be07840ed81d728065f12a0ec92b127a106c80580c105ea4b6449991bf2e8224c43579765283a3d4449580c1127a5bd4ba092d9126646fc49886af2016106c17a9765283a4e4c25c82cb1fbe24ecc438939338a37a47b8992d1dee41d40a195c510f6383449596f52e8224c449991bf0d5e522ca8f80c1264a4e4c7808f591f82525c8bf81eb2ba2085406891a0a83b24ac7ef89311eee507449785f92706180c7d4500b9256663c8058cb125b22f045c2974116923cb405d8ac1335e4d94b9299411276621c49c99c5193624f449991bf1262371ca74945f1fde24accc792d917822e14ba08b491e5a02ec56099af26ca5c94ca0893b310e24e4ce289331b8e53a4a2f900b0836326c49e82f5237e24c435798e3227e17a49a09383126a312c30b860b1f92448cc2c8fa91d4e5d94cce58e3925624f4ae8900b083624ecc438939338a0bd496c8933237e))) (q (ReplayFast.packedGroup 6 0x55146ee892b310e5d04498951f25b2528ccc08933303e49d496d4ddd9272022c1ac8ddd2ee251fc2659455234e421410496d0a0e341c449c91db237d621ecc7892b2e822d24c438ee525b2528c49889330d5e2f0449e98d71b723c0c68c893b170a4d94ca09725275e030405d948b1582632c4978b372f164a04a2f978f1272326cce299672dfa24ac49d978f127267149d780bb2e82632c497893125b2528ca8f998112661abca458977018224f417a847d1eee4c941f28f01058e62ec294930312564ebc05d951f2e82632cbc78939125e24f417a847d1eee4c9478092d907ca0b1cc5d8931294614a449d9967338a24cc357948b12ee549440995c322b265743d49956a607573c04f930322b61d0c3a3915d12563c044978fa325b2528cba089310d5e24f449d9051259e4c1c98d975723f6077c98b91db10aa3e0a8aed2751f82502c8ae92c4adfb34a4837970b2dfa32c45cc9739083636b4ba28c49222a0cd4a5e846b244a5e9c9928f511c2e66742659659269213246638f930f8a6452bc7c92b0116632c49792d900725d0449894a3275e24cc357948b12ee24f417a841b2f1e11f4165978523795e3e495998f06b240bc0458bc1310e5d045a48ee5170a4d94b92994125b2635c9d780bb1582632c59b978b2502517c4978fa3126224cca5186af2916547c4bb893b2f1e3dc464e92c51d6224ac82892d929465d0449886af1e0624ec29488b3208650f4999809f0ab61d143a0901525a2404c8804eb198c25e7caaa90351d625ce4cce953b26b15e3e495998f205e2f04c43974116923b945c293652e4a650496c98d7275e02ec56098cb166e5e2c940945f125e3e8c49d978f12564ebc05d8ac12e822d24c658b3725b22e145e08db91b764d3cc6b8ab124455e3eba2903518c25e3c9b09297193a32c47e6578f9256663cba0893312624b64a5193af2a3e6604bc78b9901162f04c438b491dca2e149b297253282635c05d8ac131962cdcbc5928128be24bc357948b12ee41246dc8dbb269e67447e08ff5156232c47b9924b223e6672bc7c93120065e3a81ad98f1276667cb749035333a66dc9ac58cb92565d0449892d929464ebca8f89330d5e522c4bb893d05ea36e46dd85e931964e0cb4580390c26183430b96b10116658426494cb28ce5dc4a3f841b09962524bf79512ad6324ac49e893b12726714cb3959ead1724accc78bc1310e5d045a48ee5170a4d94b9292d929464ebca8f905729d2412405d8ac1173236e46dd934f12622ac4b45966f2e8a6504a2f89330d5e17a48c2893d05ea6744c6b8d1912762cd47b996b1313a4864a38892b331e2f04c43974116923b945c293652e4a4b64a5193af2a3e415ca74904901762b045cc8db91b764d3c4988ab12d1659bcba299d13282517cc6b8b351ee66274b5889330d5e522c4bb893d05ea022ca659467208a24ac96c93af12ee528cba0893112661abca4594672996547c8c285e9127a0bd495496a6a08b4d6420d9045333951c649c8c9b28e25b9420d97652eea5fe4a9599c32ae23d0462594331f9d4ebe733892b127a4ebccb28938a75f399c495893d32ca24ac5e098872e822d247728b8526ca5c94ca092d9294624c449986af33a2326c9d79185306e24accc78fa312664b64a51974112621abc9d7918519362f04c438b491dca2e149b29725328224f417a99d11e0624ec20d96fd29d2517ccaf892b1f464b64ba089310bd2528c357852928663f3acafcc612ff25e7caaa91db32be41b4af0970b227a6672c1bcb35306e517c713892b08365d0449885e925b2528c357893d05ea11f416593d52f0a3b44c1098412156409a713d6fd32965d1488a95e11256663c96c94a3333a389cbba53d59256106c49d99c5127a0bd496c94a308fa0b2cbfc97851da24f541ff8935113e6774a1993bf30fa4e129d7c93b23b624ac49d893d125e659c13392d9007267144998dc7275e54948b487a720794ebecc78bc1310e5d045a48ee5170a4d94b92994129d2517c5cc893d25b224bc9d78b371936346449d8cb1083661d4560809d2b9e34a48378e5b1256399c49e82f507fe52f4aec4e5b989264cc6d6587592562f04c43974116923b945c293652e4a6504a74945f17324b6464d8db91b764d3cce898d730ea5ce4ba291152bc22ac4cc78e671256346490c893d25b224bc9d78b3720922e146dc8dbb269e6744c6b893b2e822d247b996e5247654accce99c31eee55c47a88e5b1e813e8e495893d25b224d41ff8fa2b2af587c7fa5887ae82451296cd2d9310e24e4cab9557237f24ccc0f893b237e5d044989275201e3d32aabd1db1275655ecc7893b310e24e4ce28c9b25b224cc8df8bc11a325d045a48b851e5a3db4cab95571df6476cb7e997f332a502cb92923f2656508c80594e92bc63f24bd392189f93663c49592d9126624f4c43893912766714cab8fc92aae3bec8ed9741237e65fca05932b17822d245c28f2d2dfa6654b928ff91a525a5c6588c9b1a3224c4af18e792eea64a478398d533623994bc69739329661d4ac28ac0a0175d048a2532b98964d84c2355579256555cb4b932b1f9232c4cab900b2e822d245c28f2d1276621c49c99c5193624f496c8933237e2f0449891db2dfa22cccca97251ff234a4ba5955309765ef41b68f51214653a4b8e95e3189631249b099012979) (q (ReplayFast.packedGroup 6 0x5af48b298690bea17dc2f48df3260e502c4978fdf12fe1bc49b086d722d211ac01f91eb234a404ca2288511e0a52048945165a5b24124c2d974120e23eac49c97e517323de426990a717825c94ad28f7120de34a48b292652092663c96c985b20e24594b5e8fab12725f945cc8f7909a6429c5e097252b4a41bc6948c9b2b9241c4ba091651f5624e47b89361266a48cca095335a092616cba094a320e24b64733892b331e0ffc7d58939338a476c8b2936132da5ed4560803f08d6099c29496bd2fca2e647bc84d3214e2f04b9295a51ee222cc64d8cb1166e5b6cc8985d10bae53a49df957f1dea555499a97a720da4d24cce55c998965724ba0892b1f5624e4cb3852923b6671445984d32b3e49fc8b494a110a2543431b559fa792184c30b959eab932cdc68c8f9f2c6e53a2932c92f166a48cc93294e92b92312c9b093bf2671572696c998f193634647cf596da0e25d044958373308e3beca1994bd1ea1459673390712e8224acb5e8fab12725f948ed99c51ee20ffc49680bb083e53c4bda91652bda45a4b3e836d0992132cc10996d08d600fccb3912f2b924d8477a982f1df6149c9eb8f512dfe4a943f987f127e165b6c2d904925b2663c8388fab12725f945cc8f7909a6429c5e097252b4a41bc6948c9b125e2cd4cb695e7310e528ccc7985b2e8241c482492d91272326cbf28b991ef2429c5e097252b4a5554bd38cb122265f5cbd8999cabcf312c68c8f9eab9324ac49683ff0176099c01f95c908d60bacc9d918f2bce3754c86947aad7b4b64824985b2946663c49590711f5624e4bf28b991ef2134c8538bc12e4a5694ce28c9b19620ffc79a86af2d7a24b456180bb083e0274a788f392bda59f41119077034e5a34ccc946d29d255549a4999caf9f616c838892b310e2ac4be794e926fe3f8cbd2996f2e853eae733988720e25d04495985b25b2528ccc78fab286e5cec2f483ff06b25ed449684d30d5e2ac48c2913f1582666c92b923d0a5240bc0458bc1211a32c44598e6b31725c94ad290031cce616c838892b310e528ccc792d92e820ffc1ac97b51582666c92b923d125a1abcb9d84d3156262e45e097252b4a405c45985291cd63eaca1b9185227e40bc045908d1962397c72c86f129fe4e0ca4d869d0d2a4ffc49d8f7721162cd468c90d72e864dfc7bd92e52f3e4864b2e8c4b277e3fcc7ce96911fee511cbd75383a0e2399cba09887294624ac96c998f30b64124a7f86f107fe0d64bda8ac13336495c91e892d0d5e5cec2f484d3156262e45e097252b4a22cc2948e6b1f5644fc817808b19624e0cbf396a3321660bc5cc84c909963fcc9fd8b3518963abcb6c996d2c625a64831952b1e4224ec68c99c32dc636e4ce897432c125812b71d7411256399c82494a320e2134cb9d85e907fe0d64bda892d0d5e022cc178b3532da4ddc0f582eb2dc6642c45985291cd650dc25c8ab1211a549c733892b20e224ec5cc81eb07fe5ed4560892d09a62f046588149087657f4b008233295a04d496690b521ce46b443d9496ac035d0449594a3331e616c82490d72e865804b049860aa4f3bcca9396f9125624ec496809f072a4554a5596632b315be6b7c90751d99400e9e4949b24264ffcabf8ef512763ddc845905728662cd4be78d1921ae5d0ca748c4b1ef64b94bcf92192cbb528c96c998f30b641c46589377223e54acce196dd2c0a5b94b9c97e519393eae73390712e82616c96c94a3331e24acc43973b0bd20ffc1ac97b5125a134c3578ab11582666c92b923d0a5240bc5e08cb1116639acc5c97252b4a3eacb2e86f120062e64a6a826731de2cd4be7990b29d23fcc972979f18965a64cce54d5b10e24acc2d92d9331e528cba08ab1205e022c8468cb127fe422c86b974321ca53a4972979f333a4d6488f955526ee32749b08c4aacbb399cc2d90712e8224ac96c94a3310e663c7d583ff06b25ed4560999b24ae48f449686af2e7617a42698ab131722f04b9295a5116614a47359185205e022c8468cb12792526c90993ff2afe3bd4845905728665d0c5cc8c4b25ea4dfcb188b3525ca5a64cce4faba5b2399c49590712e82528cc2d83ff06b25ed4560999b24ae48f449686af2e7617a42698ab131722f04b9295a5230a14a48468f012792484cabf8ef520ae50cc5cc8c4b25ea58c459a97cf1f5653a48774fab9cce41c4ba094a31256621ccc78ab109a60ffc1ac97b5125a46145608bc11dea50cc62596993339484eba09071116617a42eb92131f555cee733892b30b6663ca51974120e24b641ff83592f6a2b04ccd9257125a14a4817808b09a62f0465882eb125e2cdca5e893b04ce5cec235803f322661dccc0965d27723c04a1b82a529aa4c7c8eb875f1166476c6e394e925ca66749ac9555193a3d3c7e093bf310a3e749a994cb20cd61dec2d999b24ae644c9b2972509a62f02b9fd4a32e824124c2d893b206a5cfcc3b966ea5eb621c49582eb01160fec13394e725ea377ac5cd85b20e224acba0999b24ae66549b298b91cd25d7a74cd0712e8224b429486ab2ebe176c74c956ca0e324cc269893cb0b72e14c43d2d933d1528e96c8c5eae8324dc96cc93d09a624ac96c97411262528c49986af310e616c4978039127641c4495974112624b64a5189330d5e621cc2d892f04ce00e4c0f893d1b7636e44bb951f2c26) (ReplayFast.packedGroup 6 0x24ac838998f01762b04ccd9257125a030c5e0893907f624f464e91ff0d5e1ab45a58b99332a66bcb9293b929d255548c697e305fa38fca51985b25b2663c838892b2e82030c5e080bb1582666c92b892d23fe1abc5a599af2772327435699952e4a53a4aaa918d1262346490c893b1e6a24f40a5847f281224d4624911326ee3d6cc6b8dd302d22cd4bc597392f86513a7add07112563d6c05d892d23fe1ab435789392fc60d8c49e82fd2dea6254498893b1e6a022c1fd90751d4624ac83889392fc60d8c49e82fd2dea625483a80bb125a47fc35686af1262052c79a97589d47471c7518eb723b607acc7c4e3f9c7e528ccc792d912565d0449d91db12720d8c7808c9d2aaa022c1fd999d2b825dd44098fb52e6a0a94afa95bd2aa65934c7c90712e824b64c1092cf277e5b0429199e49c7f24d462582a526ee4c7c59a99d32eea66727add4a325b2616c838892b2fc602ec49691ff0d5e030c5e08ac13336495c5a599af2772327435699952e4a53a4aaa918d2b81502649c97e3286e24f2bf1cab123fe41c449592d9017624b43578931264a051449e80bf2fe6030485186ad1e6a24e41fd97e32dea3ddc23f9409279644d46e98f5b1c7e132403090eb21764e52bf1d4a3331e4124c2d92d91256621c83897411dfe02ec49686af1276030c5e08ac13336495c5a599af2772327435699952e4a53a4aaa918d2f3e2e6449c808b07f624f481a999d23b659bc9ac97752fc65e6c7da973504ce425409b846b240e0bac01f96550326557489650bbb2d242ea8ffd07125b224acc2d951f018647fc05d8ac13336495c91e892d178224f464e89392e623f8c49d99952e4a5694c7793251e0255c4658902f28da5704a749913335e2cdc5a59213329624d2ae0d4a3331e4b6468c9219127624f464e89392aaa4d64a95999d338650dcae058efb10e41c4495985b29464b64cc78939011663bc84580bb1582666c92b923d2e623f8ccca80c317825c94ad28d19127624b41fd893d193a55c4658902f28da4864a1e994b32d224c45a5934f335e2ac4a748f8d2aaa53ecc38543db0b6663c96c8d19193a666c92b923d332a569449c902f196251b490c893b127a5e249ac952b333a670c7bb96dd24025cd2ab8d0712e8224acc4388132e6260847f181eb2a3e030c8ff98ef0176030449c808b07f655c4a1e98f533923ab485a96ab288e5104b4d96af258a630c7cd9816ad5f4b64cc794a32e8241c4824892b30b602ec55885291582666c92b923d332a030c5e097252b4a2e6464e893d125e2cd490097b12aaa312c8c693771a324864a2796af116639acb3797432451672696c907112565cc4c1090511fc607aca8f80c323fe63bcce4892b2e8241c496c80bb2a3e204c2948e9731ea24f48ac94bd0d3a22cc37a91db1cd6611476291d11d7e3be28acd07112565d0449e82eb0176547c409852922b20304061893901160fec9928f9b1e020a9468c8ef5238a4064495988701160fec01f94e7212a499c7f25019925e4064bd896ad1a525bd4ac48e77302a41d40a5844b1ce1672681d8934aae341c4c439741331e528c96c904930b624ac05d8ac13336495c91e8fe3332a030c5e097252b4a2e64c109051193a2d2ccd794e92aaa4634ab892d91256528cc2d90712e82030c5e080bb1582666c92b8fe3332a5c945a599af29d25e7c498923d2b4a608482880c1017e24e449e93711a3267241758e3b206a5ce4bc58b372aba4bd2ce4c92b20e2528ccc7974125b2616c05d8ac13336495c91e8fe3332a030c5e097252b4a3274cd794e92aaa463490c8b993042414449a8c49222655749bb8b373392513aab8c92f166a55745588c4b2f364ddc68c966f33a64864841952b338655c4b5799db26e94066495985b2e82528c838988725b24124cc798f5102602ec560999b24ae48f4cca80c317825c94ad28b992a3e327449e892f166a480434e97b12aaa4064625918d26ee4864ce9925929854806c2d8b35322653a42698bc0b1eb5d04c7a9200af6341c4ba086af230a5572c79d07127a63f8cc794dadb0b65d04a519887331e326c49c8b9929d236b4aaa8c4b2f4e444c90c97b12e79652e4958e6720e2621cba08fab127224ecce284d3211a0ffc7b891db329624bc133846b007e659c6f9892b2e8241c4ca5892f007e11ac133893b23b63eac49c8f7111665af442a8853216e4284c10927f2f2a502c983892d0a4e1abcb6d4df3a3d645fc7ef8f311be640b4c039305225e3c04bda892d0d5e5fbcc7893c92afe191c76e8ef50e6244eaca5d2d920925d04838985b2946663c7d5893912765f945cc8f7909a6429c5e097252b4a476c45999c51a325af464d913f0bd2610cca5922d125a2b0429486af1cd62ac4bc690e529d25554bd392192ffe24aca51985b25b2663c64d84d317824394a749555127232c4370996718962cd48908f7b2a565ce4bdf99c2afff528442a88530c6e4284bff927f2791652eba0904930b624acc43907129464b64cc785e91f5624e449d97e517323de426990a717825c94ad288b31a325af464d8cb116924514a7495552f4e4864ca5974120e224ac42a88532de64284bca892cb297528437099671896652c89097bf2a115af6b5e893aa42741c4ba086af0a524614a1992131de95af6838892b2e8222cc7d58939211a0ffc7b899c523b6)))) (q (q (ReplayFast.packedGroup 6 0xfec49e91ff31aa24ecc3198f306e65944264841d309a5f6425390c2b1ab24ac733986331aa635c5af8b5d23fe24e404583fb127a24bc89f89312a16072c1ac8f1b083a5f647e59683238d618ec31924930de4a32c31ce6720e25d044958fe323fe24e404583fb127a24ecc31892f166a54ecbd285e92b7e63cc269929130ca652c75a8ab12fae6324bdb89352afe2b0444f86d51ef65b1cc738fb2aa77399c4958b3523fe24f449c8b4b2f165edc5605863a0e23f8c9e9893930c66132948d071310e63cc3558fe3252254ec98391312fae15fcabf987d23314a36733892b23fe24e404583fb127a0d649468f1ab0df49244958e672e8241c449c893b1fc64f4c8ff893d2f6e24b4a9d986f31e661f4876857f1e5d4926733892b20e25d0449c92491a3224ec25484a7127a47fcbdb892d0d5a3c6c80f83592fb22b0420e902f19623a647f193d301160fecc3798f321da411cabf930d1f5614a449a8e912f564efc98393e12d254c3696c985b1256663cccd9257127a32744988b4b09a666bc986936527724a04cc2972528da48648415249a492399cc2d94a325b2663c4958d19127224f48ff97b71582666c92b902f19623a6464e9531166a61dcc8993b9250251b4aaa97b924324d64b6e952b1dd25302c26d887125624e41fd808b06b247fc133959302726132a98d887125624e41fd808b06b247fc13395930272613274cce67125624e449e91ff2f6e3c6c80f8e99310e24ac49c91ff01160fec59a8b372a62099cac9818323714926924893aaa63399c49590712e8224e449e91ff2f6e24b43568fe327a6022c1fd8b35166e099c8dc84d3007e461449a94332a613a664959071310e3f8c4968ac11d321ab45a5975f31ce660a8ffd7411256616c838893901160fec49e80c301762f044968ac123fe4c7cafc88132b862d2c37a8fb51276476c979892f166a17bc2f883eb2f163ff4aa9959b2b7a5884c6b98d51f955886b109738ab7b4b64c2d90711256528ccc7893907f647fc49e931f2dea57e4ae1893108fe4bcc49783eb1276476c7da85ef0be23ff4aa995bd30d244d468c80c3178202ec560999b24ae5e1c9dc8c9d26ca5c9495c9555231a4864b749083060a0c046258c751ec54bcea5192d91256663c838985b127a47fc98f95f92b8624c468c80c3178202ec560999b24ae5e1c9dc8c9d26ca5c94a8f92b92aaa463490c893b23b63ed423f814b16965bd406080bf1eee4dc4979929d1e0253cc84192071e4a5d04838892d10263f8c35699092ebe3a84973956c9e4b4bec7925083a9465d0496c998f2dd25ee4841952b275a670aae1d74120e224ac05d892d102614a42f495c3125e3c047bb9324abf341c449580bb158247fcbc380c3178257e42f492b920e2528ccc792d91256616c0608e3b25b224acc2d907123fe57e42f48c9d01862f0405d8ac13336495cbc393b9127240bc658946d26ca5c94496960f2b8138ee85191ff2bf217a45a580bb158238ec59a978b193a030c5e0999b24ae5e1c9dc8939205e32c4a3689311a32486449d931f09720d649b29725125a547c1fd955526b254acce196dd2e6a5ee4cb483e520ae379ca8752b9b0b641c4496960fa9d21ab4b074e3ba0e2621c495893d23fe61a4afc931f2dea17a4498847f226a24ec0a5893906b2030405f85fd303a38ec9798185257224d48ed8ff12b2557e696c974130b641c44959887193a030c5e080bb1582666c92b91ff2f0e4ee449c902f196251b498f84b906b224f4b7a93652e4a24b4a8f80c1017e022c1fd892f04ce3ddcc0e93252bf23c04164904f0a521abccc085f72b8253a4bd59443203e4b147c09704a09f41c496c985b125624f498f892f12723ddc9928c9d01862f0405d8ac13336495c8ff9787277240bc658946d26ca5c94b6f95c0a63f24ac49c83fb127a4c7c827994b1262525496c892b20e2663cc2d94a3263e32740618bc101762b04ccd925723fe5e1c9dc8939205e32c4a3693652e4a24b4a8f9057333a53a4aaa9358a92b24bca5e980725964c9409c9494a09f24ac838998f30b64b6449c931f01862f0405d8ac13336495c8ff978726ca5c9464e978926b24ee48178cb128da667298fc92b2e82528cc2d9071331e4b6498f80c3178202ec560999b24ae47fcbc393652e4a4ee44968c9d12723ed481d8931169624ec8ed9297240e4bec4978b372dbe4dc4bc5979f2aaa40d4b9c918d1fc66674827945ca63f24ac838998f25b2616c62589351a52030c5e080bb1582666c92b91ff2f0e4d94b9293b9125a547c49e8c9d12724c7cc2d94a320e224ac49e893505d6312c05d8ac123fe5e1c0618bc112720fec8278fe320a253a49bb99712946616c495998f20e2621c96c904901862f0405d8ac13336495c8ff9787277232749b29725209e3f8ca749555231a2e64c1081eb125a24f449d94bd0be23ff4af2999d166a674cbba5971a64a3c0415292fb32e14c7e49d8d1920de476c98f82a5264a52f482b9286a63f616c4959071331e4b6449a8d19127624e41ac893d05d6312c0618bc101762b04ccd925723fe5e1c9b2972527720fec64e95bd263e371c9008f9eac1f4124495985b158253a4b07975f31ce49ea827c92b20e23ed48ff893d1272413cc319997264a24eca5e91db240e4beaccbc92b1272022cccb51ffb0b6528cc4392d92092) (q (ReplayFast.packedGroup 6 0x47fcba0985b2946663c86d926f23b624bc9769525211a4a746588169166e444c62484d3178248d492b923d1f12491c37092b5305a4cdc8bf90a710f65c94c52963133e2524caf5893b125647fc838985b338a663ca5192d9189258c48ed93372a4a32c493f892f04ce134c5e08efb204a4724a8e940b259e2b0479d81a5033e5b34bd64f3ba2e65b7c79d90f7301957ae779963729d24ddc9da9349333a12e4af5526fae8241c4ce2998f127647fc96c94a330b624ac73390db125e4bb40b48b37222631242698bc1246a495c91e8f89248e5c2c8ed91751962554c853908d2e4a4a74b1899f124de6674b93887b10f26294a4993492f124ed464d937707f60d64bda5727b0b65d0496c907123fe663c49d892b338a528cb8591131892134c5e0923524ae48f47c4924722ea429cb9299f121b624bc0b491db2aa64bb4846929d24de6674b1884bb04ce1b848f5917f1fbe574495a9727233e426473c81a1033257b49da912b26ed5ed6a7497b5337149be8ff893b338a476c370847f10a64ad48bf50dbae8224ec8ff9071338a1b8471899dd2652476ca5088532aa538c649594a323fe24ecce2985b20e25d0496c998f1892134c5e0923524ae2ac471893652e4a58c4c20892d21b6444c91e8f89248e1b8468c970b23b641bca5091752aa653a493b926ea65347fc49d99c530b6528c838974125b2663c837970b1a52444c62484d3178248d492b923d1f12491c68c8fb133ba2d2c994917524b653a4b92979f24dd3ec68ff893b2e16652c7d88934ad8b24ecba091ff12625c2cca5893526c25b1294cc93b23fe4f4cc79929927515b16ba0892b338a47fc49d90712d8a24c42f4970b329648cc7b88fb1277e3bd4496852729a664147e980bb29e21fc4bf690a10cfe4fc2909d8212815671649d99c523fd6646c2d90493321496ec2d925b26c93ec6ba091ff1f624d8483892130bd259eac07d80f279147fe495893923fe0fec045955d125e099cc6a803f237163568248e671256528ccc792d930b63274c6a8939127a47fcbdb8ac13336495ccca986317825c94aae8b37322653a4aaa97352eea54ac49a8d1917323de4ad2918d243224bc49d84c9125a0d64bec8f1b083a420cce196dd251a40ec2538b4b21865a02aaece6712564b6483894a3331e4124c2d893b23b63464c6a8b991ef224e449e91ff2f6e2b04ccd9257332a618c5e097252b4a24b464e955d304217bc91985bd26ae2d2ccd78ab129d255548c692191e8e41c4a518e6712564b64c2d904931aa2e647bc8939127a47fcbdb8ac13336495ccca986317825c94ad28c9d127655749198b4b335e53a4aaa918d125a17bcc1097e729363bfc1ac908d01164ffcc4d8fb52b813d1e49a889f1e8e5bc4841555d9cce24ac824985b2946663c83892d91dfe24ec8ed8d19127a1324c6a8b991ef224e48ff97b71582666c92b999530c62f04b9295a5125a0fec1ac8f1b083a42340458c9d2aba461479a86af12622d2ccd794e92aaa463490c92072b824d6477997f32a566674ce184b927965b7496a91c72e6a399c838892b127224f48ff97b7125a1abc498939701160feccb480352d3e07d48dc555d9256399c77f893b23b624e449e91ff1e3642341fd955d28da4a341cb90b525924db4904546d9cce4124c2d892b331e4b64c4394a32aba3bfc68c893b127a2694c6a8b991ef224e48ff97b71582666c92b999530c62f04b9295a506b240bc846808b07f63274658994b28da24c45a59219335e53a4aaa95c126b23bccbf9952b333a3bec9cb96b9338612e423f8ef522065b74bdc901d1cce4b64ba0985b310e24ac378893907f665a449d91db30c62f0449e91ff2f6e24b41ac990b1582635444f93bf0daa3fcc7df884d0eae4cb4c7d95db216a5ce4ac98ec8a03b312c9bb901d2f162cd4c98844708926294afd5207a0e23ed4903555d9cce24ac82490712e82663cc2d92d91a3224ecc6a8b991ef224e449e91ff2f6e2b04ccd9257332a618c5e097252b4a24b41fd83593216327449a9789286655749df918d1dea4d6490c93fb2a562d2cce199af2dba53a4b9a4eff9cce24acc2d90712e8224ec8ed98d5127224f48ff97b71582666c92b999530c62f04b92892d1dfe39dc49595fd1cce24ac96c985b209241c4ba094a32ca207946da98d517323de449c893d23fe5edc560999b24ae6654c318bc12e4a56944968f1b211a022c3578529116639ac558943d279a3eacbe78b35251a0e941d38fb52f3e4c74b9f820325e150f6733892b30b64b64c6a8939127a47fcbdb8ac13336495ccca986317825c944968935207650f2afecb4b2ca205140f28eff127624e41fd99692bfa399c495974120e224e41fd996923b6618c49e91ff2f6e24b478d98d501164a341d283a71f6a42d498e98cf3132482483a957f2d5957f68248e671256528ccc792d930b624e464e98d5127a47fcbdb8ac13336495ccca986317825c94cd794e92aaa4d64a958d1917323de4ad2918d2432079449d999d33863ddcafe96dd166a512cb4097b89cef24d4a1e8fb5240e5572b28ce671256616c77f893b23b6635449c893d23fe5edc560999b24ae6654c318bc12e4a24c4b288e6712564b64ba08931127224f48ff97b7125a4a3481d90b51cee4822b28d94b2879618e269893cb1ab24f4c6a84d3178163564958e671272) (ReplayFast.packedGroup 6 0x4d86c2d9049127624ac8ff90712e824b64cc7970b211a41bc9e98b991ef2134c5e090a72e4a569486d8d1926c243dc9678efb2a7234a4a198b37267624ec83891ff12566714ba092d928664d8487b92cf1df64144c1093bf0dc25c2c86d921d07fe652c81f9807297a3e14496961d1ea2642c29199e6a67767c4cce9637267550ce8ff90712e824d8487b92cf286624b481f8e30a1ef616c824892b25b2663c8ff893b2e16423483793d317323de42698bc1214e5c94ad290db1a3243dc49d974120e247fc994954f207e67744965329ae8241c48ff893b0dc25284718932933ba214c9c650f7925e2cdc87b803f239267c4a9c999d1a5258dc99d50f7925643dc96c90492e8224ec8ff892b30b641c4a51892f26e22cdc9b0970b196241bc9e98b991ef2134c5e090a72e4a569486d8d191ee245cc05d951f2dea2b047e08d2932262d2cb6f978b2f3e36b4b9c9034a1ef24b405d9172a677528cc2d92d9331e3124b188cb1173253a499d90f721493e1682491ff12765d04495985b29464b64cc784d317824f4c85397251f0a24bc59b8b9916966644bcf937122265c2c7bc95a521b602ecb7a8ac12f165ce4b749107313a57a28b9d0db08b241248ff893b12566714cc794a330b64b64aa7837321b648748b9970b331224bc0b4937104ce2cdc8468cb127a62e647bc84d31782429cb9295a51b6e5d8479890992b025a3c4298e1f30b64124ba091ff338a24ec83892d91cce24ac86d921d22e624bc0b48f312b02214493b970b211a5d8494e8f71166e4d84658906f27a62e647bc84d31782429cb9295a51a323beca8e91b12b464d2c56091032f0e2d2cc72978b203e3c6c6d64e1f9de6387cad48ac1322653a4bcf92e5333a39e4aaa999f19365ce487b8fab1eb94f4e83891ff21b648749e98fe32f25436e49d907123fe5f94824985b25b2528ccc791ff21b624d41758c4b09a62f0468c8b99214e3de4b9295a527a2326c9658fb72dae2cd481f8ac124025554bd39219294624ec96c988723fe663c64d955526ee3464b85994b196244845a5952b2f1665f4ce14fb7a09247fc49d998f25b2616c9e88c9b17323de42698bc1214e5c94ad290db189624d468c8d292e1641bcca58f9f169653a481f8fb6a59741248ff893b331e4b64c2d93d119362e647bc84d31782429cb9295a521b624d41758c4b1a3224bc59b92cb02d25b5cb128d2915825c2c837994b1f3e644cbf553d1925647fcce2893b0996132486d893505d64f4496c892b294624ec8ff904930b6663cba090db126a40fc560908d1896134c5e090a72e4a58c45cc8f792b4a59f486d92f5126959f659a92012cfa4ddc0a0814b206a5c2cca5966f196243bc5a58df1333a435c88f567da5b24124c2d98872946663c49d91ff125641c486d8935207e2b040458c4b09a62f0485397252c622e647bc95a52cfa0ffcc8994e926ee4b1c79a9185205e652c8778b4b2f163b64890999d286e5fcc0f581e521463b7c992803525f6603abf9d88725b24124c2d892b2946663c49d99c523fe132426592c704e6436c49a8c4b09a62f0485397252c6240fc560991329d22e647bc95a5205e43bc9bb994b16965e2c76c9121333a11fc84694372fe644d42318f2705d661b468c92192a56670cb6e84b92cfa4bac8ed984331da5e3473694fd338265e2bc6d4a330b64124ba0978d1582312c9bb971915624f6a9e8c92f2596601c818996702d24f4401f846b3276445c83a8fdf336a0efc04b995908f2476c901838523d662fcc93502f92765c2c8ff52c7a946616cba0893b23fe41c42698bc121b624d481f8ac1322653a426584c91896429cb929631258e4b64824985b294624ecc4399c523fe663c86d8c4b09a62f0449a903f1582644ca749377205e429cb92963117323de4ad281eb2dfe32c4ca590ef16965e2c8ed95ed1db245cc3cc93491cae5282963d2c7046260a4788970b25b24124495893b2946663c8ff985b1a32436c62584d31782429cb929631126a40fc560991329d24ddc5cc8f792b4a132c26492c7046260a4c4e9219046a08dc8468cb1329644845a5952b333a5e2cce1847f097250dcc3097f32e72582ca8582c32e915bfe49d970b23fd59f686d8935125a40fe4958e6723fe24ecbca98f3207e59f4b7f50db927647fcce290711256399c86d9175127667144958e6725b25d048ff985b20e2528c86d970b32965cac5a58cb126c241bc8ed82eb09a62f0468c97e532da429ccf197252b4a2b04cd794e92f3e5204cee892f166e4dc4b6b978b2e7234a481a8daca90347fc49d99c520e25d0449591db21b64d84cb6908d05d65204c238efb286624bca5e846b1de662c4bce5175925a5e5481f91752cfa5bfa86dd74120e247fc49d998f25b2528cc2d892b1cce436c4978267166e444c62484d3178248d492b923d1f12491c93783732a4a4bb423f92ad2ba242646db97e5214e5c94b1899f1333a39e4bc493b519364ddc1fd97b4a55b24ec8ff92ed21b649bc37099c520e224acba092d9127647fccc791db125e587423f8d2920de54940b4826709a62f0468c84572fca4ab48cf8f2b034240145a587971936540c59b9425332624ac658893718be67a45c282672f923cb4a0c8935189266548898f892e4a491ccf897892c8a4864a74920b2bfe4d9c7c252eda0e224acce2893b25b2))) (q (ReplayFast.packedGroup 5 0x4234a0d95d92a4a449c3d39552af2b24d4175994b2f2a4874ce28e672efe24aace2d5530f4e67129e9d0db16923cb4cca84d317825c949e9979e9fc7436c4988fe32532134c93a57b1a1b624c4bd890db1262134c5e09145214e3de4c20892f166e134c5e093611732436c4988b492a4a58dccc8993326ee528c6249739305e4d749b38faf2c3d528ea5196e8a28b652c6249377228a53a2bd8c9352e16652a9e9d0db09a62f048a294e8b083134cc2090db12622f048a293d32f6224ea9e9d4e9329631249bb50a7a14e134c5e050a7a14e436c5a48f6d1e5a2b04ccc936527a6312492089352226491c68c97252c6267c490c985727a624d486d8ac1333224b4a7498f333ba2ac4c4393e91255615e9bb93b5247654acce198572d8a412449d91ff2fca41c2824d049166e2e64558985b218224aa841d083127563cec79893aa5b34b64b9a59c3b38624eacc7d98f33395ede73397b71255576673395d9125553a6c2d94e8b0af4b64cc79856b3bb47fc83899dd2e8167c696c99f09edb616c7b653b9a5b2616c9dc55a5a5b256929bbd4a326ed53e6c2d94f8ae1747fcb85893aaa23663ca885739b0b65ce294bc93b252e5d02796d85b1e595e7ea51979eac63528cb185967a3fe24eccb3892ab38b671481e5847b38a611c8385553b38a554ac0ed81d12555e56495979523fd4d96c2d9364b08361048ff5049a09259bab0fc92b338a587a90cd98f243154aecc7952aa74f4e9c495508da11a24aa923d4a3248d444e8899740a24f24ac893893aa43b00fc4954faf9f5e47fa7f1cfe320e15496a9291fea6c347fc370893aa3b7476c49d506f84ce24aa7bcc0bb1255429e8ff970b12754f4e8ff893b21b624c4b85994aa1b7412449d91ff30b624accc792d9310e34642698bc121b64f4c5cc90a71ef25c94ad2970b20de42349b089351896652c5a5921d2a7234a4cd79361207e24d2cd7cac1335e40c4a7491171f3e386c6e68c9b1bfa3bca818d2d930b641248ff893b1256528cc43998f166a436cb85908d243a54e48189361126a652c5a584d317824f4c8539725189658c45cc8f792b4a4804bc593771db24934af4521da5b24124495985b294624ecc43998f338a41c48ff90312e164d8449a994b1696134c5e093d3214e5c94625963105d60ffc5cc8f792b4a436c90e8efb01824a8c01a8ac108b266bc88e91b3231e53a47ac9377294221ec85b892b07fe099cc5297dca16f2cd4bc58ed9249a48eccce8853216e484caa9503192564d8449a82eb07fe42349e990db125e40c4a5e826702d2445c01f846b010a386c90193251de6038c8d884c90232066c0cb98bf1bdd) (q (ReplayFast.packedGroup 3 0x4d948538fb109a62f04b928c492c6224c449a91132d8a2cdcbc593b920de3de49d38d19156253e49bb93b5313a4864b858cb12476027420f97b72a56663cae78c9b3386472496c9083237632e4c4395112d1a512ac43d8871c795b1686d96c49f63436cb62892ea3b7436c49891db1f6224ba8edd1db1fc64f4c86d90a732ce41bc7bc89312f2a444c7f190a72f623de47b696e52f6e326a7b6cd191fc65ec488990db16923db47969995214e134c5e097252b4a627490c93b52eea54accc799c31eee12e404e981d211a3bec0b8902520ba03f4b8081432d1e544465c8cb12a4a4a5cc235025a04a24aa846c41f013a) (ReplayFast.packedGroup 0 0x127a436c4988f2d2e16652a796d0db16923cb48ed8ac33332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000000000000000010000000080000100880000000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000000000000000010000000080000100880000000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000000000000000010000000080000100880000000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 87, 91, 100, 123, 156, 231, 234, 250] 0x4000480000000000000000010000000080000100880000000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
