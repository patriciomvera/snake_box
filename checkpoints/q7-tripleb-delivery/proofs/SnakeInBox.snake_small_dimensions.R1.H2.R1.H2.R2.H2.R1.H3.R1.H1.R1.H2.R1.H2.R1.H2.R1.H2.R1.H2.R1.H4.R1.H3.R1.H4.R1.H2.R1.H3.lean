import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb956b236)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5602c)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf05d9256)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3946686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd85a9248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x109e0c416)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120890)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfedf63ea)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe3dc024e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x114e2226a)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14620c11803)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf85e925a)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1348b8)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd159b244)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x103e003fe)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1298a2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb155b2b4)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x11b62f26e)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13623c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf45e1258)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdbdb035e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3545a895)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x10ce12422)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16625449883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xcd593242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x101dfc260)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c6b8d3)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x11762744c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f88e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf025c)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3ac568ab)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x111e1c268)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x107607262)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xecdd2254)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xb5563234)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11f637270)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x6704e)) (.fork (leaf 0x1822844f899) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf25dd256)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12581a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ae0e41a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xffdf83ee)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x128820)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13683c)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x15222414809)) (.fork (leaf 0x16629c51883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12e8ac)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdfdb836e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x110e1a268)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x105e04262)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xeadce252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb355f2bc)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x1388c0)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc05792f0)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d82a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb2362)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x14227c4e89b)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10de14426)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcf597242)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x102dfe3fa)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe75c738c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738e3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13783e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758730c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf23e2)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1422744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe2dbe24e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd65a5348)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x108e0a264)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x85)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee5d53a8)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11b806)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12163b272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf15db256)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd95ab248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x10a60d418)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11562326a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12222408809)) (.fork (leaf 0x16629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf95eb25a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdf5b736c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619268)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd1d9c336)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xba15426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xb255d2b8)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x11c63126e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf55e3258)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b1360)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x10d613424)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xce595242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x11862926c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfc5f13e0)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12789e)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13583a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd5da4246)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762bc558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x132834)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xeddd4254)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb6565234)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x139842)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12c8a8)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x10c611266)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130830)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x116e2626c)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11161b268)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xae15429813) (leaf 0x123896)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x106605262)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12a824)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xb4561234)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2022043e861) (leaf 0x11e635270)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf75e725a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b3364)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615428)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122894)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff3fc)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63cc758db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc758e3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11a62d26e)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc8589310)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xfe5f525e)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe35bf24e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2043e)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b414)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12b826)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb8569236)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x13224444809) (leaf 0x12263d272)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5a034)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf0dda256)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd8daa248)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d264)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xff5f725e)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x114e22442)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x18620c21803)) (.fork (leaf 0x15629451883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10fe18268)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x20230440841)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x131832)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11be3026e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3a473867)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d88a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf4de2258)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdc5b124a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2dc4f897)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a625449883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1025fd260)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc6d8d3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1f61ec3986b) (leaf 0x117e2826c)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 61 [57, 53, 125] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfbdf03de)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12781e)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd55a3246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10760740c)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023f460881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xed5d3254)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xb5d64234)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11fe38270)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6a054)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12c828)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12589a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x133836)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1005f93f0)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x1368bc)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfadee25c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x123816)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x105e04406)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeb5cf252)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x11de34270)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12d8aa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b324a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2ec4e89b)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122814)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff260)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe7dc8250)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1378be)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12f82e)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2844e89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe2dbe37a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x113e2026a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x124818)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x10960b264)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xeedd63aa)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xb7d68236)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x121e3c272)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf1ddc256)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd9dac248)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10ae0e264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xffdf825e)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac668cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x115623444)) (leaf 0x1be36c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1c629451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e82c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdfdb824c)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619430)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd259d338)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb2d5e2ba)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x138840)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf5de4258)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdcdb224a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee35c5b897)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10de14266)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xced96242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c7250)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x118e2a26c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfcdf225c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe25bd24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac5d8ab)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1358ba)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd5da4346)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23542c855)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1328b4)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d5254)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6d66234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1398c2)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x79072)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf3de0258)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb024a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3544e895)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x121892)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1308b0)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x11762726c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1622bc568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b434)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x106e06262)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xb4d62234)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x20220438861) (leaf 0x11ee36270)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf7de825a)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f89b)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134838)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb0d5a2b2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x11ae2e26e)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x120810)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfedf625e)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe35bf37c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668c5)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11462126a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x109e0c264)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12b8a6)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8d6a236)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15224444809) (leaf 0x122e3e272)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b6c5824f4b9db62c0a7a4cedb16013b6676c8aea9e8f3b645744f459db22b9a7a1ced915c93d0676c8ae29e7f3bfc56d4f3d9dce2a1279dcee715053ce67738a809e6f3b9c53f4f359de6298a776ceed14a53cce7768a509ddf3bbc5224ee39dde290a77cca351df23b8c5134f319df2288a797c8fd0d653cb647b81069e5723ec0424f2991ee01d2793c6a512193c9647f80811e470c2c06f4f2184f63ad278fc36b1e3b14fc2dc4f1b83f6091a78cc5bf0a66165278bc50d0a1e246a78ac90d0d3a20cc4024f139d7e118438584569e23038447f4f0f98263054786c1fd12113c2e5fa8ec317ed3c26316862f0c6218cc75d86f70df2246a783c1cb0a921882782c07100dd3c0e4808595130e164a780ca5b14ba3b7e23589029db32b7c7608ae09db72bf42a58afe9dd32bb44a88aee9dcb2c6458d8ee1825215ac4804edd96163b245864eeb894e02a44824efd95962b244a68a9e9def2acc0658ab49dff3bfc5628ab3156a3bc477f8ef51dce2b1477b8a75150a2a5c77f8ee71de62b1477b8ac715562ab454f8a9315063bf45394ef1951225245454ef7956a2acc535893f14d93bfe77f8ef71dce2a1c77a8a791de229a47768a591dd63b747708ee51dd23b6c76c8d8b1b1227a276cced913ed3b6e76d8a049dd33ba45074ee59dca2872770cee114593b7676e8a3c9dd73bac5254ef79dce3bd47798eed1dde2a6c54e8a8915162a1453a8a7714d629b45328a53148a3bdc7718edf144a289c5108a151c5a284a77bca35145e28c40688ef69dff3b9c77a8ef3155e2ac454f8efb152e2a1453b8efd94c6296c49c8a5c9df72a7c544894515153be677c8a111d7a284a77ccedf14293bde27388fe9dcf29ec7638a7c9deb3bcc7788a669de73bcc77a8ee71dc63b7c51b8a39146228945138a21142a38ac5094ef59dde291a779ceed14a93bc67788eef1dd62922778ceed14ad3bbe51f8ec514813bb65268ebf149d3bae76e8ee714753b767708edd14553b867728ee114353b967748ee514193ba67748eeb1b12361c4f34eeb9db227d2774cedb14053b9e76e8ee314513b767708edd14313b867728ee114153b967728ee71b0e36144f24ee79db227ca772cedb14013b8e76e8edf142d3b767708edd14113b867708ee31b0a360c4f14ee39db227c2770cedb13fd3b7e76e8a071dbe3b846c08d7f13bd3b8676c89ec9dbf3b6c4fd4edd9dba3b7c6c18d8113c13b7e76c89ee9dbb27f476dc8fb13f13b6647b89ea9daf00244c2800a9dab00244c1800a9da700244c0800a9da300244bf800a9d9f00244bc800a9d9b00244b1800a9d97001449580069d93001449480069d8f001449380069d8b001449280069d87000449180029d83000449080029d7f000448f80029d7b000448e80029d7723f447c89169d7323ec47b89149d6f23e447e89129d6b23dc47d89109d67002c47a80089d63002c47980089d5f23540054ead91a6002a755c8d100153aa63e7800a9d4f1f340054ea58f96002a751c7c900153a8636480069d3f1b1c0034e9d8d8a001a74dc6c3000d3a6636080069d2f1afc0034e958d7a001a749c6bb000d3a4635c80069d1f1adc0034e8d8d16000a745c68900053a2634380029d0f1a140014e858d06000a741c55f000d3a062ae80069cff156c0034e7d8ab2001a73dc557000d39e62aa80069cef154c0034e758aa2001a739c54f000d39c62a680069cdf14a40014e6d8a4e000a735c525000539a629180029ccf14840014e658926001a731c491000d398624780069cbf12340034e5d8916001a72dc489000d396624380069caf12140034e558906001a729c481000d394622a80029c9f114c0014e4d88a2000a725c44f0005392622680069c8f112c0034e458892001a721c447000d390622280069c7f110c0034e3d8882001a71dc43f000d38e621e80069c6f10ec0034e358826000a719c411000538c620780029c5f10340014e2d8816000a715c409000538a600384070009389e00384050009389600384030009388e00384010009388600383ff0009387e00383fd0009387600183fb0001386e00183f90001386600183f70001385e00183f50001385600183f30001384e00183f10001384600483ef0015383e00483ed0015383600483eb0015382e00483e90015382600483e70015381e00483e5001538161f080089c070f7c0044e0187b600226ffc3c5001137f61e180089bf70de40044df986ee00226fbc375001137d618b80089be70c540044df1840e00126f7c205000937b610180049bd708040024de983fe00126f3c1e1000137960ef80009bc707740004de183b600026efc1d9000137760ea80089bb7074c0044dd983a200226ebc11d0009375608d80049ba704640024dd1822e00126e7c1150009373608080009b9703fc0004dc981fa00026e3c08f0009371604680049b87022c0024dc1811200126dfc06d000136f603580009b7701a40004db980ca00126dbc063000936d603080049b67017c0024db1805e00026d7c02d000136b601580009b5700a40004da9804e00026d3c025000136960028023000d368e0028021000d3686002801f000d367e002801d000d3676002801b000d366e0028019000d366600080170005365e00080150005365600080130005364e000801100053646000800f0005363e000800d0005) (ReplayFast.packedGroup 6 0xd5448c502b8dea1bf475d502991563f72813c90b0e5227043954e8791fe13d472a84f09c9b3d8c1194fdd8e4a242a7e7c80112193aae28b851912353f9e41a8831105e20cc75d85110a26246a6d4cd15106e345a800cf77055e3fb63b2876b1d753f2e3f6885e9f5324140e28db3823e3e2a7cec05d121136ae28e851f123536d62ed85d912353e9e38e8fa69b5b36b46d38db5006e00d448389011b563e744878db31f5221ec7e585691fda242412588911f4536ce7ce8dab006a00dc6da8dad1b4e23fc6d98901121e40042b4890710f624247d188910616092a6d9c8ff1b66369c6d48f111fce039a7d4c3d11f521954482500187a60f4448284a50caa159433a86469f431b3475b4f9d9b5600d44808037120e36d46d68da71f3a3e846d38f9d1b5636d46d689090686092a7d0c909049621ec2b488e111223e827f4c71b1fd13ede2a28eb69fd31b343c84fc5893a1e6a7fac4a10e3a1e4280fc5b9131616da7cecf9d006e241c80f89089f3b23fc18589089b5700d44808037120e00cc6d980391d8a369c6d48ebd1b563e747fa887b1f8a3fa47db89029cdb1fac3f48eb69ccf1b3c372501d84962422745cb5316d1409628185051ff13ec634a872a9feb039447f4f9d9b5600d44808037120e00cc6d98db500723b146d68da71b523af443d8fc51f3a15a47fa4f9d920e240443d8fc51f6a1eb47ce8fb1200e3fa433b890906160c044b3824d093a135480d90250a06141475d8e8b08ee407475b85631cce39b41b783710b613a2e483890110f63ed48038301093a4094745830b200218a430f8eab0ad23f3c2c888d911b63f727d8c8ff06162422811c9050aca19327cec907120221ec7e28fb50f5a24247ce90071fd20c0424e902520461b4475b8e4f0f2d3e7648388ff1f3a039c0e78311060e24142b284a51f6219347268e6b1d0e3ada812ce87120d408e29789029d231cb44854e6d8a8a39b44458e909d1739347358eb69d0f3a1c36687969d0f241c7438e8b0dc940860ce8904a03f127480383010f5a3f4280ec4e109ce135278fc3691e3d406e7298e5b09ed406669e8ed11a7d405e4ae819c9f3b23fc0e080e69f6739647d94fc3920a06fc7e34fa599660b0c65a4fbd9a2a345c41e883f1d7536ae01a8901006e241c43d8dab006a240401b80391d8a3af47e28fb71205403e75d869b0e593efe13583a09f6f241c3d684631f6d36ae6d48dad006600dc4838fe70f5a00d44808db31b6a00e47628dab1b4e3af47df900f1f7a19ec4848fa50496224c7e284d309a221ec80a8549120e1eb47da84a11f863adc3668f9c9f8739ac73686291d223f0a80ac08308fe23fa809cc8b193d3ef6482893b030623fc7de819ca023339c7678ce8a017355c805500f806600e401b8907006a3ec4480500d86360e6a801c97107453f9e8038fe69f530f441e98905093615947d44e919d22400c4134fd99fb23582805cfd91abd4026418882f1235401e18689089fcf00d44808037120e21ec7f35005893a1e5a7f9c49d09a93fe646088bd12353fbe36886e49fcf3f9c33b8039006a00cc7f3847f01b23fbc7fc8ebd1d8a00dc7f990051cb6127426a50059f6e240a7ffcfff09ed40067e68ff92001400e4838e9b1d3e1b8a800c9010b4616a42c84fb788ba3eda748c9071d1e3a443714ff38982131c7f98fff931613e27fec18112063fee31786289ff312fc26284f69fef1a8c4864ff59202164473c858e9fe7130426384f69fe3125c22b4fef9fce00d44808037006600e448387ad1f8a3eea7f6c3d507ae3f3a7f5c5351d753fa63d68fc51f753f9e49e88fe9fcb179c2954fd3919a3f4a7f1c5c10b713f8643289dd10c53f7e2e08fdd8b8a246a7edc75b12353f666ad8ed31ab93f5e2a488209fab19dc7ea4fcd9f9a23fa7e7c7ad093a1f1c7e74fd5918a3f4e2a4861e9fa323747e7c6d10f253f36278899909e53f2e2b489050caa19cc24d88e90c8d3f2625084d29f8f24140bb8faa9f2b15a44354fbf8f5a3efc32a8f949f3b241c37286e71d2e3f0c3148e6b1f3a3ada7e2c65d12053f0e7308e7b1d753f062d889af0b653efe482819f1e223ef63338fbb89a626642684fb99cc63aea7dbc901120e3ed429785331d6e3aec366868f0dc93ed6480858f135e16327d9cea11d753ec632a8f949f5f1a8445588009f5b067c4824f799ef2242a7d5c19b12093ea633986469f4f1c6c75b4fa592123e7c4b4824a9f47239c36888629f431f9c4334f9f849e24227cec69712193e6e0d289049f330e7c4874f978d2a1b927cac7ad094a134a7c9c21104163ad27bac2191ee93e46457889e9f1f15142d84f8d9d8214bc2b6852a9f1706944af819e9f130b0415e8eb89f0f195c32f891a9f0b243c45289d311413e0e48283d102fa04dc0cd4f8187720e6a7bfc7bd0f82246a7bbc74f1eed3df63d2879d12353dee14182851d693de674c87291eef1d4c75d4f75842a3ad27b9c5bb135616d27b8c325121a22dc7b54f6f917622bc1d14f6d87760e6a7b5c69f1066200a7b4c39b1ecf09fc13e8eb49d33242c3928e990e513d9613a82731d693d8e12a825b1d713d866be8d8c9e173c2c6004f5f9e162ffa7aecf0b17f93d6e7858bfa9eb33c2c5fc4edd9dba2c5a7abcedd16293d5676e8b129ea73b745884f519dba2c3a76dcedb16113d3e76d8b069e9b)) (q (ReplayFast.packedGroup 6 0x37166e28dc10561469e15b893d0561469626a898f09b5468e3c8899f0f314686482902112ae06828cfc9030c1e2644306519d921e0e8c4ba839ea337243c1d2895f073d406e80d88fea3333b1c04851978746243a8cac39b121d464e1d2890ea323182c481518f8c12240a8c6c60f1205462e7668680a3130a6448551879d861a32768ced111294616401890ca3073b4c46b51819d961b2a8bfced507b945f63248904a2f7191448251799d8e12528bbc72b121545d6393890a9e57405479551739d86078a8b8c729121545be76787d0a2db1bb4483516b8dd6241a8b4cec10205459e14d890aa2cb0a7448551638542242a8b0cecf0631457e14f890aa2bb3b242b0515b9d7e01ba8acc231120d455e75e8030a2ab08bc48351539d9608228a8c14b1201453e0a28900a29b3b14033514b828224028a4c1471201451e0a48900a28b3b0429551439d9a075a8a0c249121144fe11c8906a27b08dc483513b8466241a89cc805121944de403890ca26b164c48051338b1a2402898c595120144be2c78900a25b2024486512b8dca241a894ced511dd449e3748906a24b09444845123848e2422890c8a1121d3b5e76b88f0a23f2274487511d8c96241288dc607120544663ff890ca22f229c48751159146243a889c89f121d444606f88fea21f0e74487510d83422412885c1a312093e2e7c58904a21313dc47f51079d7e115a882c4fb11fd440e27888fea20313e447f50ff89e623fa87ec64d120943ee27a88fea1f3190c48250f79dae0f8a87ac9010ad221ec2c94ef19d8217bc2a1852aa14f243443f903d1f9d437e0258049120e10bc4804f459e8a437c5698efd15922b2c56a850711fe2ad455c8aa3214e2a247758a8a9ddb2a242588a8aa1bf437c7768ab515663bc47768ab321be43d48538aa5151a3cdc8468f011e663b8c8518f31143e24bc5104ef1953e2a8c77890a6a1eb2a2404d8a8aa1e7241432289b30c9143c60a18900a1df08741118eb4a1db1e3c4e28794a1d72d342e38b4e9f5f3ebc48650e99dae0f341f150e781c623fa78ec5bf1e393dce7b990570b863aea872c75f0ece246a871c88b10ce271c42f50a3a14628ca776ceed1579425e84b8d50a1c3425c6a750df9dda2afa780cf0114bd42368468a6ea1bb240c23390d8a1b71b9c48350d9920618c430550d786da0d8448c50d59a6a223469b50d398ce097463450d19d8e119c3b58494a19f2e7c31a8ba0a19b32cc3aa8cb4a1971f0c47f50c98f5a3fa43c886d31d6d431e2ea816f1d763b2c75c50c597b642cc5ec50c3975a2e7c4b08ba0a1831d8448d50bf846a241a85ec907047224b411a50bb8ea21d3448d4f819f02243a85cc36902420d3285bc4210dc942d62b685731d6d42ce33a8905039619fc47f50b1920a06b481050af920a06b40ce90ad82fe05f475a50ab88fa13c2854c5490b613be612689089e7f160c2c28eb69def3af420a4efb8afe15dc75b4ee78556328a77ac9030c1e269c3054ef38a62181a77fc5410c5e188a79dc70b0e0e3ada79ec8ff1e2224f40734ed990e61f848264edb857e0aec48c4edd98ce09946344ee98f2627343c750a5a14a3ba476e8edb1e8e2bec76c8f3d1e763bfc7798ef51dce2b6c5648add15123bec77b8a8b159612dc52e4ef794c629dc77b8a8b15122b2c5648a6b14da032426f88fe9def2a145398a8315322aac77b8ac09e773cec5498f3f1dfa2a9a79ecf3f1dfa3cf45558ac31dfe2b72774cee51649429659c8b37214a2c9c7748b28a14b3d1c57b8f4f1eae3bbe7728b229e8f3d1c7778eed1586429479e8aac9ddf2b647768abd15662ad456b8acb129e2b22776d0a515522a9c77d90a79e722a3a852cf391e762a5279ccf39214a429c7768eef21463be2853cf0114c142968468a70a147428c47f8a31087228ba851ca2f1f3a28c2850cbe71d9a2fa284fcc211d96308a84ecc2f0db630c284dccdd200e337a84cd099121a34bc4408d2ca133241c84c890d1a5a220c6975099920234b41ae8d2ea12f24346a6903d1a953cd66b68ed51add42566ba8ed71aed3cf679d8a991e7a423477a8a749e773cec84a8f011e6942568468a729dcb2c6477289050b0e2c6a849c5390c0d42462a4866f0c4d423e7d3889ca11b29ac80a8a6ca1172b24565851b0a2a3aea844c90b04d207a41505087920e1b4c3d6841f0dc9421648387ad120e10a436686e4a10707d410e81e2a103243c3849036a0ff108c2cb507d921a3a5474787fea0f73a3c75d5079a096225c1d2507788c6184283ac60d120541ce29c860ca0e321d4432506f8932107420a506d8e22117c22b506b91fe40ec834c49709323ada833c87310c93e3e7c78eb6a0cb119475f871108da3fc2831c903115e1822830c90d100a2704403505f91fe396473184f2a0bb1c8c485505b8c0a240a82cc1711231415e2d88e730b69415633b85430b61414e03d8eb8a0a332cc65a8fa50ed2242a827c90f113a273c4524f2184ee3c82826c861136a21a2825d03d121941261d0890ea08f23fc257867309e137ae1568deb05654116480812706ae0512821c7dd0fbe3ada820c591120140fe7708571120939c67388e790b6540f645c8902a07723fc27a8e872073140475d503791561f544535035869e0d4c48c503385d61ea426c5031813a027c75a502f86460c8475a502d86a2) (ReplayFast.packedGroup 6 0x4a763188ebaa53718c48bc52998442086c85652978ac6159c75b529596fe2e4a949c461220d4a463188624a51f119c397528d920e109486d925f1c8e263426c528b88ba441a73ecfcf1cfa44b2944c9051f562554886528788363bda942c53d0c5e189a941ce831cee189a940d105132a43ea93fc90710e649f6350927ba256390c8b6500f92163de47bb8467201d49e6212850109b149de7bb8ebb0d3645da93ac90d10e61f4c92d527391fe13fc2399108a4e3242c35088b71fb949be483842910fe44aa936c35f069949ae3da842924d311a432e84d2a4cf15a42c090b11201499648281ab03763e2a7fec53d1ff9498e2a4847d119a187a930c90b08ce481a92fce471c86135272ed11b1cba41d292ec4ff08c6135a92dc90d245648f2811c6512045496679381ed1215495e3d087b1201149562a08626a42705dc909525390de21a2928c69f2231493e23884ff09f9493620f8ef6a49715e42ba8eb6a4930c0c04c82dca48f11c431b86209ccb398c732918aa48b108477b52439d923e22920c90b08c222dc903c90b0d42481a91fc46509fe135a7fdc5411ff548f6486912d226e1a7491dc5371d7548e689b8e9b1f9d48de3cf87ab201148d629b918ea4671f5c3ec8eb6a4631a5c8c3522f88e218c4916c629135a1892909c0a1242548ae4199229906a3aea913c1e922e548960fc91729b93372c6e49194a447243c1dd9195244305ec0bc8eb4a43f05640ae8f88a43b043c8b4521b863e0c7475a5219a296254c878521782b2057475c5215814e0c0c16e5213837e06b408f81a6a42340f4486520f921e22ac3ed9112a41b1f8c3f28eb6a417482c3d482f71215482e3d789069d1b3a347448820a41332f465f8fa5194e323c64b520792161e8c7ee5205920a1594328911ca4071bd412e8906a147324c65451bf992632928e1cc6d1905427684e8c56a38b310c62b509f98863172850d0a1213d3d6e5d28bba9eb32dec5c74f5596f62e527a0cf4116d13b967728b44a3832cb45a250c59dca2cfa8e4cb2d167d471e8e391c91929471e78791c719093c3e78790c518dd3c3e84e8f0f18b1427684e91c11eaa3d64605509da13a31128e0d1c11eb647145e851c1a382470c5de51c19e6247045d34f319e6246fc5c84f319e62428c5be4f319e823cc45b54f419e923d045aa4f499dca3d245a04f059d7e36547b28f049dcb3d447728b2ea40336446c78ebd00ae3e4c01850979d7e0274038817500dd431e2e68167218d3f962ba87d91d8215142988fe49fe31c6422e8ebf0be211e47f84f3591da1ad284cc313010d3ce618980769e8f3d1c79c508d9e8e2ae4846909915a13d467a38f511e6a2aea80cd019212d472e8e59096a3ff344c69051fd9a2234828fdcd131a3d47e66888d1ea3ef33e468351f599f234128f9cccf1e6547c66588cc2a3df32bc66151ed996233028f5ccaf198147a66458ca0a3cf323464f51e598c631e28f1cc6518f147866328c7aa3bf3d0c6274f0b978a3c2a8eecbc71e15476e5ce8bb0a3b32e6c5d851d7973a2eca8eacb71170d474e5b98b88a14b42945b051d1a14a2d7a79ccab91ea13d1e7a38f3915213d1e5468aa49ec335947b04f459ac63d827a7cd651ad13d5e6b18d68a39f473c5a44eefa39e2d1a852d1cf214a2d2a7a9cf531661473e8e78eef1eae3d3c7a28f4715f1473e7a98b34a39b3d4c5994f619ace3d827eccd591fb1425e6a49096a1c3351c87050199a5640628e5cd2920313b8e6938ee2a13734947714f3399b63cca780ccd91e01404666b901121363382808d01119d5472664091c798d6431662a8f0fa13a31027a1cc111e853d2e6078f4a9e9b30347a6509f98123d5284ecf59213a427c6038f0f182d427e84f8c24a13b42746194f0b97ae3c2a7afcbd51ebd3d765e98f5ca1432f3c7ad4f59a38a3d648508bcd218a2f72850d0a117d547165dc91c3974647065c691bf96f2428e5b38f3196a23d0659e8f499dca2caa7a8cacf21193b9684c8ee51ea23d245788acd1e813b967728b1ca1332adc79aca8d15413cde5108f36a12b287c79b4f619ec2425479a8d72a12b42546bd4f619ec2426479a8d70a13342546bc5019a03234ec84c8d32a03340646a14ee39dc634e484c8d309dc740646a04f339e66426c6724f33a02233ba780cf012136338a780d01119d93d0e7a18f011e1e307a780d09f18593d0e84e8c3a9e973d2c7a18f0f18393d0e84f8c2a9e97427461c4f4d9e9a3d2c7878c1a9e97427c6144f4da13a30da7aacf551e9a3c3c60c4f4da13e309a7aad09d18693c2e7858f55218a2f927aad0a117e53d7e7af8f55218a2f8a7aad0a117e13d767ae8f55218a2f827aad0a117dd3d6e7ad8f55218a2f7a7aad0a117d93d4e7a98f551e8a2bd47a64f539dca2c82846d08d1ea63d2c7a18af2a11b3b9458f4f379e6e42347808f331dc63cc485151bd8a76240a7b4c90f076e3da2860ccb3196a414486051bb920a049c85851b9921611943af8728a36f3afc22d8456a1073b0c841507f9202170c83f506d9d7e125c836506f9d7a41ba7f3cebf00fe01ba81bd037121d3aae41788311d563f9a8dacecf0ebe1f428d9cebf00e209b403751b19d8204b40888102a35f3afc7f84ffd82ee3ff278ccf1912013c1e0e08f06a35b243c1408f6ca357243c45687e3113d46a656585071591))) (q (q (ReplayFast.packedGroup 6 0x4f66480853910ea44ba9ebd0b3038244229eac49f09ad4f4e01f812521e14f464868697214d3b96483915512da44f2984cec91d754a6e21284bd09724a6c75d532f92164cbc8ba52a3920a129447190f2a1ab243486a8d0f23fe4e7c9515095893643f29bad0d526ea425463b8c8918e24c22954d0d526ea425495451cda1aa4a8a8f9d37523e540469ba90109e6f3cdc8e650a1a57242827a6d2b91e993d2e95c8f4aa3bf4ae48ef4eef9e6e3bba7a9cf371ea54b369668f371dc9473e79b91cea38f4b3495c8f37238e329284ed2cd1e6e4ae484e4f319e6e4b347984f0fa59a3cdc95c8f0f190543169668f3721893d0679b92cd1e813d2679b92cd1e913d4679b92cd1ea13d1e79b92cd1e8d47568e891d4a3a747448e951cba1aa472a80cd0d520313b8e86a8ee2a137435484d51f7a12a47da8fad09523e93c069ba8f009e674dd46688f32a79f425467a53cda12a33da9e5c7b922514f260fc82aca767194c9d953c7825a04bc75a53c5920a442c4a58f9aa78712642bf8ef6a78312642bf924ca77f04dc09c8eb4a75f21b4438891aa07723fc7118435207541fe480907f0846170c9d753bd8c7618e475d53bba00e1f0c48493b983f60ab2788c6311de9439e47f830b21ce3c4403e80571d694ede9c9916112314ed648081ad024e43c29d9c6730af6193a9d8c70f0e223ada890c8c5115644829d7c9a520814cc63d39330a75b0b1c1678918a757241c12d804322794ea610982171d694e9e482812321614e96565850715914bf64858c911f4a4bf29b8c7d5245644da906d20d26e23ada9d1c90502624e860df910aa73f36a468d539d8cba44ba9cdc9050382025c8865399a59a3cdc7a490eb1d154e5e3d384a30f214e5690582eb0f2d4e4e12b825912314e463d18790a71f10c420c8ef6a71b314c4848c7518ee4e2e8698c5b271330f4623538798e231cc8698c3d23894e167ec90e120164dca9c1c6211372187a9c0c5e512054dfe31884710c454df6180826705594dee8039122a14b21cc4345371921a22ac9bcc6991f9d474679b91d126f22cec9bb937121494de677790a4a6ef4bbc593509599e21fb46794f3795da24348de8aeea59b4b3479b842b21294b3648092cd1e6e10b484a52cd920e42540268f36a5734ae49668906a6eb335498b8cd2a6e735ac7b053719ea6473a93bd27712154dbe2558477220d4db604b812526854dae093936986c60d32922c4ad086e49129b3d0eb16514d9646e91a2a6c706cc961911aa67f049499f53618ed641726d6c04f1b5a455a9afcc5318b54d7617782f912314d6e47f84ab08ee441294fc905012e4a7a9acd01508fa0ac29abc8c50fce22a29aaceb71df64d429a9d0070f860ada9a8c4ad086e3bda9a7c1f3057a469a9a6c68f0d5a461a988d31110514d2e75b85311df6240c75b90431de14d2617382dc9c5b243429b86971f9d392e7258e2d1d6d4d1e0fd8301056d4d1625584ad1d6d43d648085c30ad243d27c6ceb71cda151c7c6534380ae4cfa9a0c8dd0fb622a299fc03b22ad43fe71d8e4521fd4cf67168e2b22053a7e8848e39220548f648689071d7648f434e8e9f22d94cee48788c72595390e2808e4309b14ce6280842524f24cde4c684d4a52311c494853358a06141448d533391fe13fc23891049e4f242c793933188d23f72997c98f1d2141d683a898d24694cb647f84ff08e24422995c36506994ca623b91aea64f19742148fbaa46b240c3179234a0eb240c317853720e94c9643d8f94a64722044865321920221fc29c8fb49d2f436c74b912aa63f10b42149157024a240298ec9050cca19747d6811f120139ee88d8e7b23214c6e0fb9172a63321cc4835317a62e1eec17b8906a62f1edc4855315807e455a989ce471c86134273ace750b654c4674a8820a61f142c284891aa61b24140d681271f594c2e0e288fea613321c954cc9d19564aa2890c7d522414c1e12f8eb8a60b0ee41d352b5920a06fc95a53038b7e3aea980c691230d4bfe6858d18a5fb325c97dcca719714236481918f1346464277ec4770c3d3d1e7a38efd21194be60399216a5ef01cc8af52f59d8a3e22961c1ad2586240a979cc7125e3311c62d52ef969a05845a752ed99660b4c65a52eb99fe342a956d2ad22694b1e8548549258d4ba65a685d5169d4b9e5bb8b7ea5cb14f42dc8e7f0c514b8e78682b6a5c314f43138e7f0b714b7e72b8ebaa5bb07147d652d78fde4b5a7f6ccb31fda32d2729ce591ca645c296dc53d0c5239fc2d94e5f9d22397c7ee52d98d4221cc73e52d78d2a461a96ac22104363ad2969c17302ea3ad2968c1bd1f594b06481862f25814b3e5a685cd169d4b366018ff718094b2e88a89dd22414b262a4888b21524b1e71d85b8a55347c490491f3199647d478092a8a57b18b495e52c58a6e20d488c52558c5e4952961c539120141ce0d68901036641cc48152c1920606cc0d690750a662402888d11111fd4afe75e90aca223071488852bd8c66246a95dccab19794ae6601925918094ade48281c5256b04c47d552b39c7e38dc87f4fc783823f1a958d12f1c8244c2957d0b510c143d687a92ad93464102955c88b21514aa68fc8cf725464a9e68092a59a1a346a951d1cb21363f648708f5720163d1294fd29f12094a8671e8e4721fd4a7e0d68fa89ffb05dc94289971ff9) (ReplayFast.packedGroup 6 0x42a2a7fc46509fe1362a7ecd191dc53d363848f4ca9f731c48698908a9f3013448354f790ea222c7ca51d7920a40844a3910a9e9b22ac7a652af90ea4aba8edd1db23ae2e7c5d08b9712c22e2aa7ac3d1205e4652a79c90d115a3f3aa78c6d910c13d0e48188ad1cb9396e26a8e5b09a54e6e0bb939a9d5b3f3c75691389e9b243c88989bd222d4f3647f8ab31dda3d1a921cc6718d2434c37d89069c8f391c71e9100a07b496c486922b207a269c45b91391e2a1a8c75d924322c5491e40a90092456206492351f3a3e64f32799cf33279947d679991f49ebb3d747a64eef9dde2d6a8fbd1cf16b94f369e691f6a5734f346815011a02232dc6644f4b9e964ae47a18c50a9df3d2c62653cf9e96312a808d011279d3c066668f00a95b02aca5654ed9f4a242c7f685d30b9e4302a75ceeb093e23faa74c3711211539e77584b111fd53963328902a8f742cca3d54ab9c4252aaa58d043296152be6cb94aea8eb1ab4a3a54739c3651caa71ce171c261b64a2b5371a6e22432906d20d12194ece24d93b29ffb4e047fe54e18602401c18594d111fd52f63da94bca94b386ca525495a92a240aa49c70329254f6e1ab93daa12b24143399094a48b159c92252c3835a06cc9619130a077388481d5343812a4d0aa6fc1ad03664b0c8975121a242243a83ad07512054c76329931ca5af1b3c96b52678af6499a909c3d5242553763e9890c9ed73dac4864f059b1e3c129e0c6d527813e3670e8f8ca87f0c74a1f53ff8e364ffaa1cd43912094cfe04f933ea9b7178422c846f220d53660ba80ab04f63f9a825d467209622648244ee1a7023b8431f8faa9e533b7c79454d7a4b223e435351c19e6e4702a6ad0b30ce23e2aa69c269057153463d3849d0f2951062f09440a99f4024755865909ad533685981c12705532e36c86d71d6d53264619116a98f21ec74b54c58d4221cc895534ba696240a99dc17f2676240aa61c423245537e66fc8918a98338fc75d54bf835240b2a5ec46929771a8445b872ea9731a8448354b799963c0282bc88b20ad52aea55890ca96b04bca59c05922ad52c675b8efb0a86177ca5454afa4364c6a99dc90f0e0622bc2f1933aa95b02b475a54aba45614dc8c253d9920210749ec54a98a6245129e0c43727814f0e21b93c2a94f20cc3578824a94b385c38086b128e5528e9c9913ea943243c1ea9048a93f117c8d752cba596243aa4ec7b322dd526e45a9128a93342cc9445497a1664b22a4ac52d0c5e4632982c1772609524e45794138bc6504aa48d46707aa5122a47cf8d1d6d514e481945322354d8e48186610a72514c9b15455a8aa2432a20c4612881523618382dca0d73adc85981c1037e10dc77d905720d53e3670c8e150bbe3e32a45c0a3014a3ad2a44d0432099521e8f991f4a90b51c4a3789189e833d247a08e8b25de2ceaa41c357272644eaa40ccb928ff4f3c6639010a8fb135c4c384d8a607170c981547b89da071495554798ade195432794778bea17cc75b4e819d023aea9cfcacb159203c49d288fea6e7243467d8cff1a1e47fc8e58fd926e6402c870939f213551aea3687910f4e51aaa37cc6728de31a2a3ad2330d26461aa39d0430d32461aa38cc6918ce0984484546f84c62422a36c70d04d6242aa35c26b12153e863698fa0a32f243c8878973232d51a625a84b31cd9519e1eb88eb1209447648091511262451a87cc90521f2266c88e54658c4a26a431154638aee222c3f58866a8c3510c75b86d70f1d517e2f0847b251551762548a8b1e8e2ad455993a5012e2a7c7a8545b894211742f09440a8b3048c0928eb4a8af222c77d885ea8ab14e443a8fcea8a726e482d54519bde3ae2a27cb8b219e2e4c5d4539d920210a49ce544da1364a9e9e692a6a897346c84d54498f3226743c75331915e4cc2a23d3311215511648688ad2259510e38987171d6d510638b847b220d50fe13981e904164c6aa1ec90d115a4dc2a1dc1391b1e086401e9432a1872ebc8618b8b172550e688589431f5550de3ea901da45620a2876c7c321d93be64848ef912ce40727ffcfff11fd50c632e9430a86b02948ab53918e124e42a19ceb52062455aa18c7ad08521352a17c7a70f2150b60519424a8572e7c9de8ba0a85324040d6914ea277241c85f89652275509e0b4816d1231509603e915aa847024c04a8eb4a8434f34680541f83f6469aa0ec0811fed506e80a8ff6a83325948b2541788ca3aeaa0ac4b509663ada8dec90d237a4462a09c8c71151504678691a6a81f117c34c8eb69fef0acc4b382b0a4b349647fb8906a81b242c8b1893722cd4b8e35892e2a8135024486540b905626ac41251b79216394c8db540592020d5ca025409a30a269489654078ed648ac76282cd1d71501602390f09c9b241c1078e4ca8071d9475d4fb192161e8c7d854018d62461a9ffc7e324631b3491853fd82d205b476d53fb91164c963689324a7f321cc91e5205a40a24129fbd0b30c4d4fd63ea88c3115148163379204a7e745249f8d1bd12194fb68b6927b27d94fbe48386a110e645b493f93ed9d3a3aea9f5c90f02ee3db29a4c26701420c049a453e9969a2d3c0b3816f1d714f9e1858081055940e627f9038a7cb22b448653e3a1e2373c8a753e191fe43ec4c99100a7bf1eb43c953dd81da03bc48c53db9202243429c8883225d)) (q (ReplayFast.packedGroup 6 0x57aeaf595d2aa8f551caf991e6a1ab57cc86a4eedabd63bb47a05373abe64dca9bad5472be64dd29ccd5eb1dda4e62954d5f325514736af991cca387551c8e151e9aa8e47a2809d54720254b3677692cca39f551c77695eb239e471a84eceed2bd64272798ceed2bd63cc2862ceed21893d1e7768f469d1757ac74551d5abd647528e8d5eb23a22dc45c44fd9abe63f62805d5f320155886aa38c86ac3f57ac5b7561dabd62db2b0dd54719115866aed858b21e1585e3da9270ac2b217442c864eac273bd44865611886e543ab07c53f106a56b2a51d50529454a76317929cac1b1e9c47284a50f21582e01f9200a62f4c5c8ac5609919a53e2b03c7a71d31581647284a50c9d3c3eaf595471dda314c7875385abe640649c25185a7e246144eb91bcac074c8c8a7520f921e1c2490756018a6253ca871c7e721c557fe2189286abfb25ac8aa55fb90ea56ca6f8cdf11bae3ae2afcc30921ed374e2138eba9bab37546e99150abef0cd43e9837110d157d6085810522d157ce6a988cf1aa9474eaf58b6f23a5430e5cc90c2abe3135c4c484daabdf0edc46794f8abdb242c37f87a722e157ae5b1938116c9480e633920318d157a6a108d0cabcf576c8ac55e58cb2462aaf1c57b21c5578648688332259577e3d3872eabbb3d6c85055db88560134480509780fe09b484b55d9920a0704a4592889fcf3ad48188f671fcd575e15a8941056d57567c4826b0545574e77690eb12024fa49cf8f40aba324140e080a72511573e0e08127035a025c1e881a6a8173a4c750940aab9b0c0448455cb9d6e510c8c34f499dda23fc55993a51e913d467a88eed95122a2c7768eeb11fd3efe1dd8fbeab931e8cae3cf3b234557169e78c5eab87242c3da846920b9570636786d51d6d56fe75a95bd80fe0ab2addc90d10e644b2adcc289056d45d6485905d139a45d27a8cf511e8e4e9455a55b792161e8c74852458da64912adad4ad060255eaad9c86713922192a07c90b265e503c81355b191161f4c43255afa9ca18f48eb51b1a43646c2ad6c827138620a2931c67724c556ae26c84d728fa0134a7290f0aa0b0b84a825551859a1d94aa855a983f60efc9f350f3920a194c87955a781025682ad2cf5d17522efaab9c66f2ae5568e480818d07920f2ca13914eab430ab44b782aeab3f24140e081ad1f163e6c48193811f21564eac9911ea5fb4bf4a3f559d8b9e462aacdcf89269e0acc03c8eb8ab2f1e9cacb54fba13e53eaaccc54910594cc6998890aaa334364a8c559788d21cba7aed1cf1eb942868e790a09ebf473c7af51dda39e4772785d1cf1e1542768e7909c9e1f473c7875595918a53e2ac9c9bb222d56469c090ad1f22240aac7c90b1d723e240f5915eab1b14dc81c558b80f60ac2aa8d3091d714c8e9919551120d47fe31786311d75435668492b91a1a43548ff8cff239a33f4ac4cda91a354be648281bf1f55458e8b1916503d64be2ac3c3a9075654aaac2c04102de50a2ac1d259288a240a8bfc3ab22fd4e8e48283d1274556068b48f671f3155fe33b854908e24e0aabec26f0e1a242a6dfc113066936f66de8dbf0559370e15b8dc3055955ee171826705b94a9e3da842909a5479e6238c612af2478464491e7193647ac6559487197a47e4a5b92a7239955e6630938c9f23243c3848f90a22323fc02d9110aaef240402393b4aaeb126cab9c6530c9d55c63ef94a8a5cf2eb486190cf25cd55be47f805b1e794fde7d6901727ed4ad690582eb05ea1e44384890aa77b4ef448153a3920a4e8c4a192b4a5cb4b944cb92e09d034ac47409130a04720844ea8822a40b1774482866f240a26848114edd98ce31a476e9306aadb22ac9fa5417a82e242a781d3030a723c0aab5c09711fd55a6a6f91d6aacf5394859910aa82f505c7bc5565886e5402a83c90b0e9e541a7e1c90502663f0aab1cd991b263d9aab0c6d10f464d92aafc5ed0be23adaaaecc67205631a2aadc5330c5e16fc8ae555992120dbc02d91229e6b3cd435455578a8645129c8c8dd0da24e42aaac5e326ad554e445833910cd55461ae890d10ea24027a6c90f0fb623747a6554f824a4802aa6c1ad120222dc9b1554b917e18cc31151cf979653945e451f7a3ee473caa48b42a39f473c5ad5549969a2d3c4ad8b3aaa8f31fc63e826f0e1a242a88dc903115a446a8a5c0c50186452aaa2c90d0a721a84aa1d11913aa3f3a928c90d116e18c4317922b24a23aeaa94c66f0cee54a44825541906a242c91584651ef154fe2bd90f8aa7b1f6c486553b88fa3a7aa9cc9c90f2954de0f79172aa6b1b443e9888b10e621aaa99c12b2685508ea118f04aa6324348c289bf226d54be80a8f0d0e960c2c156552d9212016c1839122aa57057c0ad8918a20f117c8835529814e23faa93c8691362217aa92cb29238224045ab8b5925de2cec8e45523920a02840d69017920a405c7d6552192161ea48b8542f9e7650baa8fc8c91dad547646285e3115a4d027e3cfc71209546e86e95199cf63aeaa8bc8cf076e2082a8ac6951e76461aa89c26b1db60ad2a88c35124d9543e77d85b0aa1b42cc0df8624a19b32e465d90cd194646fa7edc7571fb5542e44593030ad216f27cec4391f3a23faa7cc54911162082926cef7249a53e2a84c26f0e12242aa83c69f265d54161748918aa0710b489555018cee) (q (ReplayFast.packedGroup 6 0x240a6fcc90f04f237e2779c8b71de54bce6298909120e30fc86992f29bf337e44845613a9ca584a6fccdf9121e596c4868341068a0d1c1a1951106ce129448188b706020b743c3849d0942128c47f94b125a21a64a23829105be0b948c983af1231369e25194b09bf337e448455718aee150cab85629921e0edc91292e1a15a465298bc7a709a5488e93f92749bf3243c13c834506820ce41a190b9068e4da46fc85492cb6243c9119317121a240c45b87d3120a222c84187a725c242b4b1488730d42551436896592bc23f3c6d38223014a015c98a9157120e1eb4a814da79f3a369c9f888ff229219dc91796470b654b8623490b1251240848ca90b329ca233c31391a509a64c4471f929c9bf30d1c1a18341068a0ce4486965b121e488c48188b708d22414a918fc702ee405c47f963b29ca06bc8d284ff0a0249d46fc83b104f2465287cc4250ddd488e4878279121a0d1c1a18341068a0ce448493690fa642e42bd9317121e596c445908311ca54d4b1392230a9219bc96390f9215a465446792e0a62f243c13c9316acab4314b2a4dfd9eee11948135317921a4c5c9c0965b06820ce41a283470686443c8ca8e051bfa24249089511094a24148108903035e06a46fc89190d420bec16e87870522511a98bc90f04f2240c9c083410686443c8ca89091bfa11a49c0965b121a0d0419c8345068e0d0c2ee8301120a42c481082dd0f4e177ca7281af03520a442698df92c2e107c79d561788d2585ab2cd31522ae241c21687b50d4244aab2dd65b2cb2542498b890d04f24482b2cd65b04f2243ab2dd31729d6240cb2d965911fe029c48288df21e559661a0888b121a4c5c48188b72cb65964b2f80ad2cc2595c73d92d321062422b2bc7db1faa2314a94854908e2595c96394369cf74c5cb2d96591cf653acb2f80ad2cc2028448687db120622dc2348339068e446ca7286590cc658f47118e270d3e57847b5883324ea4614425884710da14c4483961927864ec445490251ff21eccad5563d9212222c1a2834129d64c5cb2d96592cbe029c0569661121a1f6cb1e96331cf640e448180a12cba0d1c1a1911b29ca442c45b83392ada11a47f89622aadb55b41dd8f84ac7b4c5cb2d96591cf640e4a7589032cbe0284b2e8347068602b4b30911b29ca442c46183c1121255b605680ab014e0284b2d890308d24c5c1a08339068a0d1c84183011d6a55b411f8ec1216653ac48682ad1b8658f480a93f1020a41b48828f9d086e3e7c9068f63263155b648687db29d655b49f88faf206555b6a7587a705ae43c489f511b921a1f6c48188b708d253ac1a08339068a0d1c445911b234a4fc428084ff207248acaf0884710e221b4ab69025105620a482795cd1e1a152c1dd91692ba539ee4868903116e11a41a38343111614fc9b885371cf62134831865320ae39fc4c585b8acc30d8c484565986d22422819d13f217e40cc483565facb6240c98b94eb120a237c329857b22f5596e98b8341121e596c056965f215a420c484565f920611a448688b72cb6597c91a9529014e23fc05094eb06820d0c8ca9659121a22dc2348339068a222c3e98549245e0cbc46793110c4e187c75d903908ee4b248d28efb109a17fc9bc565f86820d0c9f5562391161f4cb0788ff20724694a72910b2c46532ca5251af88f21c148d7565d921a1f4c45b846906720d149d98653108e4694af09038acb7240ca75890511ca43ca750cea1225959661b48908acaf216c2bf8577276222a27d7c8731f5d4b7e9768eb9212332cc1668cb4aadb1c0cab652e1a5c2424498892df0c3d595674593671dd94e1e62989091892316c9c35653a4e63aea994c45f265159263508fdca62f4c5c2f18902a0af240c29b853f20ae16dc8598e7f2c92442ab28d4e52215588e85988ff1d6e41ac21b9622a6e324347108e250a6e4dc2af0c90d0d3e5782b27d507282d4d862329360a06f0f041dd9036ac9b1a647ee564b886a3aeab24d4e520b5591e2e685d51d7546968d295f1120d4c5e98b84691205591681c903b086a588e4ca9104ac87532c3e1879aa62f243c98b89032c86588c487938106820d0c13c9644ac4709e448687d306820d0c44587a72702465405388ff014253ac9f595290a92233c41493112afe20d49159039086a588c26c5645921e0edc8ca564386d2242298bc9050bba240a73ace7509b238dc72085b49ceb38e472285b49ce339c482d8e7f1ce946968d295db2be24c5c26b56418cc658fe32c891aa597178c46292caac7b574c156818522d143c6a3e84d9085a43c2819c04d206558d6b1a8904ac673b042a29633295937e6483951106ce479c6fc563b920a06a40dc910aac73174c76856378946107c26952778c6218bc93b4ef188ee3feaa2fc4a128bd581e0bb9381120648bc9e0854908d21ed4b0393291fba39b434a950f1df63adc21a8ef0ac6b06a40dd910aac6720847869172ac631784994562f8d32511ab16c85b0aee50bab15c34106720d141a39627210642b2968c90503524b42778cebb0a5a3bc2b14c90f120a589c84190acac4f241c01f9157048a42fab12cfa5191d588e72085b2a0173d9c84150e1a1c2402a8e3d4d113923d026fcd505227d37ce8ac90bf1be637e27a0c7a70dfe57ca8f3c367272557ce24e87c30f2d534637f87c329a1574e8b98dbd1d69) (ReplayFast.packedGroup 6 0x26dc434568d90e61f4c83689b710c95a2e2a088350a6e5a26317915cad0f4c8c83056859d162e02b41ce8b1eb15a067c49052acff32cc65a92ed2aa14e16684890d19f636a49c2567d9892316aaa8c76b2aa13e3e77d8f8eacf73d64aee5679994e59de6389621192d59d6633825f18d159264559648ace723fc27f8e53220959c635095baacdf10d42d9566da456209ab35cb4d169e4fa47639646acd3328c5cb92e717823d7c9e78b931752478c62f8bbf18ea3d74b0d8c4723d2316c9ba5667956a2acc2769500accb2414a9fc66f2a7d4f4e9e98900a70b328c64e9384acc7329ca405053856e0acc0f89052a0af2efc7ae50639d723d8c8a955d39d162e045c955cd9f3a540447f504f83ea0ab285fc907008a096c85f5385995647c49049487296e47e4a108d0d1a36426c9c24fafa64656ca98cc0f9123158ceb198906a41b07d48b9506d8fa64292a51c907041a528ab11c7d3135a23247fc556d85ae4562b2ed2f32c4158ce89f893122793fe643893af201222fc41452a5a3f2508495291cca7633c341565619884a436ab12cd15106e345a866cc99194e4334b128cb8ac7b06d48a7511b8a8e52a2b0ac6a110e65852a1bc90d116e49d2805d00b1d6939ee4579554acaf00f4900551b84f20bac05082dcac2724343508873116e3f3a84ed09d1e1e470c86ed0d31879488e911890cac2b14dc4055369a38a470ab2fc695280139e633b922e9d2710dc736846126dd3a3e32f91289d373a6c7478826a527177cb16c5e11d6d596648382eb22b158ae34f880a9f2323747c8558d8da221aa849c903116e424aab9cb9f0c6a2e826eccfab1bb24082b30c9a90b693dce11f82b6a6031ab4980524984f20bac92451458a86451278ecf1d1d7610d47b95121920a029c95b4f6d84f23db279fc6a120b951de472866f0c9d37e66fc890128ee197448154779bf22404481846926ae243279ed0b328714d5e9ab8902a7bb4f7479e5357916e596e29c9452a08324042e18423208137e64868df911561c2446e965b26ad37e64868df90e161c1ca3b84a32c1951de6fc87070e161c34a3b87a7121a240c2348f3f12122414487834106720d141a3834306ce420c89088ff29624b4475e90af215a475c8ca94e52cc13cfe4818df90e0e1c2c79f95729bf337e4484560da962240a750c90d116e1a7c75095969bf337e4481960d120a243445b9477121e0d141a383430a92563424e84a1094623fca588ec30d321b5ca3994472b2e52947868977061609ac97182b5119e4054a668fab1f06439cb1590ad019a21ccb2c558d921a0d1c1a18341068a0ce43e98df91206583448288b708d251dc3d3958d2c5a23fc949879110b6236446d88472bc23a4c9c095af1cf242c434c965f23493a4e486834706860d041a283390fa6240c45b8df90f4e4a4c3c888472bc2216ca3b960d121e5634b1688ff217224144458e9302fa4da4a728fad216642a47ce96592c294da6486834706860d041a2833926d21f4c48188b71bf21e9c3c888472bc21524b06890508d2222ca2990dd2c26546a749d1d721623a4ab2fceab2259585680590acac274fc429c81ad280a49fa73cc905270242c473c5293921a0d1c1a18341068a0ce43e990b91bf2240cb0688b708d251dc487885d10961b6436b95e12962178494994db20ea3aec96490b30c26584c7c5562d921a0d0c1a0834506721f4c85c88b708d21e9c44586772c62448470e8e170d321b5ca39962d285e1e5c96388d911b6211c3df9247225956364828903116e11a448793eb02ee405c7e3826b2162539447f8e99234a5634a29560d894a58342ee86530cde5852879c4a5093a3f1c47f54778f4e2434a3b870d0e161c1c879890308d2597c484566189a658dc0d783af1be5597ea75890f06820ce41a2834706860d9c8418efb29623af4ab98905128e025c856910b232a53940d781a9075e134cb1b8df2aae723942ee9572a1e751dc383870b121a23fc481890922430d0419c83450686222c85c85490cee5846b0894b0a8ef51dc4844e93a9ca38fe4818469234a134c71f951a9cf3240c45b84690f4e4e04ad785df0bc2465c8d2945309a63adc29b8e3f2c6e38ac75d924d1cc645641489026a8ef53ac487890d06820ce41a283470686222c9b485490fa651dc4828e791d26029404b90dd29ca475c0be900b21593a4e73c890d06860d041a283390fa642e4a758df90f4e222c47f8677120611a445b96312ae2532c3c8879710b6236446d88470f7e4b1ca8095e12a3210dc32c94b12012540a86ec903116e11a43d390dd234a134c71f951924561a7c4138e932b2d540e34c912c9cf351dc482890d068e0d0c1a0834506721f4c1b394eb121e37e43d393811cf2025cad791d7035e06a44818469116e177c2f091a509a6514ca658e3f0a6e1e4446c88db108e3aacaf0912d1d761a8473191971be60ea48134e79a70251dc482890d06860d041a283390fa642e42a494eb121e37e43d3888b11fe19dc8cb92111206177c2f094cb0f221e5c42d88d911b6211c3df92c7215216e4af084371cf252c434c9473225a397c923826b27d539e64868ebb245639e483054779bf25834337857b0db21b5ca3b96050ca6240a6f9c907009a37cab2acb3b2ca937e66fc8709121a540c6fc51499c7e135aa81d65b115623749ab565b8bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x31848f095792c3647a44868da919f634246918cc525524bccb1054c1920624042c0890f2982519cb658dd908d22114428890d116e57848e191d729ca1ddc46c88db0f1a135cb688eab2a063bea8e1c90f2982519cb65890310a2211448688b72bc236a467d8d090efe1e345db8903219e2dd448085811bb22a7c7a895252c3a2dfc5948ab311fe4e947768f5517522efc7ae84692c6222dc48782791a8a2414483888b1a4624248e18301041a2e2c1dd857720d623fc11f825b04aa0ab46e190151d723b24750506bac660b5c1719289288e1a6483556cd90724cd2750d0391ffd5b2e48794c128ce211442b8851120611a461f8bb716523d4c8fb961f16ea2e0c48296cb2c3a2dfc8618bc11ebe4f3c66289010b0235148e991db1e16477c8678d091946348c4868cfb1d4222dc6d496cd0f4e11a461f8bb716523d4c8fb961f17062414b65961d16fe430c5e08f5f279e33142c08d45121e474c8ed8f0b23be433c4838ca31a464e94b18849d0f2e2424629900721a6317c8f18c752cd2586c5c591e925520eecb1092f31eba2efc5d48f552daa475c27294e52a9a135ab6ac8b7120216045948ab31dda2a7c2bf8efb28721a64a3981872daa511ab66c8ff156a475ca72954d28a62a7c29b908b1dda3d545d48bbf1eba311cabc8c612c3647848f492a925e65882b68c9030bc21284a8c9149a292134ab6acf0d2b41530648189010b025304482890f07aa376423496d5232e484413c919527d6222c48687d32da22dd448185812d9a24346d48cfb1a12348c70256d191fe475ca7294531cd21524b6854c1a9825b3448154c191fe2ad461f8bb716523d4c8fb961f16ea2e0c7a395252c3a2dfc8618bc11ebe4f3c481890d116e243c8e991db1e16477c48387a7298230fc5db8b291ea647dcb0f8b7517063d1ca92961d16fe430c5e08f5f279e240c48688b70fa624042c091d323b63c2c8ef90cf120e21246f995e11212314c2f090d318be41d48f18c752116586c8f493851eba2efca278ba92b3e3d5454f8eeca9834e5ca248791200e1284b06869928e6511cacb8f0d1212314c135897721a6317caeb91e318ea513cb0d8bbf23d23d749c256d592021604487890511161fb4b6a88ff298209e41ea8dd923ae53942bb85492da15306b6a88ff111653044868081121e0eec2c087a72762240c234890d121e0eec2c08df31212178425091070c3a186c30b90231dea3c34a7296aca7634e5ca248791200e539c2508fc72c1a0e449d89472a98330fc5948f5323ee474cb0f8b751706476c5db8f0b23be5b5455a8f472a4a58745bf90c317823d7c9e78903289e2efc7ae8c4718c24784abc961b23d24e12b68c90308d2243445b94530a6e5b4448688b70f4e11a4424878b29965784a6d94c0ada321a43fe87f7288e565c413882912ee233ca0854c189a6530426b559f920a025cacf5385998a3514691938525e65882b6ac7ed1202160448789051206222cb6a96d107aa548c48684692c625b4c36b8efaada3240cb4b96d0adab2edc4818b75171624042c08d45121e24146848d23121a33ec6d496cd07aa376454f8f512a4a58745bf944f177e3d748e156d390d24c8c48387a7093a24243cd820d0f8a1efc8d285491ff1469623485030cb246929e2d4e527895b463d391a30dae3beab67d3cd1ea24a7c54f4df38dae3bea6fbc905206242c28e1cc3f16523d4c8fb91d32c3e2dd45c191db176e3c2c8ef8903219e2e5c5d68bc11ebe4f3c6238c6123c255e4b0d91e91202376454f8469274a22dc48289071946242462992f30602434c1069621193a32ac3d3849d23e248248fa91f9239a346c68694211e0243348e191c521423d6c7ac8eed1566029c8eb957b29ca3a64a29925d1f76135c29b94c09bb3241405090b09c0b243c1d78e05120a0f5413c8c3f176e433c5948f5323ee587c5c18b8b172e2eb45e08f5f279e35148e991db1e16477c4838ca312022424629830121a608348f28c5f2a3631d454f961b274a11a47a891e92a4a58745bf944f177e3d743d392f32c42327465591f1241247d48fc91cd1a363434a108f01219a470c8e290a11eb63d647768ab3014e475c90a8dd929ca06bca828fbb1bee37cab66c5770f4e11a48d1963129955b2ea928f5128ba499c54f56c998b65a82aeac7ed2ba94f769ee88fead1f410cb4756c78f461b443c8569186065a42b62ccb3196a0b241688918ad874f347a89343153d5b060aa8b3aad7f08849b64f9b837a3e6aaead0a5121937166e295d4ad7b2f047af56bb9a2a20dc68b56b98bba194c8be555185a65542b2cc907008e59629e4c3b71d6a3d9c9e454519b8636e66dc9450ad6f2d5cb0e5155a2aa4562b5ac86313ae217ab59c09f2c4d5ac68218efb10cd54f6991953d10cd5abe54f8b2912023a2c77692cf211556fe991948912193c8679095bea95f3e4ca5756ada3ae0e449f356ab84fe5a42b54c07905a60abab53c0ad2c4d5a968638b4eab7b09fcade56a3a9625a5e2309696a95f3d9ca578eb4ad4331c4b10569f808e50a29c8d4e72721455611e91549e2f3c5c915569da3923a2a994cf4726522ad2b13c9070422589aaa3d3cf1eba551ab4dd0df008e44aab4cc4a1285d5a5e2f0936e9e2717847895695996632d496f82d10592509ab49c1f1234d454e12a9152ad2301f4156568f90ca) (ReplayFast.packedGroup 6 0x1e5c7ad87bf21424e1cb108c9d195647c490494b71e664354a3f90cd213a15dc77d857f0cee16b49a6951526663ef475d92a919fa22dc9239614a13b23fc9d28ab318a6242454f8b3b1df619dc84e934d169e4b3c75d93718b3a4cca998d3850da2222c836890ca8232a7c594890111fe2acc9d28eeca06f241c48283d52a3611a40bb95d111fe09e41068301121a40dc457888b0f4e1274a08890502ee0f54ae888ff120e546c24e87a708d209e41068301121a40dc3f388af11160b8c16b93312a423a6494486992166538caaf9341117a23049b8932310e221b48d29025275e40cc3b08f72a6e31f9ca71955f11fe127448688af10d24dc4b58877d20ca4852a08d633047e0ab46e195d7202a3d8c7649411093a1e9c48287e7264654f443495e10b021df481c84d727ae4f12a08d1552bb6136481c869f0eca565a90ad03b1d7548ee91d9060ad97048c09296cb28b158f60ad963ca5e74ae4686551b86020834a8d5385a70a240c32985dd094a15eca3b54c18352069a9c2c903270a237473d53859206243c4828907270a242410683d5060211a413c94c11a12222c4868cfb0fa622dc6d4911b25e6029c90a957b2b665484a2387f50ffa514c32c85491052209c46796230ec25042979cc3f16523d4c8fb91d32c3e2dd45c191db176e3c2c8ef8c53120e242486991e5121e241410683d50602546c54f8f512a4a58745bf90c317823d7c9e78c5f18ea586c8f4890308d209e46a290cf194624044458d2311fe2acc9d296311dda3d545d48bbf1eba4bccb108c9d195656cc24e94cb23e24824991887110da4694b5a91f511b647e486091cd1a363434a108f01219a32e4a2e8ca72142325c7ad8c8f1eb20b8c5c59633077605dc7df823f051e0ada994c1771f7d478ea729452a79b1e9c42f8791272e12847365385987e2edc48190cf16523d4c8fb961f16ea2e0c4878905270a05dc5c58b97175a2f047af93cf12be4e04a60890d0fa6446c6d48cfb198a35148e991db1e16477c4838d09194624044458d231212314c9e690d318be478c63a961b23d24aa4b1092f31eba2efca278b7f2c3a54947a88f4726522a7c55a87a729964a7c24e96670f2d4e16a60888b1a8a243c5db93cd187e2ca47a991f723a6587c5ba8b8323b62edc78591df18a6241c48490d323ca24343e995b31b5233ec6628d45121e241448190cf1a12328c4808d2308d21e9c9c294671392236ca3d8ab51e8e5494b0e8b7f218659a45e08b8b1ebe07049e7928918be025c7758c75153e1e5cb0d91e9255258849798f5d177e2ea47aa8eed0a922b2c5648ea70a3a3fe29c2c90308d230fc5948f5323ee474cb0f8b751706476c5db8f0b23be479448687d3223656cc45b885f2996178499484a1220e5494b0e8b7f21862f047af93cf18be31d4b0d91e9270a3d745df944f0c3a185c30d88290fee463aaf5c65928a5452e25084a32c1951ee482849d0f2e51ec27684e509de4a24955809727aa047cb2853cd987e2ca47a991f723a6587c5ba8b8323b63c2c8ef8c53120e242486991e5120624343e9911b111656cc6d48cfb198a433c6848ca31a4623fc55993cd2d2e5494a65961d2d6a2dfca3388db21862f047af93cf18be31d4b0d91e9255258849798f5d177e2ea47aa86770a9221b44389323120622dc3e989071652240444584690f4e4e9424e87971dda1efc54f92bd1ff2011c28186592316455482d85d127e2452a88dc5df22355abe54f8b292d5e3a2c76595eaa8bb30fc483890918a6434c9b456cb9ece4832a60cc3f176e240c8678b291ea647dcb0f8b751706243c48294c102ee2e2c5cb8bad17823d7c9e7895f02fa05fc9c08d4523a6476c78591df120e342465189011116348c4868cfb116e36a4b65945d04f24ea418180a705ba4924abd920b153e323ca23846920ea3d4434f86992a4a422cb0e8b7f289e2efc7ae8c472af23184b0d91e123d2326c65591f12d82240c2349697093a40e4835960cad832ad47768f591eb64284a7d9621192e482465391f523f2473468d8d0d28423c048668cb925da42449f48f0f16765b0477d931d2da15176662890d1b52240c67d8c3f176e433c5948f5323ee587c5ba8b83121e24140bb8b8b172e2eb45e08f5f279e257c6a291d323b63c2c8ef8d091946348ca2e8ab51e8e5494b0e8b7f289e2efc7ae8c472af23184b0d91e123d24aa49799620ad972edc4818b75121e24140bb8b8b12be05f40bf93811a8a241c9e695252c3a2dfca278bbf1eba5b2c9d4890316ea2edc6a28b8b279a5494b0e8b7f289e2efc7ae96cb121a22dc3e9890f2da621143bb877f0f1a57848e156d3920623fcb4b890d116e1f4c4878905120e11a483a87a7093a2424180951b2da621243be94cb2bc239a481c918f27c2136471b9250a0d738bc26c54fb987e53ec483545d998a30fc5db90cf16523d4c8fb961f1706243c482817717162e5c5d68bc11ebe4f3c4af817d02fe24042c08d4523a6476c78591df120e348cb4b890918a6434c7c98c5f23c631d4b0d91e9255258849798f5d177e513c5bf961d2a4a3d44a2e96c30afe4d2c54f95039d8642ba8e1c8ff120622dc482890708d241d481c93e12386240c71b8ebb0cee48ba8e1c4d92a360c0448456cb987e2ca47a991f723a6587c5c191db1e16477c8678b97175a2f047af93cf188e)) (q (ReplayFast.packedGroup 6 0x241404b80472a9e52bc0be93a6ac170294b0551d39212240ca338e7b1a8a24144af8bb716523d4c8fb961f16ea2e0c5c58b97219e2eb45e08f5f2bc62ad47a395252c3a2dfca278bbf1eba53bc47f8cc523a6476c7858f4b270a0cc41db8ca31202222c1b7830b16765aac8e496af1c06240c867833306562edc4828b750da21b6c4838c3f2d964db462990d3188e52bc62f91e518ea3b048b4961b299624349f891e908c217843e988b71ed653ec8c790a126e64a72701ce0320da2432701c905012e06b419883b706165aac1b0895f0792519c7018333064e0cac4818907008e553ca57812322d23e2cafa93f1037a24343e988b72bee538c7b59323219a4554a2b87a905ea0bc423085e1204e24648c782d12d524a747629062ad5f578c55a8f4716524e141b78b3b23920cc41db88ff06165aac48194671cf63514482895f176e3d4c8fb961f16ea2e0c5c58b97219e2eb45e08f5f2a4a58745bf944f177e3d74a778cc523a6476c7858f4b06660cac651890111165abc3d38f591eb64284624957918c2586c8f091e929f61e449cb93cd29d612842c08e6d1df621a47619323219a3ad4b13906d12194dce7ad92e92d0543368b4890d116e1a64a39881b230953ee69186d129f65174b1090cd19323274a3f8ca7195632fc8f894b71e664ae49b955e392124e141db95e31c86518c4e489032d2e0cac445836f2d663a4c13596389d2723744e49697076e24148cd919524224e047499514ad674e141b783b72bc6390ca3188dd1392240cb4b888b2d6609ac2a4961112195ace483836f0cee15244808905035a0cac1db888b23364654908938102fa05fc9178e931f2652bcb6596b3267e4c8c7ce82452bc224342d9950f2c66591c34c87a91d4958e63d1890d10e61a843e988b724e23f3c2fe9515921a1a84a8b95712b7615fc77d881b2a29518e4808903270a518c4844e439202240c9c283b728ce2424a31d69706620ccc193832b1c721e8c9058907008e45549919463121a532cafb55e392065a5c9c2833106560edc482888b0f4e1274484836f0a9238e4a3389c90f2e578c13596111219578e3df88dd11b2236c33b8549093a1e9c234919b27764d4c8ca9211051e40549c08e990c3e18a440b95e3253a4af44228e42ac2319dcb4b88b7288e1a64b084e439c8658e271cd1a32996177cab8890ca70b4e1471c888b0da25a344864e938a921fa433b96971d26543a911c90d116e488a71cc903120238e44829387270a45f475793811bb21604368951712193abe4808903270a4e1c71c890522fa3abc48281ad0142405c2c086d12a2e2432757c903270a24049c38e39120a45f496586d1035a028475790b31f161604a8b890c9d5f152448292cb0f6a243475794bd0c6239643144eaf8da22434a1b927f2a3624228bec3d525954c6656480f7263143f687e917ca823194cb5c90fd936e43f2719ceb71c66543a998d22f24aa3aea965c90f115e4b2a71cd385111638e487c890cabc7185473a929c9c734e1c9c289031c72236446d878d108a2144af14e3991164e14368906d121939167228e390b65578e23487b5121a1a8445b94bd225a20bc75595f109b2196421290e5286d51a67648edc9ce339c481c5387a70a4e1c47296c728d2578a9c3d38511164e1c481933111ba243ca338905282205dc2c0938511b2236c42288511d5e06fca1c8fc329ce11a488594e52be21e8c26984252c7d4e1e87c890cac7f2434a1b8e6329793abe482890f02ee24042c083bb0da21e8c481888b1d5e06b49cd90b1287223fca738797200e1efc2c086d10f46243435088b71d4a44b480485d1121a22dc859857f0aee1b442a481872d2e16cc77d84352a2a50dc78695a124c13abe487890308d20eec48686a1116e585ca5e912d04d625dc7578eab105e2424a0e8ff711fe405424e8fff2be21efcb1f50f990e61f4cad95411a8224e14368890d2a2f21ccad84ea592025a6c8885411a8224cc442288dd121e519c9c28ea512022424a7385810da21e8c261849d094223fc77d8ec30d2a42bcb2b912a9d4b240c9c287a30da21e5c80389092662214446e890f11b6236444585770afe3a942a489091e264054a8b890c9d4b3beca8a8ea5121944469c688b712194e368a893f11f9d435648294391f16027c8565411976e2dd4481933110a2237448794671a8a236c46c8905270a328c484941106164354a73849d09422ad49c681c522223b8480a8851108a236c46c86d10f4615242d58efb0c521a549a68f0921f24a729c6cb291ea647dc8e9961f16ea2e0c8ed8bb71e162e2c5cb8903219e2eb45e08f5f1e962a7c7a895252c3a2dfca278bbf1eba53bc6298c5f23c24e34b0d91e9198a348c59d91c92d5e3d647ad90a1270e58844868d09194636a467d92a8a1ab328c4818b75270a2edc99888d911b623746a2890f28ce2144a0887a30da21e5c484830b1206243c44585770a9215fc86a89090616240c4878f13202a545c48650d59df654544868ea58a92585ca5e951704d625dc752901525c6233c9c188290cd24022a8bd617297a09ac4bb82b51fee3c34a8b541196523d4c8fb91d32c3e2e0c8ed8f0b17162e5c8678bad17823d7c7a58a9f1ea25494b0e8b7f289e2efc7ae94ef18a6317c8f0938d2c3647a436887a3198a342469188ff28225a5c24e8f592672) (ReplayFast.packedGroup 6 0x532c9aa56b9ad722412b24d64912155046a088904a1e7539c87955cf82ee573a7dfcfbf121d5616ac28900a7374e6c48254ab9c4a52aaa39ce1728e5581eb038904ad2f1c2cb4b511b8fb2446a87ed0fd120955c62ef9570ac631174b185657812a595ab0bd617121556be9c095aea30b46144865553a646554a902d20512094b5e38792d69e5b4fc47964f2f9e1a3cba6e0cdc11b763ca26e3cdc71be15ace4808907120a471c47f960b08d2272446c88db21021e9cb599381267605f48568f931d8650fc486914b116e3d6cad8902710da4c8c85d86591c7d5ace8e388ff08d224147b796b3024640dab59d1d729ca514c9f89169206d517e4818e93270a222ca2f96b32d6a2432b53c1252d4d428673588ff120e2414142828305b20b54a2c901722aa539485056b38dae1b64b594e9392064e142bf857728be3adca6594a51219420648788c311ba4204486560b824a582ab13c1252c4d5acea58890c9c871bcc37892bcaa8f2f045df8f5f2a8d4a1e2199286a35f46bc25291af11ca46bc2bd89030ca6390a779cef31205518e5da90569c8719bc2ee864eac8b23fc7119644aaf311a445b86990f4e1cba7adc8b72a0d50462ee9410a0c7243443986a11f9d43363d195f78f8654e2ab6c2db2ad94dce47f847d119a4cb48848e9f245656b441585410d5e40e2850d5db1f7553ee25084a31d6d5b2e9c191030a8e38d475b56919df63e2c23d94cca3031ed443b91809cdf3a2c7aa536d9eb259ac74554d3a8b242baacbc8b72b2d4ea648281c102ee4a226d3d45f29614606331949a9f8b237436887c31f8946be8d7938523021f4c4864e6b920a0f547355181919a53e439e890d297a240a9e6c7c3268a54e2b63c6d12d8e4e5c9e684a11df639b4b2f56438f4e1274b2151afa35e4e143f388dd2926240a8d7c903121e4e148d788ff2302369a735c1772ba1460648289070f4e029c18183d508d2222c2a491812af608344845181921a46048134da7a70a369c48654a9919a1ac43f494f8a9b3082c9065521a9963adc25187969b4f1e9c3e988cd28be53e48e987490d62369c3cb5539aa721e5a8d7c90f120a4e1448091c704f20f5470183bb27d605dcae89049121a4e1470183bb238e0f5413c8469116e46bca9083011211548644593850fa6583c48095210fa64e148e38907051e0a5ca6c94a905c63b0473593a91ed60b7481c849d0f8652b47ff8de5202a534aa54d4a91c364db2a90d50720721f0ca908e6f230257b2a90d5211c365a42a90d0691ffe1d0423c95212d95460639e873f204552a64839385238e0b8c48090692d9611e4a548909041a58cc3d387c304ba1e6c7ff88db11b240e4755874f0d5e1a7c8c054a9920e1b6cb1987c31ffe242481c825d0e9e1abc34f8833230146be44593850fa6583c45b91c708d2241c48091af29521ea417195212c9e5a443a087370e7a1cfc28090231ffe151483454a988d246bca548e1d26d952a63e98efb29525b2a9b6d4cb294952a62a294a8ad973bec8348eb7086e532cad8924d264645544844e03919a11f433b854927055a4670e94cb29494bee97d8f00ad1f5a3cb5a5525aa4a5872b10cc732c415a3e43985830b0a5704b475607893619c4b5c551b87aa546a9c2d385120645ce2ee8653094a51de2bd94769c7337fc48c4f5d8b0256caa28d451056d4b2e55a8f46a70b240c9c292caa39b40e483484d8a3e3317c63a961b193632ac8f89375290e316c8fc8c47239a3d7468d8bbf1a1a513ca108b7f296e587465e8b5729da2d3ab16d1a7056e4d648038fccab0310d48825391a02a4eeab57cacb01ea2b22852c6d111ba1f6c8525305a6a61e5a81bd46711ba3da2af1c30b2d55474e36c86d729614e169c2890312020cac8e995e3206e4c144845037920640dc48455e3920a474c0bb938506660cac1db89031202222caf196af03824e44368946720da24329c8cf6f25124e440528f6902465602b57d5e30da21e8c48291d3270a0cac48188ff2ac2468ca3393eb04d65aba982c3b704f224141ea9305268e0a3cb0b890ca06f09e4195890507aa4fac46e9036ab0345a49f8890d10e61a843e98fcead5f585c48655e3920a474c0bb938506620ccc1958901120e578c0e096af23a64e14af1890712022424482817706660edc48194671cf60704040818912c20cc4195830b2b525aacad0827d07025164486960b0fa622dca57958129c63b049f88469288e463c34c962cad5f4a2405196af1211578e47f91d3270a240caf188ff0f4e240ca338e38abc724241b787a7120a0cac44585491c7223749f5826b2c22243271cd6971c71474e9c291d32bc6240c48487b522e624328e9c8ff1212578c48291d307aa09e49c2833106560edc481888b06de0c049a382ad0a9219dc80a9383118a41e48cd9195051e581aaf1c907120a474c1ea8279270a0cc4199832b076e2404af196912d5e2422af1c90d120623fc48291d3270a242413c833106560edc445836f06024d1c15685490cee40549c188c523360a3cb0851d3a3a624228f1d45923ad5a6670c9698a7e7453c9f991e2a3a7474c48195e311fe4e14198833306560edc480830b2d565abc48387a3121a45ce23483b72c2e52ec1358977283d5abeb57827d041645cab57c90308d20edc48294592c1652bc85691691ede475c9f891e2aa9f))) (q (q (ReplayFast.packedGroup 6 0x3ddc2128e470ddd4a1e9439313210246bcb6389011bb21604439888b0da23f8443287ed28294a1e989908122e64e14b63928712014466197832b2329369e4bd910ea50f1ed4439878d0f12236446d92871b4e23fc3da86a110e6240c45b94bd08d24ce47bb853728a6196485d88412231369e3c487b5120a1a8443980a72512369c48280a71206585c13882e31eba24226d3d087120652f4a2d8da70ea64fbc82192310a7a1cec39c94cc9ebb0834a465313920a4204350887322e6222c8d793852d8e24044e487a3262606b44818f5d270a4e9cb639385235e42048b989c926262404482888b263624140d6939b012e443493390b32a414e9e8e388fe9ebb49fc7ae88dd13924c4c3d1890111164e9c9c09590a74f24140d6809710e6475c9d39267024a56cc3f68f689ebb23fc8668f5d2d2e539c256938120864674ad984670b025354ab896a31ffa572c3558ebaa33b240c45b872f246a4672ac8c903116e52f483a919d8ea64fba98dc9032c2e24248f1d60b287e42b27aec873219a539c25684ab2162410c7ae53138f46272446d88d9120a1a844398901238e23fc943931329d6028ca9c89091206585ca5e84690e6251cc6d39637210e5394a1f91e2a62721cc46c88db13921e8c9438901238e23fc9d487a313921a84439888b251242cc48194bd08d2516cab8952110a216042bf95cb23ae1cec39c94e5270614f47bb842526261bba943c6a12702240c45b94bd08d241d47bb84250dde1be4989865921755486481957128b652f443995b30fba410c8a59521250e1ccc39a931aa12b3d1c55a86532129528e7a391c8ab7f31d4b0f541584f2505298dcf770a7a4e0a9d0c905023e4e82a90c7a728b65482a49cf47238e2ad2840c90922e623948405173a70a45cc481888b10e6524c2bf86d128b65222a49c6d12d6945ce8b993850fb6524c48155538bba55d28b9d173120623fc9c295712c62590aa0ac3b7232945ce8b993851116240c2bd9414a2e745ccaa98908a2e745cc4845553a35e0c7448289071202582c8569552a2e724048b99385111646bcb63836d06c22414483960b041a4c6c85680a7251206f44819571116e516ca6596b50b0215fc77d91d72b7e1a640d794a3288e0eb41d4919ca2e745cc8d793851212471c47f89072d8e2404482960b2b2224143d3890308d2457448184a12296474c34c94730e7a565a8aec7912a721b6c39b962904d6409a8b9d173120556463f6831d2b22554ab63c3432d8d584661e95ea9da709ac76d82b2aceb0d0cb63520396762ca448096a12bd6480cb3a8ed29ceb32b465e4faf969a05ac5a755eba13e588462991c49da759ac79895dcaa7f1774a9f55b78f4656dca20c99122ed5056b5a957123a61b5ca0a9440ad8f5b1c8b98902ad8f5b1c48456a5ad4a2d32b63d385210224141ea946711165b1aabcd4591f15534668a88371a2d4d064639340acb32d34b238b4eaaa7240c9c2955311ba1fb4a4955539206240444591af0fda554c483820d120a0f5418f831d295a59643d39289121a0ca41b0836d270a22dca689385235e2404aa9890706520dbc1b0836d111655e2a68c46911fe582c0de921b1ef655c4a2d94d1291a532cad982e32a0a5ad4a2390271da6236c3fe874d2bd64ebab2cd65924ce3ebaabcc49d08d21e9c48688b7120a0f5418f831d295a4a24859820d2af2582c183921b1ef60b74a6882e31cea584429e964eaaf355c4b4b964311b6236423e849d0f863f3481d9109086e140cb5195790e9e42ec7bb929d0b9614f4420853722b9554e48191af2aa6241c480890511fe0c74a2f831f29164a240de960b24362434194836106da4e14ab88ebf120e3d9c824949107560a441d4828f22b5524623487a7116e511c81386990e6e5482a68c8b7120a4a240de8ebf2c16160477d90210d3206bca2395971eca1d5482483a90522456e14b891922b60bfc06793b6aaa7471c9c2545fa35e4e1448289011206519c486831d063e1fb4445957128be554ca33890d2ae222dc48394d111fe582c90d8ebf29963beca3986992921554e7e595532996589c75f921aa923524423487312bbd517ea73948b2882590c47f531b85064c6a749cebb1eee45e2840d1af06de4e14445890712024204749945f11ba2724a3395b12d4e011c8aa82eb0f52529448395b1008e455448281ad065642040bb939b11fe1f0c9ca94e72c4e4e9c7b454a59206241c48089051c0623fc04b94a502fe553aa52c549119a241494490b3299a4b2423a847b121a48ac3e99571294a20b471987472a715a9e8d78e9328be2724ad888dd270a0cac8409467120a5a9c0bb8f8112061e9ca3391af065e0ccc195938512025acc23490a0ad4f3a4ca2f89c92b6223749c290811206519c8d7832f06660cac9c28907120a2404b598e03041a5a9c47f80a728ea2414b539195050a0b541418f7b22aa51648b4813b204151d60be90ad1ef64c6aad8d3232b6224328b1c90b05ea458a8d8c17d1b2a46c2a11cd951b2e508ab4cce132d31386e70b8e1b28e950ee6c98d91287547768ee8f4a9e173c2c7a551dfa3ba477a7a7cf0b23bd3f667ec8f4e9eaf3f647ab561bac3647a27f3d61b1939587eb0d8c9a9ddf3bbcb0f51f7a3ee587a7afcbc31ebd58765ac961cab470664ad155b5841a56d2969d2d31fcd53d6a7a890ea6ab) (ReplayFast.packedGroup 6 0x3e9c46e91129d5f240c2309356a7d34fa487589009f8b1eb438a8fc4a2fb3e24a065387918a11c4315568d86ae4daa93bd5c128e63adaaa2d54512193dde95e86f31e114a9e22f92a6a60f0994983500f8f461bfc8078f7713221a6c93b4ea5860a0ed48745157812a455a8ffd1ff20b539fe12a8e7ea06f404c8f54df1869e096485e519f85d63deca4650cb80b6432a73fc1f1224942de85b8e5e9d03243448193570a7222dc233906124723a0293ed27d120d551645b9544a263240c29991311cfe467a849c46921253fae486922b226e57847f55035a72640d489f54419d0244daaa2c90d10fe551288ac8af222943ee87d8e871e2d36fe1df81fb1b7d551e8ef95469eef403c7bb9440aa2b22dc793524ba4223f3a895d38f1d6d513e73b8e830c4159ee1d98918a6eb3e7477c50b7920e27343858f3b1f4242da78bc82f10623c5a8f8c3b32bf153a67ce805b22054fbe45b93eea6231e8c7d08796acd30d5c85c511b86020b7288ad11513b6444a8bdc653094a45ea83bc63120ed581e7a39607156959d641589ad104d42562bd9094a0cf109428084d4a21f222c85089030bba51d2a08c49b28214286850910f06de242299dc2fd2a55443e887933b120a240c83383d12cea519c385890d2236532cb5a5067921a1f4c481933b223636a467d91af176e240485092ef1652443cb6791c12d6e2e2c7a991f7170a2e5c97396bd16ea2dfc86791d123b6477468487090dfe1c2ca658d4512120da469190672d6a241c61f8785198a59a2ae1c9cb2b853f2e63a961aa21f243c38491ae9ca357748678902a35f37e48d7533ba6761c2c3838efa9d274a74233918ea67737e485091af06de2422b4fd69f12014286850933b1d261c2472887071df624344879467068639444498dbb12053a4e99d8e930bba240a749cbb71206433c5c58b291ea647dc5ba8b83172e2eb4b5e8b3b16863a4c44990a1267639443838efb0bbe3cecab28ab51e8e4724b0e8b7f23a247648ee8df929961c2437f910f1f961e1466293111219443e850870d26764e04384910f12022ca47a98b3b16863a4c4498e511bf22edc4818b75219e2e2c8fb8b83172e2eb4b5e91d123b247744848c53232a233ca74890ca623433c6a28d231a122e2c87c8da9120e30fc67d9668a9d31c246a287071df61bfc6518d230a92342487c8da90fa653a46dd9023120e30fc9888829198a236446d8cfb1e1a434c9e78835106e479462f8c752c3647c49ba8c8f18b60a3c623915320ae59acb3d944ea97352e489552cba596472299dd33b0cde4284385870724965814481533ba1424cec48295150e16519c6f883d11126240c6dd890caa2b37e485088932a2a3314a74890caa2b2dd45948f5316762d0ca8a8677156a3d1c8e4961d16fe240c8678b8b23ee2e0c5cb8bad23a247645db96bd23ba37e469190a10e12351437f90371be23a4c4498d09121a33ec87c8da9187e59a2a8acdf92142224ca8a8cc529d22432a8ad0a11d26224c5db8df1206e37e485489030e121c2c38386ff2a2a10dca58890caa2b240c8678b8b16523d4c8fb8b7517062e5c5d691d123b25af48ee8d231a8a342459d8b43156a3d1c8e4961d16fe545444990f91219545661f890d19f636a4b345639a9ca06b42349636a507187c9418626a06f37e44838df1112643e44864e3f886e3cea7adc09726194cee8508709121d37c6850857f0aee3cea794c90502fe028c94452839cae4a0a6ddd1d32d693a4e7498dbb0bba240a6ddc90328ea3a4a8f4cedd1d8e5572a74c7810e0e1c2c3c28efb2d693a4e4868e9321421c1c3858efb1bf253a48f494672d6a474c48151e99206242474990a10e121c1c48291e9120e1c2c38694b11d7a0cac1db91952c5205fc0be8f92aa5342cca949288a3d34284749890529d21c1c38591e928ce0f4477d86d12d6a24328f4ce9321420edc384870b0e0e1c3448294e91bf23bec486887323d256cc3f69194a3d305f40bf934b0d4221cc75e9087295e24227a5cb7f289d3a4e8508709121d49de93b8e92ad93242462990d32d91419eae09066a143428448654758cde15ecb024ed78f82232c33c8ed6a14345cc7a6528390524c449418ebaad6753947d64f819d3259627b0c4710c513f667ec8f60ac0b194cb02567bad6e2dfa84ad09512093a2e62d8e8b2cf63122aa7d4eb29ca57c298cd31915953a460579160a7db3c3439e82b69cbf397c9f68e90ac8b3884b224f0199723c02a52c87d105e44b28b9cdf922e5523604c948ca2ab20642d956a7a9de317aad8ccbb1e0151a6a34955cac4f06dc8bf4e478a7a18bc72354259ece5092805d02f2015456e80a95a0a51f1d4c9475491a012246c43e9138a8bf48cc9188eb6a2bb4e0482456a39c363aea8ced3131d75548623287530e5d4e9e80a82b4a7df3adc9198e398a623f3aa05d57f28163aea6facdf51c713f869f18eb8ab234b1c358924a9f7314dc7dc4f458a924c427abcf571e8959a64848c5321a659a2951c9050bd6194c951531b8d5e408aadec3bb2b79420647f960f0f8656b4b22927324554dce47f87c326e545ce8b988e52101391e314899725094a1ea279056a62717242e5891aa10342048b99385235e4c4c9438e47120224143bb878927024c6cac84e47a70221cc3c6877f0eee1e2447f847d120622dc35094bd20ea)) (q (ReplayFast.packedGroup 6 0xc0473f511d91ca4f7ab3fc90125da4244b3f9217008a44748a793f12d0d562e4858f892b16563aabec90f282a5d0c1db890b232a1e9cabe9538a6df11749b757519e7654e2accc88b2b315d3e887890aae9b4cb4ba5d22b2ce95d26368906c9d633ac42848f16a1f743ec47f51539f1207ac8a9537590e65632a04d25928113a1e7638e871ec64dd2ba3c7a12a714036806890eae8b243c8ca854920455d0e48783b720055d0648793eb12e6400ab9fc90d0fa648ac75d869d2b75489e0fa9226abfb3db448755ffabfe49d2b6ad6d5264657f4483573d80a605740ab573b808a05748a754c9a992243aa04d185281244b49919218ae734c8c1ab95b2aab324240fb9558a25f44bc48057379c4e388c93a57339d764a7423a862aabfb57f4b995735921e0ee480152e59d6e3e84972513d84aa44f2b99d3232daa4562b98c88710da56cab97d12d134e44e2b96c79313a21e42b95c5390b315ca636888731c854a0694088feae4f243427f8501266a22c493a57259116583ab6dc909041a5b6a6f3cde71b623ad27cbc7b51f2d4e7643f8539273944be214912eab5756ac8788906a28b107ca6253d588d24f5277bc6d91ded4fe69fc890cab2b3c340fd95949c0b242c0398e04aa7b54f48a75297a52e4512b91d0cf2bb944f60f5913cae4320dcadd571f8ec63aeab8ec26b1f120ae2806c3b720195c6e09582192629395e3138e570c3d5a76314969d0c415c66480842926415c5e48687d328a93cf62e184330b6d3a960e183671d49374e4808dd325595ac6b588f3d27055c569c0817724c55a262999688ae27119c8bc565f8fd2597ab88d0b3038a4b22b87c0b3015e4622b86d1f71dde3d4c79b8b3b2d9e2c9ab85c09f007a4f1ab84c8dd0e361c747d390b529e1382e1e591f09c1b383470590d723e15c1e2b4888b2b655c160bb8f4b92062dd47a552ad920215a498192aca93b1d74a4e570383e60af415854419202243429c88752df242d4a205701a16619bc7d656ff919e15249c152c78f561e7c95e52e5a88650027e9cfd308ea23342a492e5258e3aec91586af10594d3e1db826b269d5bf648790ad1b4d43a618790e8a2d726fc8b550b9a1de42e2b7dc833253952e648387a329715be6486853910ea48e2961c87525855bde48294592161447e47f90b308fa440aa64c8c3299226ec88f547fa8fe3e9465c533d88fa4cf26d3c90f1b4e4122b7ac1fb06160ae2b79c56920495bc605a80b92311408e46783b720453c861df8f20addf09c4a464eed89b657c4aedd5db120d59ee1d7967aa0a70eec829532b82424caab2acf512ca94e669cc8eed12015bb6480803f27c55bae47f849d0f863ffaaf3c907041e579ab0cd4e50ca64082777ceef169a47dc7a98b29164e25645a75035841e40d285bd0b712155246a48890c9ff3275c7fc502ba056241a8cfc20d233d3a067408900ac871bfcb2153c79b264f1a898d131120158e63d19638a6831c549a05615916e5852b6bc5eb2dad387670e9618ada35b4448654018fae5002819c127206536fe1b78dbe9cff39fc4844df1841e37c28bdd17b120959a61079668ac4f0be4b1354a5a94a2432962d2c512195056a0a890ea8eb1774a3a55538ce2554aa9fd53f1209597e380965ea007243c8019194a33301cc8cc536f8e3a4dba841c27d2105428644590a0aa67088ca9951b19b2246c2b74c90502ee58eaa64d4c9121d5b9e6cf8d9b27d136866d28da127d15b9638e928aa4a7221492950f189ae539487855b7ab6e242ab71c7db20d55b8692e9274a433486448056df921a1f54456925aa0f3233c83c5029a4b207a4814890aad3b4e04467889b23295956b2a969cadb73d8cb6d56dd9d3e3aeab6dc9091f3e24d489256d990ea3faab6bc8df2765548e2fe85f92be1586648090b510f65862b56d25923114ec647f90391d7611cc880559f920622b483a50d9a1b2240ab0cc52f273954de0f39536a1b3118c86c513b86ae44ea815cebb20565862a08d4111209390e72188629be7118c9154e0585824592b6ac87510e6240402389069d4301c4a164e6992120dbc02d95192ab1470e48083572d3d5b4e48290ad29164adab68c539115a44da98ecd991b263d9c1dd82aca0d721cc82656c1824e15f4482524986420c8c1cb8df6ad3b2cec4808b2721d65a72812c7d32049500634b9400a6df17dc9b74ea78f5a4ce27c2c90f0bc623147c24eeb91161f9c992547b83ca54da9e2ccbb28fd41968328902a7af0af40f89352aa7b487c8b152159f4e5472832c3d12545508e03e9422a28f4fc429c9146a7eb22b438a93f4ad6319c49c153e787764f9aa8cc96b22813fbe48386a1120e21cc7f74fa3a8ce3e8c721c9d910c13c2648783b72436466a7bbcf770de23c228c8c9032322390ca8c50838642420a7b9d4e5035a134a819c581204b222cad951a5920a40c4944817f2af1571ea6595c69b6724140d68db2a2cf3ad47c993c6a967177c8a253c7a78e52caa0cc90b2832459a973cb7f17324b9a9efc6d127bd55e648281ad2af1491e6d08d9b00f23e24159565b92061974b2d509d88d21e9c26b55fba07e57eaafbc49d2bed56e614395b8a3330b0403c80eb23314aa60fd8dc2ace359c4486563dac7a2402b1fc42910fe1662a46c2e7291954863da9520abab0c6caea524192161c2c9204fc3921e) (q (ReplayFast.packedGroup 6 0x3894b2356058af62394a9a55cb8d62572aa92c1af07920d6c8bf55c7ad2e1e9cae34ea184d63ad48568ea0a3c347846298c5eab6f56dc5598f472a4a425447f86732c0956deadb8ab51e8e549484a866f2c093d2e5ba92e6a637233498d97329b3f242c0f38d9eab6f56dc6c78d971e9556deadb8d911b323d2aadbd3812b6e519c4af9664ab6f240c9c095b728222e2c33b8b291ea647dc8e88901219e48bc8ec92e92702126c3299476a5d324145db90952a4a2dd47a38f5125d25b3c5c18a9f16762e5c0d6809716862eb4b5b8b4d169e59642eb90c72cce16046f68f8b01ba24245a7859d0b024e049318677245e2d3486380792cb23d4454f8fbd0a925dcc8548d230aee15fc7c7965726865afc4838c3d0db61eb46e69199198a15fcb2c8ecb1b425b9c96f8d0908ee13ac77d8e6d1fa21e5cbbd8d450e0e51b467e8c911216328c923954727d25adcb8251998c5218d48cc890b2d2e3cec77d8e6d26993e3e33b8eb5209e3b0cb7f84771f1d599e44596669b9b19dc2a488cf2dfe4a0c23b8e6ca15301e4a99904f119e21549415667812e4e049318909061603ac03c86770a925594b3390a91f3a13a427180e90c52187cb7f818f0c6a23248cc890b2d2e413cb2b93432a66241c36d8dcd10ee3ddca4e92bc9b9b39b4432504f9d6a3d9c82754118cee05dca088902a63b0c2c04081f5263947267a891c8ab6f2424adb8dcd16523d4c4808f4102ee05fca2c8125032a047c4819095167654942c08b431e8e3d44b5b8ab5153e5dccab1959b1eca3784ba7559b91163684b7381f72b363b0c3e1945b08fa415421b94b11219566e1db830b2b36370c48593e91bd24282ab1cf51153e5dcc7a38ab50cee3b0c481817f2ac63e7449980d527921f0ca2d847d09fa132c9aa95711219558e5a68da103ee558cb8e8f472e2a2ad2b8ec3b706165c727a0d5b7120624142be938122f6241282ac67720aa13f42659354ab6f240cadb8f47156a4e047a090fd1e822424adb96071ea22a7c7a38ab5111624049c0817d035a025ca4983072d7e4a647a5919f2dde3b0caac9773120e242cb4b846928ee4f0477d8f8b25d23adc06b9055292a138c7bd5493ab6e3d4454f8f47156a2ca47a9890129260c2c4845493a926389471496c3035a025ca6a9604ad874254b678b3b2d85524eadb977302fe05f44848f51153e3d1c55a888b1202524c36d8f93120e1eb4af9850109c6139426590392b4244749ef87971d2e516cb678713108a41549aa55f3ab6e05fc0be890929263e4c48387ad21de1b6cbb98f41111657cc21284dd08ba4ba4472968f121957ceadb8f47156a05fc0be89090db63e4c48387ad2b424f04af950fd920a126c87e56c3acb25de2974cb291ea6240484a96cf16764ba4bbc5493ab6e5dcc7a88a9f012e24040d6817f02fa3d044848f47156a4e04a3b8f8b01ae036ca4996c3120d5686adb8f47156a3d4454f8901035a025ca6a96072b42035cb028facab4324240fd83b72b6e05fc0be8f93120e1eb436d97731e8e2ad4445890127920ab4ad08ebd28d651b448588e50f2e58c423490012d9e13b47d88efb20aa3adab8ed45122813d0648495b71ea22a7c7a38ab516523d4c48094e50ca6133448290952d9e05f40bf809716763e2c5a180dd01ae036cb5b92cf25d23deca498907120256dc4848f51153e133432989051e8e2ad4a7280971f16037406b909516523d4cb678b3b16865adc96792e91ef63684b7380db02fe05f4b03939b099e2634b6186db1e820edcb8e4f4192163d049e483b703f640046dc82ad21421c348bb54939ea22a7c02396571f2650cc9e4943f2926242a8bbd25922ed5c760fd971cabe73d1c55a95f328b61c4c9a5890cad873d1c55a89012d863d2c9e493c11d86516ca58890c9ef705fc0be96071ea22a7c7a38ab52d7e4a649e48f7b233e523423e8907201e242ab03d46712be581abc4c3b71db6469aadbd525212a19bcb02517b91ca45eab5cc4a52d7158162bd93812c0a240a6f7c7bf257936e66d096e7169a240c1db89092cae07ec48391412e3a0ab41578db9121651b46f796a92cd61a6cadb5787aeba242abc2c90b1e76585abc1cf3b22e5367e6d28d9f22fa242abc0c90d0d3a20ccb97577f82c216f2bbec6972e5d5dee974965924561ab4b3a4ded8b5e167c59d8b4f2ef1518e7869674a12b24145db970520ad3d2e9c090ad1e96240c48290952a493d2e8568f4b28c537a66f48ded056d3d2e9108f4aaef32d0cb5b4f5fad7a3d7cb828bb4ae5f5cbc486577792163b6ca065775a02a11dc23d88ff06165682bb9cf47093a2ad27b6c3cf1ed95dc63368fe2aedf1c3413c91a2a2a736946cf9152aedb05dc9d0562da34e58b447f576b91861c0c4544ff3a0723fcabb4c7ed0faa4faaaa1d54312195d9e48687d726f15d960b885c712015d8e48783cf24423db2a63c9070852531a87ec9050ce243f2a44d1d329114cf670b88ff0cee4d543e1933caec31aac34995caaebf2e5c5d6575d921e0edc135919a9bcf132427e4dbd921207ec1db8dbd1bcd5d6e368906aaeb3243c1358f08adab21ccb6a555b8a7a556ababc90f02ee5cd2855c8ff0cee42aa6f3c31f2436379c6d7cdaf22455d565a68b4f0ba2175c48d4f2f8fa6222c4144f3585fa0aecaeb54d7a9ae3cd47975753920205740229044ad0f) (ReplayFast.packedGroup 6 0x466abc8d75f16ee4b9a8cfcc47233d53a67ce94e8af1f3adca2186b124615e1e90888b7115a5e1abc6cffd2e655e2e0bf93bea01f06eca1c509f9892427aa46ce37224d45de85986711f555946b2890d89faf23147eb561d8e1a1c248ca513da27a241a747c87f11b222cc3d58e8eaa3f236c444951ea5bb241404b92dcad833d64b41939f2d495276908949ca07f40fcb608900a35323fc55991a92c394aa61db92a8aabb557448390d312113b7676e89089b734004b0d4ded9ea237b459455a783f60efc18595a6accf2cecb334fb1ac3e40066298c5a9f5b5c2c75a4f2591fe015c792524d8db24932b47d4e50ca2408274bd0b30ce63eaa7cbc9071f423e5c75b53df81f6458288ec3bb04f20acaad0c1391b5955260288252ac3b5a149b391c09f234e040bb8f9112054e9e29c890ca25f240443f912ea503441494093a6abb710b4aed4f519ea25adcb0e954923915b0eb618902abe74fc41129218ad87433cad25071a32a24343f69070ac57484445690489cbb0ec41da9392a26344c472e8ebb245658aa7bdd6b726ee3d1ab43c909041a5a1aa4ad1c31b9e5012a95d217058a0b2ca9554e980b616c2af1c3b703f6578a9dcc3b727715c0e1db9702a197432ca745183a3061d6c3ac8ebaaab33c3c6d091e8a3c31974b8c4fdd88424c828ccc30f23313c8e02d8f22a2db1a843d1916caf13243c13597890756464a883c4a1220d37864818469116e596a7a3cf472d6e5874aa494a2accf554c5a1961d1bda2ca4a5155c392161a8445b95c32c2d47568ea9666ae3b3d54bb991db2ebe5c72814cd9324b240a46f08fdd24223c22743ce87121157fe36a95fea7f34fe448352cdaaa64b32b0fcc772c3d3f9e63b8fe6ac3731dcb0d54efa9de4782b77d4ef18c14f3e9e791e0a33f4f3c63050579756415a777ceef170538367778b84a3a33bbc8e851f7a3ee2e0abb9d1f717093d568fb91d0a7334e647aa4f59a7323d628e0d39917013d467a891c09e6f3d4479b4f479e8e470281ad035120d581e7129606abaf575cbb95761aec23ada912cd97244955d62f39574a52f4a4c94b570587aa5c12ac6c7f12b19381e7038e0ca127424c4814f3f9e7e242a9a6c21f269939ee3848e7a9edb3db4487517ba2f62412b5cd6b912095db6bb689049f2f3e5c48350e9839243a288fc1c5223d5c2e108970aadff0eecb7f4f5b9eb62412ac9d593121d399e73389069c3b42cc80a80d722093e667cc890eaa4b0bcca92515383e2454ab2fc6cf2cbd386670c8e1c9be337c448353bd9c424ef2a49c56526065caaa00c6cd0e265002b03d3030a66166287ec7d51f093f463cf8fd0a11f237436887ad1f4e468a78dc909041a3c6ab33d1db2ccd3e3e0d68f8eae3b5af47855667acce3c2aaa9cf471e6d4cae18d932aa0df41bca3a8902aebf2e2c867975eae1b03ac03980c6a0df41bc7a991f7176e3d3c8e891db16ea2e0a837d06f28ea240a837d06f1e6e47dc8e88bb71e9e476c5ba8b82a44f09a4913506fa0de5c347a38ab511ca2ca42b7955312055c36b868bb72e3a3d3aa85c4352a1541be59489030ad241bc48788dd211d5c768e8971d23b541be7a38ab5086e1b64837571d96ea2e0a850c7e729c55b16a65886aad2b5a540b181652d89489690d92249ca319648724f319e6239428c4c7ad094a5cb29f2c90b05ea4f948c4925928a953ce486887329e557f63f687e72bf946b638491ac9d07196c8c54eb19d62402279fc8b71e7d39de73b8e830c5145f6485826b22f93f8648081eb06ae3f82bb3c90d116e5d9a765cecb121d4b86970890e9bd3243445687d52dbe3aec4df94aaa6af240c23393569cb710a472d51c59cfa397aa36d46d2a12243abb1d4e7094a3eaaa50c90f04f2528294bceb70a5e4a5a6c8cd991b223654487902f2ec55886b108c5323894156185904eae9f240cba78399071e4e0482a84a10e3a516c9459015061654bc15681fb118a152444587e71041415636c86d729622432ba7d74f12061b6436b94b1121955d62ba9574ae9f23fc23b871d11fe12749c0928b1205440699b8e372201566e47f87c32155558e75a803f22cd5d1e3de97469e831f4c8384ed1905e3b42a4ec8ad1b4d39ee46e8e7aa2ab203c8aa534d87b24d2299bd33709b14f56281865927a94436a72865122195c1618380a704e20b729dece292779551e659876119693bae46e8eeaa8330e541c294189d970c6cb9a50dd98a624248f091e521ba4f3ab5fc90b2d7e37e28ccc1cd21ed373681893c79d6a43bc01d93c69e3724241808f1a9bd737ac9f454c5a98a241ab5fd2591fb940a6814890c9f7b24240fa8fbc9f1f049c80b524f8cee493a854d0ad07a246eabb9c2b5234e4054467861e9f7b08748914ded967643acbbc5667a5ce5af2733c8730d2e399a7c8cf91121d3e66824897d1f3153060de94c09feb1eb47fa508f918a178c3f38f8d211d431ea3a8902acff48444569196a58b1a843d192c51cbd5956b2a8f58a80f24346598cb525da4b7ca038ec52cfd51de1dd9476ad9f0dcc8f8547784d65a02974c5d10b715ceeb9d89009b5f15ec445886aa0cf24343da86a1247e419c73e8eba9b63243c7b4831f1b613da66cc8d93121e0c747b44db1a00e3ad46d88daea8231b6c991833d209956362bb88dd2b195806b00890ca4434c7491056659c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57ecbf6809f20163d0485a84772fe248ac21397e9245a423433593571c9e48dc3df8796afe318c4bf7c45921195fb64838e8f0da221d4a8f97e52456109c89597e908ee41caa8fc67d0f8a547a839d07324595fa6bf48906afd7241c74786d110ea2224406881126fe48ac213912b08ee188cbf4c62d1eee48dc86d57e790224dfaafdc1312bf55f96318922f20e741cca6a57e3a7325692bf0c905206237dcbefd68f1d015f7617e82b6a7bb0f241d59048abf3071cafc56dd92163b6c9ae915ea19b1bfc8664e779ea6554c593929f1565406e80d8e772db95e9623897a49bf74b549a4501b8c62406a8abd25904753d0e80697d52adf348c84d512b9f1a532c85a912a9dff150477f93812d614ac61908dcca883346c7714eafa9ce4d14a6a85472705376648283d51bb14d5e335867d12354de648687dd26f13b8677197d4afb71084a6f54fd99fe346c68594fd2fab4064bea57d9abd236a4bec512ba68a44aabdfd47511fe4a7cbdf89012fb6551448357bf91fe51d44828097038a5f6c94f89012f7e0f447708f8b29ca243429c88b710ea1f4c9ab8eaf2ece5102770c90d11161f4cafd57bfa8ea241448488ff012e0714bdf807d2fb64a7c480944d1f5a24347618539116e21d43e9888b2a86496484195fb2b663e2c77094e525615136482812d02fa50e2a4dc7a50cbe526a904c8af0fce557cbb552b192023abc85a89010a7222dc3e988752561551eb538c472a8e316ca4396a123f24824a2657dba8ea23fc94f8905038a025cbed813107a23e2c95b94e5270255bc3f3890d120214e4456951d1e861c7438d9440aadf5f6ca3a890511fe025c48581c51f060f4495b817f02623e2c48490ef11fe016c1b481b107a204c40e280972ade5b3c18580bf22ae50cc81781f5069a5e4c1298dfb27b94abea6592aeafb751d447f8905038a025c484956f2fb623fca3a890d0fa64a7c480888b2bf55f6e0608f8aa3f73d5ca4091fb21c147cea5b948123e64bccbecd1f92fa55f5e8708fd8afab43847ab52cd994e5ed4b3b53779e8e4ddc96652a5a3d64aeca4392a4afa7472cbe7cd1b2f9e3d5a8fdd1fb213551368e594b7289a3d5aa25d44b21c15f4668d8fd92f9f426c870544da89a43828fdcd1b1c0f33fc70350119972404295cd2b923f55ade95c8d0ea84350848fd4e07a842343ab03ccad197d47be65591eea3b332ac65f4f559eaa47628e8d1d123b1476e7aa91daa05347448ed51cb9a8a472a80ccd45203143866a290e09d471e3c7518790a407480c48451319f2644c2947d28f120d365e6cb9028ad5b4184b56566d8fda59b2ae5d5cb1d6d524e32894929b93372448754259b1e5092926c4a3249938a67149606a683178c9a0579384d65e4ab1fc65d2c7d5b9625096e4a44b09f491255758ce655d299ece131c2a4cf2704ce091c0d589e1e39626a18b431447f55a184465682883c70b220d46661de9198a73347049cc52278416489ab85cd8f2e155e6ebcd8908a3833d448e052cda59a5adabe6c1e92da939f673e923caf97404c8f652cba5965a0a8abc05b026a088c8ab56adad5a44dabe4c4bb0972399a898d2271f594b16483826b28da4b1448553c7920e21cc0be817f278e420c3e9925924f648acb97571b80aa5c6a958d2b122615f1e0d48eda9e4701f479157c59202056c0da938ca70f4a749c357c3adce3684bd757c1a4b2402a8e2c907121a490448586a1116e1e8c43990431c72471291dd28716ea2dfab13c3552c4d488e9118906abc3243445b95e1245648eabdfcf2311fd5ef6a369616af7717a4ae057b987aa55ea989c7bf0f3e1e4a904cca32411400680383011dd1506ebda8d9d2aba51a49988ffb0582233ca0d557b86020834abd5209a41240046555547994647bc8f58cab1f4a323cbcc4fe791163d12800d0011fcd4146828954726255ede565851b159153b618f95f4a6274c4ca764edd80f60b047fb4da3a75a49649d557959ec65e5475c5409a8125b529d6d603271954f64858901008e54f2829d053275a54aa7e8c7bf1fa14ef65d093bd173d36966d28da31db95ed670f8e212ab936767138e292ab9366e6cd8d9d1db945b68b68906af674054bd7501ba036463abd8d7731e963d7abd7c26b1f123fda7b0c6311ec14a96a5b8d4525493b46442886d1da14deeb458ebaaa332424803951926f55eb614a9782af574964bbb54f1a6b23a7a71ace3529e15ea6418882f261d52361d883a6af47510cbd14e3d9c7a5232bd3c7ed0fb6400a947c8b70d4239f43d186ff24fa4a3c91e569d88e25a72bd2d30f221137266e491b0af47536c75b4e6f9cde5b0ab10d621192d3dee5a18f7aaf433884712925aa31323948c456d9921a1f4cb6c579f919e58aabced6a11fcd4fbe48686a127dd5ab6b9792112d5946263689188a68322b49a0579bad4e4e2abcccc471f6144ceb428e6e9c6f0ea48244e3b9c7638dc8994eed808e3bb27d8d6ef1f6144be4808539225d38e648688b70e163cec8218e38ac7f14e4b1f578fa8b65e3abcbc90f076e0c6c8c94e69921207ec1858e68a75f4ebc434561f9c4238947148de8a27744ec48350c5acce43128d4c7091151431659d8ab3153e4e9486291a8acdb0c6cb36890c9ebb09c41718f5ca71756fc9c5961ea1eb109c87a56c9ad925842bcac15d00a64532bc9c3af0752) (ReplayFast.packedGroup 6 0x5a8464b8e75296e50846eb948119fe5adc68d97d52136348c85c90ef201640b4a9b92591d9e0bf475c94a5225a0adc7de8ec72456432c93d87ab26ad3b167628e799cf249d26ebcca71c06328ab90c90102b2043419a8dd52e420cdc6eb80b5016249648a196dca0e724240fd836f121651d448283b704d63fac480811f253e5efc9328db3216606fc0e3907328ce0f441e4890d0fa65e1cba4881d103e4e0c80a847126b24eec93a8e9f25e941cea3a89051fd624044858909076e09ac0d6811f2f7e46849c0817d02fe37eca6e951f121a5e1c8398ed50756589c8c988c511ba4294a8e92531026207c38d953127ee14c495e93451fa141cea3a89051fd6240448481ad234236cc0df938112165efc859922f121a5e1c93a8ec5038e047c93281fb06de0edc135907326a63e2476d810d066e0cd2839d475120a3fac4808909035a46846d981bf2702242c0be97bf216648bc486978724ea3b1408f88732a3e09ac1db94dd20c2071c93281fb06de4a7c74f8f8926b241cc87f92b325423b4496390da9d3f24340868335106e5c8419b95310d2e3b6c2989359268a3a7a895d031215d4186482811f2262489cb85809d215d5fae480890b04d6241408f81ad2a7a0d64023952524ca36cc0e397771db649648b1938c9ff7242c1358901035a047ca92953d04560d64bbb4eaf9d5e3a7a998d22f26623aec4668ec92f663fea925c90b05ea3b6c038915f22ca49649254feb9fd6241caa297ea9fd73e34a3a89051fd605dc9d197eb2f7e5a5ca65906122561fa4a9397bf28ea3facbf5969720c244ac3f48ec31f1a532c73d890502ee4e8c1dd81bf28ce50e4a2691a5026604bc7b3903120e244344218e80aa4f222ca935061a8ea3fac7c697eb2f7e5a5ca65890502ee4e8c830946726a21fa44459526a6a351d47f597eb120a05dc9d18f8d2f7e5a5ca65906128ce42d4a4793511c854186a3a8feb1f1a5facbdf96972996547c73d890502ee4e8c1dd81bf28725134099812f1ece41c482489d9110a484448696d912125c5c29c887508e2119c318951b0d324184a4d954d268a20c498791a12e26434481887210e3e07d49824feb9f1a5facbdf9475120a2434aa287d30a7222dc43a890726f24184b8b882f10624964b4b951f268a44ac85a948f1fd6494475e847108ce5534957813129360f4496e930f2e2624243af8369041e420c9ab90ad2fc23d04238930f2f4a44143df8e2b1f0e4f6a7a0c32306994abe2389697216a3e34a65951f106220bc3e992af1e8223644068811261e1884b839712a9372364a4d57078ebe4d5a9a8c6770a92222c9a884370b1216f2a9dc7c32a754f7e17e93de9dff11f44668efe9d1f19ac8c557eba8ea5fac482817727465bcc48657ebafd61fb4485826b28ea24147c68e8f070e5c1c48393e500e22424b85902f121a21d4b84951cae0f3bac747d7eb0fda51d4482890d10ea3a3c1e897069d1f3a3c4849475120a242c48697eb04d63eb4908838506f60ea41d597172bf24964b798131201e37c27d6d475120a242474789072e16243448597eb04d65bcc1908323215a3eb482456f390ea5bca747c90d10ea14e4bdf9475120a2424a8f8f8d2fd61fb4747949124220e141bf93d1214e44dc9a296d102620c84191903123425fb4a3a89052e161b84a3a89052872071485988750a725efc8d090af2d1e537c9b190b508b211dc9158f171c764412bf6d7ed0bc24a4c85a97daada3243436896d0abf30dccafc5491921a1b44bf5949106425b42a48d4751cee433c5c58f55176e524461e8f4f296a242c4828909121a3a3c43a85391b5233ec62997bf2a3e3e34bf587ed04d63e9464891b302620f4418d934d06463e64a1c8d09198a40c46fb83b3075e42cc0e281bb23422dd45938ab3036247dc7a394852ebe2dfc8f296bd250e404cbcd8c4723da316ca4396a123f2325c73a8ee72bd2346c7708d191a1633fca408ca7194650049a28eaca367243436896d0a9231b4448697eb29220c84b685491a96a2424bf5890b04d651d4482949106463eb47cc5491921a1b44b684ead919e5e043e1847d0552442477f8e9f281a3aec92c85090a163ab4a484fad92160bd48188fad236601c41539164a96b51d448286d1121a5fac0bf94b5013e40bcb6854b5921a1b44bf594b506425b42a5ad475120a2424486817d02fe4e0436888752fd61fb4bc097bf215a5b441a48dcd296a437c33b922f25595b462b495169dcf3e94a5b8f01198a329c6fd8ee723655fae48688750fa651d448297eb02ee4e8cb8357ebaf7e3e34bf587e7118a178c486853910ea5b4446e9215095a1b642b9938f10d65f9ca1e57eba8ea2414bf583d1121a1f4c43a9706afd7242ca3a890512125e4c13597bf121a1f4c43a97eb232e4654b3f83ab119e0eccb8b9259111657eca1c81bb2a1637c42b495b29be3241c9c9890b05ea37c481a8ee52dba3b6c17e80bb22c1542e48687d310ea14e489b882f2df2547c7c68e8f27a24d14a8581c5216611dc2f0901b1bde5432a85d2451d6d5fae48688750a721f4c4859475120a5efc484951f1f1a09ac9c0817d02fe5faca3a89051216242448687d302fe05f489888cf10ea241cbc093812f7e542cabf97beaa1719dc2a4950b26615fae8988dfb2336241c90893d1214e1b447479531268a496441788312fd6)) (q (ReplayFast.packedGroup 6 0x6b408f97bf176e5db4b8e975f2a3e5af46fd80a1013e0274a738cc5205e486c6918d09121a33ec6d488732f02367c90883852f4250e45ba90b316fe4a1ca77901318a65e6c9528ca30f865004466847d223e3bfca9d96b10c6248bc2f092932d9638d487c88d9110a20448c197a49b3f41cc3f69475120a37ec04e809f121a21cc6d48cfb243634248178d23014233145db8e771fd62ca4480929f15663d1cbb981ad2eda5d7cb5e971d1212242c1358fa51922047cbdf8c5321ba404c7018ca31b3e4a94a1c96352092071c7fd88cf075e30f4ae295bf28de366cbda957f26ba40f26cfc09d013e33ec90d8d09205e348c0508cc5121609ac7d28c91120206b408f95b7032242b4a7796cf1bc6367c809970f2de2503495282c1243e5e648a88c3d2f2a3fec6e8cdd1228537eea3a8bb71cee3fac5948901253e2acc7a39773120a06b4bb6975f2d7a5c7448490730fda242c1358fa51922047cbdf92651b664684a6a81c7270205f40bf95b7070a48bc6fd94ef1ff633148098c3d188e5e648f6890d19f636a443994872f024ac46918c5318b63bfc651941b25765a84a5b8c972842375c8e591fa9dff1f0c77f52b182fe05f49584eff9dfe5004466847d1d5e3aea839d475120a41cc1e89467121a1f4cbad5073a0e651d44828feb1d8a24344568901035a5db42f194e7023e5efc7e89439216648bc9408ec1242a15fcaff5281a8ea3fac4808905023e24244858ec5013e02748398fd1250209ac1d395f9075258d4486934111ba40c40fa96e321725f748054fd1a8ea24147f58ec5121a24040d6976d20e6242c48488732a3a0284bdf94e71fa22374a8f87e7115a5cdc462809d013e4a7c0be91312afe37a4b71900b24b25cbca528e3d24f620c43d5876d26ae43ea940d7bf28ea3fac4808905035a5db483985e3023e0e3ca1c90b31d8a2434456922f29ce4a0476092150afe57fa940cfeb1202242ca3a929f120a06b4bb68ec520e60ecc08f838f2c6a0df47fd85e3287242ccbdf922f121a242446e94e7013e02743f396e32c4e22b493a88732a3e0ebc135903103ea42e48058351205a496476d82fd2e5e38f493d92810a1a48da839d475120a3b140508cc51216242404f8bb71cee3fac5948901253e2acc7a39773035a5db4baf96bd2e3a41cc684826b1f4a3244bdf8b75121a33ec5bf8da9250e53bc8098dcd07663244a3a8bb71cee3fac5948901253e2acc7a39773120a06b4bb6975f2d7a5c744858b7516fe4a1ca7790131d8a24346d48cfb2f260284662890920e634247d2811f2f7e314cbcd8dd528ea24147f58ec5121a36a48398d0919f602846628c91176e39dc5948901253e2acc7a39773035a5db4baf96bd2e3a242c5ba8b7f250e53bc8098fa518a65e6c8f6948723f25efc48488cf013a4e040be9131187a55fc6238c5b0cee4954aae8dc89bab58d48cb83ab290a37547018ca29b9b4b848ca9227270230f443987d3188e5e64bc091ed290e47e46298c5b1b9a325cb508d9b2f6a19dc9984dcd9cea52dcaf48d1b1dc234646858cff1bae52026ead1ed290e47e47a38b7f250e4a9495d8d23296e59a4af48c3d1a36311c7708c5b1a325a846858c9719fe375ca404ec5921651d448289091fd6240494f81ad2eda09ac08f97bf24ca36cc8d094d5038e4e040be817f245e44c4762838f0fce2434456951d1baa49d4b138dcd21724f1c0fa83510eea1db476d94f09bab2374bad4ec5992251d45db8e771fd62ca4480929f15663d1cbb98905035a5db4baf96bd2e3a4684adb94ef2026242c7d2817f121205f48988c3d2f3247b46238dfb198a5efc9c0811f29aa48bc6d981c724ca41cc684826b2f2624346d48ec5121a36a48398d09192251d45db8e771fd62ca4480929f15663d1cbb98905035a5db4baf96bd2e3a4684adb94ef2026242c7d2817f121205f48988c3d2f3247b46fd8cc519f6521c8fc8c472f7e4e0408f94d5245e233c92a955d18a6316c6e44ec5a3260eaca428c5323e6348c3d693c6afbb40b414597dc9b935a8464b8e751bae52dca7ed4812bd253f28f9cc5b2d42325c73a8dd723e541cea3a8905121a1f4c839946707a25d6a839d475120a0edc484836f03f63fac839890d2f0e57e44398dc91d8a241448687d3076e242c1358901035a047c0868335106e3754ac18337017202d4b78915f07560e24b1a8eda9d8b51d47f58901120a06b4bb685e32f7e3b144859475120a3fac48081ad2eda178c13597bf1f124d647ea4dc9a8ea24141db8feb120206b4bb6890d2f0e242c13597bf232a4e04762890928ea24147f5836f03f641cc48697870fa6240408f88732f4206b4485826b076e57e4bc9809d1b9246540c8975d07565c848f48cfb014233146488bb71cee2ca494f8ab31e8e5dccbb6975f2d7a5c7491d94ef20263e948308c3d2f3247b4a438c472f7e547c04f8da90a9254dc7668c5318b65a8464b8e751bae52dca40942119fe5adc68d97d52136348c8059259225a5f1491b969aaa6f5efc485826b121207eca3a8feb120224140d6976d076e047c1b79073121a1f4cbc395f92f2602746e4919503225d741d597211f124d6443997a123d233ec0508cc519222edc73b8b29253e2acc7a397732ebe5af4b8e923b29de404c7d29061187a5e648f69487188e4e0404f92e11b52539caa58c5318b6) (ReplayFast.packedGroup 6 0x51d448296e32ede1e8c9118ec71fd6240448688b7035a047c35088732d361f4c9c6921703e245b40ac93072a864fc490c97c52972027cbb697bf119e0ecc1d79197121a22dc3e9967110621a84a52969710e64e04856922f26fe3b0c40893ef1c5e43e49ba902d11b23dba8cbd439232e05440a78e0126764502a95d1932bf24b847008ec32a564fbc15b93531c5640049f088d92f513dbe7679356aedf41cca3a8feb120224140d6976d023e5efc85894d527021e8c9179222adc7242483994751fd62404482811f0f4606b4bdf9697008e5c2ca8d96e30e1a25cc13e826b2ede3d9c85790ad11b2236c760890d29ce3dbc98886a110e61f4c90387bf2a864444b3886010c06402475881611d1d5b8ea3a89052e1641cc7f58901035a047c02396e3121a22dc35088730fa6550c88893f1243208aca6c90d5206242b48b456e3a8ea2414b858feb1202011c83981ad023e42bca6c890d24b208ac45b887324324fc4aa15169829a45a2839d475120a3fac48081ad023e242c13590730db65b8c3f697d107960f241bf86d1120e242402382f52a7a44f4702835d06b2485c8a893f11b9649940c990311bc65c3cbbb8dd12f29499648582f504d624149328edb249642248b357d1adc61fb4485826b28ea24148398feb120206b408f86d10db25f4448389092e9e0e341c39525121a58d4afc953d242a0d741ac97ab2c015f46b719475120a3fac480811f12125f441908323256237dabe8cfeb1202242c8399475120a1b4467d89071212546c6628c91176e39dc594929f15663d1c0d6976d2e3a5dccbaf96bd21ba404c7d290d3187e314cae295bf23da521c4868da913925efc6918b752fa15b8e485826b28ea241483986db1fd624040d6811f2dc61b444838909008e0bd44869227227a1f4c8f988ad070654f4702835d242e5fac8a8938d2062041492c970f2f2947ce648890b04d651d448290730db65b8c1e886d1120e24248698c3f20de314c8f290131fd6240448687d31b52489c67d82f507aa331469183cb12be519c7d28e7716524a7c5598f472ee6047cbdf8bb72f2647cc8188ec1299637ec9088b7525ce5af4ae295bf23da521cbe8921d27e20414b9d8fcf24b258cc9d58f631f124bda6fdc90b04d6466c23b86772dfd47cea3a890507a23fac48090730da2241c48490d318a630fc1ea8cc51a46519c6488e7716524a7c5598f472ee62edc6d981bf2ebe5af4ae295bf23e55b8e4859475120a41cc7f58901023e1b44483890d0db22424b85922720c242bc76092152dc541ce485826b28ea24147f58901035a047c83989072a4a011c4868dfb115a1f548b28905121a1f54485890104d606b408f946707a20e0ca9e9323209945968b28397070e50e4b1a953d038e0d6476d977722c63a428b2cfeb120241cc48391652cd224228b2cdfb121a22b43ea88dd2aaa1c6c38e94569d2349649d64dfb9bf61fb44859073120e51d44828feb120209ac08f81ad1d22519c1e8837f2a7a4c8c8264e919bf641cca3a89051d22027c04e902f22c93a46a3a890b04d624147f58901023e41cc48381ad05ea011ca9292651b6642c40e3817d02fe0e14a9e83591db642248b38908a3e751d44828feb19f6324461f906f23ca404c4858fa523da521c480890d1b524a7c5598b292f7e2edc6d981bf16ea5f428b2d475120a027404f921b1a120284662890b1fd6240408f8907192230fc8378bb71cee2ca494f8ab31e8e5dcc0d6976d2ebe5af49e79013121a36a4a928fa52f7e348c8b28385075250e4b1a8b75038e2dfca4292872f32311c8f68c5323e545966919475120a242c1358feb1202047c4838bb71cee2ca494f8ab31e8e5dcc0d6976d2ebe5af44868da919f654947d28c912f7e54f41ac890922ca027404f921b1a1202846628c3f20de4f3c80995b72f324a947018ca2a2cb50e4b1a90492cf60bf40e3890b05ea3b6cbbb9165044e3a426fdd475120a242cbc98feb20e6241c486890104d6047c3e98dfb013a5b8ca3383d112be0f2cb1e83bb23362424898921d020a5cec826563da8ea24148398dfb2dc60f446919467014233144858feb1202241c4868da919f630fc8378fa5192239dc594929f15663d1cbb997bf176e5d7cb5e93cf20262dd45bf92872f3247b4a43890921a6314cbe8573b921a242c17a8901008e549413581ad023e4c8cb6a973b2d3e58f414582932b0e4e4c9ef958eadc73fac48389012dc6348cb348908adc751d44828feb120e24346d48c91187e41bc5db8e771652240494f8ab31e8e5dcc0d6976d2ebe5af49e7901312162dd45bf92872f323e948f68c4701423314135809f2f7e2424869922725c20edc6848c5323e537eea3a89051fd641cc483890d12165e4c6d48cfb187e41bc4809525023e3e946488e7716524a7c5598f472ee65efc5db92651b6606fc0e3975f290a5af49e790131bf6519c1e883d51a4633145ba8b7f250e5e648f6948718a65f467a38b7f250e311c62d96a1192e39d46eb94b72902508467f91cb2d6e5f426fdc90728ea3fac4808905121606b48d0817d20c22422be9d5e91a465f4a839d4751fd62404482811f20e637ec1c983972162027c04e890d205e2374b714dfba8ea24146fd83d120e6519c3f6975b121937ee83987ed12163e9464894751cee3fac5948901253e2acc7a39773120a))) (q (q (ReplayFast.packedGroup 6 0x4e74480547fa4365cd2851d0a328fd39d67d28e74a28b3e948f65361a6c2242abecd2bb1e025f62ae0c9070f6a1f743ef8eb72b824512862c8ff274a2acc54f8b7f26ee4312864ccff25fd5efeaee92bb2c2252dc97e95e919fe346c97f8ee0afb347d4bec52ff9a1236a497f53bd920a522c7e350579cce3adaaa3d4852a8d5b3681c883b2d9a40e27a3cf4716fe2a7c5c995a520ae4ef4bdf4f2391fe07140518f229e4b02947924e13a3ee476a878c7b508ca13fc8785695ad2a4aea70ace151c26128c86451a388e63ffa953c4a1254d59be2ea966e9ebb029c7ae5213a16653a2a4ccefb2ac94e8e59d8a9f12022ca48e49366a8d32b2c564939f0a2a51a29b6cda526d94e267e58db921a64e226fecdfd1d75512e67f96b729b2472c7ab8da928955f6668497d8a6cf5a0c9b393a2a76323fc75d93b108e653aca4c8fcca7472a7cb4192cf1eb25b04713908aadc721d47ca54d99b525082bdfd08b1eb1445e27f95f09bdb3cdc6f651ab921e1c6c8d554458faa46a2a41c907008e520a7f5cfeb121e24343ed88ad1f093f0e445890f121a1f6c45688732a6a56342bf8fa71f8617c4aaf945f0d2e243c4869445115a205488b50739dde5d7a8d4c8af0bc623148d452f9920a05cc97c54c9921e1c5446e87e729913fae7f59073121a5efcb4b91d29fd741cca3a89051fd624040d697bf29b2241cb7181772746484cbb694670f46468c48688730d4253147e79728adc7536448396e30fda41cca3a89051fd624040d697bf0f462434b0988b710e61a8493e94c527e214c473e969b24320cec6ec915128ce3e8c71795c8a2a341cca3a8feb12025b8ca6c8907121a21cc3d1927d0fda22dc3508905035a047cb0993f12d36454473e8ec7242e39ec6ec8cc51b4a486419d8d232c4a4a3c67d8e7716524a7c5598f472ee6476c5db8c3d1e9e5d7cb5e93cf2f7e418462396ef1b725f9404f809d2436314c6849546afcb2414bf29381216137667f5890128ea24140d6811f2f7e02846ec94d5270248baa6cd6e30fda41cca3a89051fd624040d6811f2f7e011ca6c81bf02ee4e8c909976d1f16519c1e583c90722539c77490070f862424829914f06ba4132a6cd475120a5b8c3f690732f7e5a5ca6c955728ce0f4476094e70f4e515c38387909d8351d47f58901120a047caab946707a206b476081531b65555ea3a8bb71cee3fac5948901253e2acc7a397732ebe5af4aab8c5320c25a9c48490d328ea2edc73b8feb1652240494f8ab31e8e5c74bb9975f2d7a241408f94d92e165b8caab912b21ba3f2c9b2809d24363424a738c531a465efc48690731cf636a466288b719f63ec46298901120a047cb85912b1a4605740ac92df121a36a46628cfb008e1fb40d6967120c657cc866883727e2328c90c92a5045608a4116938b221e3be4647814f04d6454ca1c90d5242e0e141c58de51b893ec661f8e032a8d4d96a3a8feb1202555c0a98db2a0c33fac594947512024a7c5598f47120a047c84a8153287144ae19083232255555e83994751fd62404482811f2dc62424b858e7b121a36a486994d9198a22dc67d8bb71cee2ca494f8ab31e8e5dccbaf96bd2e3a011c3f681ad2f7e470c8a893ad1a46372c350912b187e0c749e78d0918a657147e595571fd62ca4a3a8901253e2acc7a38bb7250e2dd45bf55579c06551aaf9d5f320c55366a3a89052a362422829c15d02b2057c0ad9052adc75b8c48690730db21b5cbdf969729615b8ea3a89052dc60f54bdf946720e60f4448687d30f4e53627e7ce2f1c7153668d187070e16515a760c90d0fa62404023914f06ba4132b71d4751fd624044829073023e5efcb7186d1120e5a5c36b86d9299624249498ec12e163d9c89594d9121a496445b90430a623f3c4249556adc751d448290732f7e5b8c48390610e122424a8d87a726c944ae8958904a0c351d45db8e771fd62ca4480929f15663d1c48281ad2eda5c74bb9975f2d7a5b8c61f93cf023e241c02390732f7e243467d88b7121259a4a8d970b21a6348c6628da90fa6314cae28fcb20c250e47d889731ece2dd45bf928723421f0caa38d0903f60dbc08891b12a320cd49f8814f106e580c89b51a1a8ea24147f596e3120e240448490612e163ec47b38b7512e641cc38681ad2342539c8698bb71cee2ca494f8ab31e8e5db4b8e97732ebe5af461f93cf18a657147e5890d0fa636a4b348d232a3622dc67d80472f7e59749ca8d0903f60dbc08891b1066a4fc441b9409226d3ec6a3a8feb1202241448381ad20c2434c5db8e7716524a7c5598f472eda5c74bb9975f2d7a30fc9e78c532b8a3f2c4868da92a3659a4691907319f65efc8ca83b71a122dd4b2ecc3f18a633145598f4716fe4a1c8e39546a0c3241c8699475176e39dc7f58b2912024a7c5598f47120a06b4bb6971d2ee65d7cb5e8c3f279e314cae28fcb121a1f4c6d4951b198a59a4691970b20e622dc67d8047023e5efc0be95b7215a3d9c8308c472cba53646478fb1192e49646eb93ad2c0e0564a5b940723da5204a4392b919fe472cb5b97ceadc741cc73d90732dc65dbc48688b710e64b12bb7d6e328ea3fac4808905035a41cc08f929f2f7e242448688b70d4221ccbb780a1013e5a5c3d194e729725a6c866951f24461f4caa18ec72ce24e349f89217243207c4a95890920e6) (ReplayFast.packedGroup 6 0x45dcaa7910aae6723342a4866f2e655f6667d97d912193bce5ba92e6ac735394485961708d258e43838f3b25263bca831d48b038a4a227f7c9070f5a243448591c5083e3fba97dcca31f4a4beab94d0c7120e5ca43da890308d2418c480865d254e58dc70c5063ae52240c48390630e125384bc28e152cbe4822bc2d4e120c65e144838e6b1f8a23faa70c90712065ca4bc29063121a1c24a7087b508d2592413594bb05860eec7fb9015283a23fc9f6961f0faa1a843da846910e64b5ca7996012f0241a48e69039083e548ca4f93eeaa43241c3da890d116e1a84439927f2b82548473e5389a712551a831c90520c62434bc2972912063f3c1e8812721e65bea831c9070da25e141dd89052e521ed448194a107aa39ac13c9211232a23fc48687ed093a3a9c3508fcf10e6418c73e812706764fc48785785ae525e143848903115e5552bc2d7851219386648389011c3210a443d8f96a73f2b2c564939f0a2a5a92bc2d72912065e1493796fb920e1a8445b87b508d221cc368927f210e5a64a1795c10a62177c40596fb231d5e167e789032e5222dc48387b508d253ac252849d0946128448288ff07a20c2c8f085492512049c859961928a614c479d97851d6e3e84a5d826b05864034919945f25c649fc754979f1cb25bfa937c9072e52240c7e7926f24d624041e786a1116e1ed423488730da21f4c93f908722da51d4ab895290a923ceca5d8e9d24ea418c94e8e591cc6548c314526f879e09e410f8301120e1a843da846929d6129424e878b0f0e0b7448288ff24de49c4a5d829112023e649449223119e152472c94cc9f9f241c3688fce9d531b4443986a11c724fbcb97880f28e5417635088b70f6a11a4bc2905d0a623aa4a67880a9d1b20d4b0a5729921a5ca4746906522fe241cb8c87ad12064a8c8f0812721e63fa47fa53878a9219dc9c34ff58da254d47fa8efa9d1b243448386d1121609ac8bf83bb120e240c8f097291d1a48c4482974106460c84aec88ff2e32049c87987ad0f261f1480393130f223a9cb158ecb2ed2152444592751d12118c27f863108e2198c8bc94cf05864fb4b3a50c99dc24bf48645231ac0a241a746c9072e520f444829605121945fe8bf890ca4bf497c483517f920e45fc481957128d754d42bf9214a2ff243448386d1120e240c48597292e3245fc5db946b11fe47845ba8905024e2ad41e88e8d29d65d8c95b90b304d6403467d8cc5121632445c58a9f1e6e433c7aa8c3d1e9e47dcbaf96bd279e404c6f68b7f250e5e648a294871b5234248fc84a3094248cc7d28c47120e48c49fd8ca327465efa918c4a10946241c3d688732ae2410ca5894432ec21a5c9188e6728925cbc3a287310e8e513c94d4e8d920e240cb94971922fe51ac47f91e1120a0f4409391d729ca1eb43c8946d0a924034744d46d120e1eb4481887311161f4ca9a928d2f025e7c2bf929d08c6135c77a851325261a5c7448e8d2e5e57bc46494cf2c564f2aa35c90d120e1b4448397292e3245fc482890323c2049c3d6849d1d4e0f44989946b0f261f142a4900d23c219dc43993c111161f4cbcf921908c6497427f922f0676196433195ab0bf64a4c80486972379559eab3925ca2ff51d448155d19f320a347fb53b38f5a3afc7e4902f00ae4c7ab8cd7291206241c1e79719276623fcae8890d2c0a241aae8d5d123c22432816c3cf123240b48bf56d787520ec47cc53b3921a5c64b94890327665b5c4828ea5120e4f044858271079e1f6c8f08873024e58ec6c887ad060243cc7b683bb1c22383c79a8ed31e1a40549ff955f2a6a5b9477d4f6d9eda0c8c1909121295a55d26c8cfc5120d3db60938ea5043e09c41e7948d205a49b448c917f85ca06bc8bf53b3ae32242c1389729079e240c483890d0fa6478443993b3120a049c3d68f6d1b220eec190962b295a43cc75397a12e7e55d6b0c925caca74ce4b2953b3a76655d4bdd8daea91b0ea4a465121921a1eb41dd93392c56496ab8cd7291216240cb8c91212a7e23fa92fc425251a497c8b5553f920e54fc78083cf043e09c448383070f5a029c36894752f1e1524b8282e50bc6049ca609529251258640e4890d0fb622b4439959f2b2a4364aeb96df1db6388c1af902b22493c067758900af1f4d044865121ae32240c2f186770a923d84483849d1d4e5b7e48688732dbd5ae6482866f2d7147868f08900a43324348ca967f10e6233cabf925aae335ca4485890d04e20f3c8068da91a123e9448387ad19f6240c8678a9f1e6e2e2c7aa8c91187a21ccb8c87d32f021524a9f95711116049cb028bb7243254a47a788ff156a44840538b3b1bda1b44b0c953527f62dd4bb997910afe2ca47a393a32d7a5e3c62397992bba4f3c65192bb2c22404c64b91eb194e47d478091f92bd2346c77092ff19fe40448df8f0f094238cc34b97c918a65cbc5659369106a5562787c88b1206241c48688730fa65e048678b8b187a2a7c946979f1c4a118c84595f11e1e3954b738da12cd65bfc7c49692a43309c41e7900d1116152448688730f5a4f0433b849d1d4e5e7c92e8f610bf217ec94986972a855e7e48687d324ea5e7c80e5719920e243448189010cba5c6285acefb2a6944be4838901085219748978e6721693f2622e8fc8ae53243448387d32eb53f3e3e9906a9f773aec2318fbaa73b)) (q (ReplayFast.packedGroup 6 0x3d3c8fb975f2d7a4f3c8678b8b19f653943d6884710b6214c46c88db1f665e04648901323d653ac95b92891bda5c442a48b7f253a5e7c9438e2508c6311cbcc908b2c6e3bd495d9655252647d4aee869723f25844b978c971d564becaf895e90f1a346c66290c8a9d75ca446d88d910a62164423890d120e1eb4a33890329d60294051925f205e59fc93a846321b258dcaf892931d561a5c89655c3921a241c481972928ce5704bde8905024e49048eb963904d653943d6849d1d4e49742a4979f909e5e7a8f8c1c723e14906483890d12064904ae188ff0f86127475395c1120a5ca4a3397bd04d6531c1dd97692096243447f972524ea4ec44c59272a98f240c9208e0311fd5ef618d900d2e865ef2920c90d1206241c47f849d1d4e1eb448295c1024e5ca4a33884710b62164429884f11b2236c920826b201a531ca1596d727d60eec19d904b27ba49d423184ff24ba56ac99b94e50cb24fc4aed910b226e4f8c8a781c32012242476787bf284e5ecc7ff542b987a2a7c79b89070f5a23fc24e89031d4e5704b948859121a4904135884f10b6519c80694c716523d44bb991db1de6477c5db96bd279e2acc9d291c1108e214cbc0942b1b5234247d297e3198a328c67d8905024e2e2c9439067188e3244b778db92f3247ac95d9487296e47e4af48d1b1dc24bfc67f92fd2bd657745ba8f58afc75704b94946704f24034481890711fe1274753877f2fc5531e486972928ce240c483865d298e396cb1f8e732f3d531e48384290cba531c7dd4e39a4365d0aa62c907121a21cc3d694c50d42107c71c5067921a1f4c48388732e52519c48187b5116e49fca1b961320ce17e48bb55c19206570448387ad120219742148fc9225e2432ae0d5c11f7e5b24b9489c9120e1eb448294671206243443987d3280240ccbc090f3251a5c94a8b8ebb0aee15fcbd155c19f7e5b24ae089072a9e1eb4482972928ce240cb9a831f063a1fb4aec890d11fe21ccafb849d0f863a9ca36949d20665e04bd092752ace594a7dfd6c92b825ca4aa789c9120e1eb46628c531212348c482946712063efcba0826b24220eac1d487ed121a33ec5ba8873264e2edc61e8a9f1e6e5704b64972928ce3efc5ba8e131e9e47dc483890d10e62414ba087ed04d63e941dd8ca32a9e27243d68cc518a6242448195a720ba23fc55990c519224e9424e8ea721865af49e7901324063efc90893a129ca5b82901d7812de650ac59493992b4a311cbcc8c5b24065ada993cd091b5240ccbc097a121e6422c946927528564c9c9f391d71e1a5394a7c861921b14c9e48184632e52519cb1d8bb7187a2a7c79b8e131e9e47dc482890711fe2acc862925d264e430ca728b292d7a442c9cc93cf2b8a070cad293889eab55fc80e56c99206241c48696c928b6418a981d3032c7d5b26482954f2d92241c48688730fa640cc7d98c9112065e046d48d0919f62edc61e8b8b153e3cdc8678f551e9e57046628c531a465ca4a338ca31f4a3694ae0826b1f4a328c482954f2d92241c48688730fa640cc7d98c911b52342467d8bb7187a2e2c54f8f371206433c7aa8f4f2e52236c46c8cc518a6242469194672c6a490c0e291d72d9e06bc5ba91f72ebe5af49e795c520264a94adf947128de5214b3d8e369b4b2cec6f696f32ee62ca4baf91c92d7a4f3cae29013254a5e64adf92871b4a59acb425243921a36a467d8c3d17162a7c79b90cf1eaa3d3c691890711fe2acc9d2849d26ee5dccbaf96bd279e571480992a52f3256fc94392432e4e47027d9c90d0fa6241c439972911b623644e487ad28ce240ca62916d0d4222dc93f96132ce2107c7bb94ab0a6238e4a5e93f91f661274250976311fe49dc40a8f06ad93243448189072d92516cab892d4a0c755c496a55218dfe5482b64cbb7187a2e2c54f8f371206433c7aa8f4f2b82553cb94946716ea47dcbaf96bd279e24344e48cc518a624244828ca31f4a0edcba1826b27ba0c7c6d383a920ba3244b648c911ed22edc54f8f3723ee5d7cb5e95c51716433c7aa8f4f279e241408f96352bf252147e595bf2d6e5a8462d8c47250e418c86256c9a0262cec6f68b7f250e311cbcc8c5b2d6e5a84b648da51b3a5774b35968323925bcc59456b7a57652dc67d91eb290e243497e8cff2d6e5364ac48f42a0bb07ec483890d10e61eb4a6286a1051e107c71c9005a83e0adc47f900720095706b9489c91fde240a920c9032e52272448588db11b2241c3d68873298a45b4b0b9241083e1e0cae0905caa9f241caa7890323c22432aa7c90d1206241cb9487852c2e09c443987ad0f1a1e2494689052a9e1f4c81988db11b2519cbbe80a72c32536c812577d9206241cb9487852c2e09c443987ad0f1a1e24946877f2a9e519cbf154db8a92222c3e988732f3e118ca6d95f11df63aacbbe572796525c9ca1853f98fa611a445b9671297a50dc3af94ceafc7222ca948549265a5e7aab9ce6f21d655cc59497e2aa9f2434b949467282a0c7c4828f69295a4a2485987ed12062424aa783b703f60c0448388730f5a1e243c6928d0efe1e141388da7293a55c49fc95b928b64b5643992e50afe4092adcd5b92bc64b54b8253f9920e21cc47f932d278258c49fc8e2d2961553e48387852c2d5ca6b948908a763387c71393b0a8cb11d43189464a2ef13fc231922f2166) (q (ReplayFast.packedGroup 6 0x242c45b87072c5d4e7e5ba8a9f16523d445bf8901273e240aa01d0ad1d7a58329b0c90b0f4e45d49b09402aec75d8c8eb94e51f731e9c481846928a642748a48fb8a083578c82cd60b295d3c66480890b10ea22dc78c4faf969a2d3c7d79058ae571974b954f19921611a478c90411ef14be6482945925f2558a9ecc9010cba4f62b54c1fb2d523d8caa48eb8a4d310749345377a6ee37b2b46c20f2d195c6e052971aae57170c211972aa7b315cc9ec5729ae522422788c4631e2136ae5c58a9f1eb22b2c56497b721164a0c6d588bf1fcd55ce54f8f5116fe2acc7a49572ae53240ca3a97289e4b3c9447f5729ae5224147a692fd02ee243c3f38f909e9b3d3497e952112053d3648197291e9a4bf49c094c5120e4604368888b08d21ed448688b70d4221cca5e92350fa649fcadd916d247a1d7c94190090cb24642941c549119219e494154c5a5fa240c48386d129893d367a6890325fa5f0448386d1076e07ec3da8fef298a43041359004af833d341db81fb12064bf413c8301056e430648386d1121a3fbca6282c329793d367a692fca0a3414486086690b7138a6214865d10f615a4714518191b246027a6cf4d1219548648386d128b6548297ec90325fa5ca4be08197270215ec8bd57c1a5fa5ca4482895f2f82240c8718906a5fb4bf4a3a8902a5fb4bf4486890328b65f048318906a5fb243497e8cc51cf22ad4be08907120a5ca48d58c91176e30f454f8f3716ea384c7a7890302ee47dcbaf96bd279e404c8678b8b1a465944b798b292b6e311cbcc91452bd657747ac946926be5a8297ec90d25fa2414b9491ab1cf22ad4be0890712161eb46488bb7187a2a7c79b8b751c263d3c481817723ee5d7cb5e93cf2026328c7d291eb1716348c43996512fb2241cb2880a725321b44185826b02fa05fc9c083b703f656e4784937d23363af402b931f202a3b64733878d0f0a4a2c9a557d9ade61f4c81295b7188e5e645948903219e30f44838a9f2fb25e046538c972bd657749d18f590b425a2c8454e79920e24148d593c11cf14bf648291ab11fe241c9e08e78a28b242c88991451922325c97d8f3319464bf467d944b121946ae48197c121c6241abe0c9032f825ca448293810af645eabe0c90d2f82240cb9491ab02fe241ca2d8e47205e3af4a0094b09c8f46acb94817702fa05fc87797c1121a391c481945b120e242c43989070f5a55c49068ebd00ae029498f9056a41b3d9475a8ec3241a3f24a584e479206516cb949381120e23fc23e86772dd6391c36893c12ae240e482197609f93496484357c1920e1eb4481890d2f822404214865d1f9244babe0c90b23565ca40bb8549024e2434135890712be1eb40be817f21de240c9c086d110e61f4cab8888b2f825e049b58e7911fe477c190902f2916015c98f8e67296253ec9d9928d29ca4a74b80922d08de54ba8efd1ab12165ca40bf817d120e243443997c11cf22ad447f8fa51946324461e8a9f1e6e2dd4709890302ee47dcbaf91df28ea2edcb5e93cf202647ac67d895f0f5a523cadb9799222647d46d4936b1a1247e462395c1024e433c8778b8b2f2640b41b4836706be4e8caee9611192e4becaf48d1b1dc24bfc67f92fd198a5c1405382e505be4b4448c502d921646acae097932e5205fc0be8907121a21ccbe08e7911fe0c2c55a8fa51946324461e8a9f1e6e2dd4709890302ee47dcbaf91df28ea2edcb5e93cf202647ac67d895f0f5a523cadb9799222647d46d4936b1a1247e46238b29024e433c8778b8b069a0d541a8902d06a20d546848bb719f624346518c91121647c498c8f592bba584464b92fb2bd2346c77092ff19fe4bf46629705014e0b7ca5f8fa8a05b4e8caee9611192e4becaf48d1b1dc24bfc67f92fd198a5c1405382df25a240b4b3d81c921ed39e64818907121a21cc3e997812e5205dc9c0849d1d4e19dc94e922f245a48ac23b972f0d2e4d2a9b5d72902ee240ca3a95c1024e2434135817d02fe43bc4af831b076e0d8c0fd936b2f2e5e1c1a88e7911fe507c874978905164b4405296289cf3240cb949381120e12747538e78a91f240c48384290cba42147e4948eab832434b94817d02fe240c48388732f8242d6ab89214af833af4be09086a227328c7d292baa35746ac48655d7a16606f476d95d6a357240cb949381121e22b43ea890711ba46ac889871d21694e1e3f6974aaca31f6cb284e6f886a4d6a7d3ca9f11fe2acc9d28f58a3330d9c8cc5729ae52240a842c90710fe1a5c842531788d24c5a9cfca9f273d438e48788dd2142231487187e70aee3e9cac9539faae64e7c7374f458a9223147a293872039594646e975aae53241cb94890f11ba3f0a985c49d26165d8a87ec90f115a43f29fed3fd1d7149069e094b0a70f178c9c35729ae522394920552fa456407441388cf2a5d4fe699c93f8a483490446e9728adeb0edc03e96f4a5234a448599650a22f118c88b4e7da4f639f2920d2411206241cae09729121a216c9ce5241ab824904482972928ce241c481890d2b864ea405280a3205e5d0448591ad2c2d570e4838903121a570cae0972910a6241409394672482475ca7297bd29d61524b049289119a1d2ca6655c3ab862ad4486890712065ca4a3395c12f7a36a46848905024e49048eb96391f4a09ac6518bb7187a2a7c79b8b751c26) (ReplayFast.packedGroup 6 0x44a48a494cf2ed6593ab4cd69928ad55f690d957c9f0b39ec48553d592164f5448788af0fce3e12bbfd77f0b614f56445890b0a924f542b4865d1f1a12743d396972a3e526c84e9317299649a47368f3b1d6e56cc980858920725b34b4453d5a7aa19dc482964d2cca1784778564d9216593448296970e0e3bec3d3849d11162434a588dbb086e1de4927890d116e1f4c48086770a92222c23495fd0b6216f475d95e102c2047c7b5932327e639448a355818a025602b26d64d2c622414b32ce251c422404445890b08d224343e988b72c5e5a2caf08efb296259949918437249a559408f93f29ca3576c7b9564d921a547c48587a7093a58c433b8549111611a43e988b72c5e59348138e991df6236481c97312bfa42747288ebaac9b58c448584690fa622dcb2695712962515c74c8e31239957f62808435266e39042de53d5a7aa519c48283d5121624343e994e326694f569ea849d2bfa2404b8f890b0dfe471c48281771cd61e9c3e1890d12161f4c45b97252a0e37f4b22903908f24402be9c90d19f636a4be956459216471c4458469120a40e47bc84d7266e10d4b2294e5082e39048598e3f2742442c055858128b216dc7618fb6abfb57f4b79890ca7ab5bcc48655fd9212242c3d38901093a5c7c4828177111611a448687d32bfa07049d48f29263a4f542a494592216539484e9149247e1414af09623203957f6afe890d2c5e242c67d97291212434c6628ff1153e3cdc5948f512ee6476c651971f1a124e944458c8f176e2acc7a491c12d7a4774a50870b1df643e461f93cf273e5e64809948729b259dc62992f0a9432ca454f8f371ea25dcc9d28ab32382476c5db96bd23ba3d244868da919f633146479617187e314c86e95c52b7e404ca4391f923963d5c870956f2bd252dc8ec8ca72cee4e7c97855fd920212747f883bb2e3e24140bb888b121611a4b9482792bfa39aca50890d2422242410683010f4e58bcaa896171e4e3a648b890bf093a24140bb888b0a0210d48a4933729ca576c72091a905ae24140bb95fd2e5255b4b19932306b20d6c819963b2216070c70e8df5223942fe85f84ff24ba46e472987670cb23ffc3e2877d0efe4ebaaa8c7810e161e14a2b50bf921a222c75d95e1245614fc9918827217e55449f64ff19cf6242a8d4d0210b0246a2b8fc49d2e3d46a64828e3f251206fc2da571fae3e242c8d4846912023fc448591c71cd60ee44828177111657f47b4941529420c7c4869211295a38fcb2286ff0f4e541caf694172a821cfc39e976b8a7e20b27f8d1a9121622bc3f38ff111ba5dac2f69642a35312748d496f3121946a6594890502ee46a47b48901232a09fca2c890b2e522424705946d121a22dc3d38f27270a07eca9c95191f8e3e74b0b87d31b5233ec66283b9274a11a46478b75277655cc6d893471c7e5864422967322925782ab9cca318a65ca48698a9f1e6e3d44bb991db176e30fc7a791e525ce5af4ae295bf2026521c4828ab32ae64bc4b3b8ca723b252dca1091cb1eae4384ab78e0729024f1465992ed212246fc15293e928ba3cc459d8113037e36fcb9e8dc6a7775ca48d489011212382c486890b0fa6538c99a571fade624327e3c0d31f8d371e6e38188a32b5ca48d489011212382c482817722320ee48ca971f13922434b17890b116e1f4c7b4888b27761c2c77d9347086e52c29ddd5a912161e9c0fd83b9120a05dc23497291d321e5c80393bb2a3256f46de90151f3a516471f92f9220a5864738571f921a1f4c48594e3266b55c4ae35347921a5cc481288db11b2242c3d3890108d24d1c9d094e5213a48fc8a493352e3e1a7c3fe91feae3f242c8ba94ab2e3d4d1e44595009c17241470581fb02ee3da41dc8279282a5284106934706020c7c6ff8f21295a049488d963b23fa54128d4c8dd12161f9c8d44e0b86da070c70551fd92120d8412c91249c7f42cc3399288ab2f0f5416c80ad0156486c8ca4f03920221d42b48f02ac373e94b0d5129916644a2979cf3325e553b6a2c94ec9dc7346477156fd921a240cab886772d2e4d4c161828f2dfa3af4a588f3b0d32565a9a9c7a726a658b471f9538afa747e4be952f3a5e647f48e58fd921c236a4ab756bba026521c6539607296e5aecaf49421203255bcbeb579784d65e5aa6ccca72c0e52dcaf494d923963d5c87094d12add554eb3395531ef53b8e68e8ee2a033346c80c556f9a3655bab77cc492ddd472e69191caa027404c8f74fcb9f9647aab0dd61b23d947068e090c2ad0b5a1486156a1ad423262b99c5dd2e6551fea3f890ea25725f48954e0987963822894c8d922513e6e7cd8904ad1b0f44b464f119e22240aa94c66f2a513d761ea8f5ca7bb4f744874ed791b63b5aa4dc87929355e4ebc9890e9b27364c9124eb5ac323ee2704c1c91c114d3e484960b287e4d3caf1941f061607eca2c8eb505820aec15f94ed1ec63ae4a138051008a45348a080f321ad3b5e4478ed69b4f09acba18da7063e486ca12828d2de944a63d8887122515cb6ab8945b23a61f0c33b849d08fa5cb4a3084371bce4f0a7cdc1a91f35428ea2e8d0b214633faa3cc6d70db219bc2529478ac9b242c45b964ca72f242cb1791d3272e52c2b5cd46707a25ae26cbc17f02fa365a77bc41708663bda6cbceb51b2e52ba6fecdfd12155a3618d968cac5f))))) (q (q (q (ReplayFast.packedGroup 6 0x433c1568b75273e3c3497894f92cea5e7445f861d105e444c5c5964123ea4d9c84e940f2bba3244b1092fa9eab3d5447f86770a92222c9ea8a9f1e6e2acc9d293772ee63bcc8ed8bb72d7a477486e8c5316523d24486972921a63e94651951f093a4e7cb538fcb265a1efcba5863109fe4ccc2d685a7204a57947fc574ba00e222c6848c53121a1f4c67d93d52e963c346e19241200e1f4cb94877b0efe1df4b6d963128ae3b24b51532d91fe19dc6848c5319f65ca4869951f093a4f54996974d24833314a43940f296e444cadf979d19224bc4a1b8c3ead8f511c48687d312124f5413588ff11161524b638f5511fe19dc4458b3b1a124f5454f8f3715664e949bb97731de6476c5db96bd23ba43746298b291e9224343e98cfb2e52434c7d28ca3093a2dd49cf96a71f96490448696c711fe19dc2a4888b0fa6547c24e93d52e9a1efc3bd877f0ee21df4b1896b510d23bec438886d1ff2386c95e8eb30cb2140c92e919d231549066629487281e52dc88995bf2f3a3244b3e92f12d2e3cc461f9241169e5dec9b890f89eab233c1dd8f54ae9b0c04b94820d11fe19dc2a4888b121a1f4c996974d24563c346e1937d202a3ffc7e685030a0a3e747fc8f9f2e5e3d8c74d9308ad8f23fc33b854911161f4ca8f849d0a0210d481d935b0b661efc8e98e410b9e4cdc7fc876f10d13c9e9ea826b153e3cdc55988ff274a4ddcbb994471de6476c5db96bd23ba43746298b2919f65ca448490d31f4a328c8678905287e07ec1db8b7527325694b538fcb1e4e4f5413583b727213c9e7938cc5290e5b1c6628bb727aa2a7c79b8ab311fe4e949bb97731de65af4b53890d0fa636a467d8fa519461274482888b0cee5bf464895bf222652dca1091cb1f0a4384ab78e072902329cb3b92f1187e21ccbc090f90b4216b4b458e98ad8f33145db93d5153e3cdc55988ff274a4ddcbb98ef32d7a433c4828b7527325694b53890d0fa636a467d8fa51946127459d888b0cee5bf464895bf222652dca1091cb1f0a4384ab78e072902329cb3b967d25e23cc461f8b4d169e21ccbc090f90b3a4cccb234e99a6663aea793c3b7287e55ecada817d2b2d4e4647f849d0cee40ec9c89580a88f2434850c8dd214242d2b0bd4211c0e585a789d1171d7541de48685e3115a41dca1e50ab91fe42ac21b94b0a60715a49815699a3f252dcb4c5159a96e503abb6d76d027a04fc8ac57d3a90e5f4ab70c7ad1d4e5b82a07c90d19f636a4a109699abd2585e8e5956f21c23e167ab88e71fb15dae46e87e70e361c743c09456a34723fc27f91a2a13f427cb10542f91ce0f54a1752f3921a1f4caf0560dac5e5832be9d2bb296e5f4aa67d4cf2e5d4f569ea96f312195e364668549270242ccb88978ca7ab2434b17957129f6152448588b70fa61e9c445846927aa233476b95ed0e9a1d4439e882d25e65daa9eac90927aa23fc185962f2ae253ec8678549121622dc3e989051f0a243c3d389012e52434c54f8f3716523d44bb98ab5111611a46478bb71946585ca3383d512be5d24a719699198a30fca5892931e76503c36d8ebf1e26511c7938e9918a65b1c73f90591a123d1c30b861d1e5e1fec8c74f4797165e44b5e95c52b7e3d1ab0bcca32c5e55c4a7d90cf0a92242c45b87d312025ca448293d511fe2424b0590d31f0a243c54f8f3716523d44bb991db156a222c6478bb72c2e1c3438595511df636ec66290f92e62236446d8c3f1e9e55f49c0922102fa05fc7a58f5f212a42b483a93cf2f322dd467d9013290e36acb948f930616242c45b8469076e364c9e4941f24b240548ba954b0eca1d84b208fb89b5734246d597d32bba52dc84f967923b155f654f8f3716523d44bb991db176e222cb17890b2c2e1c2c77d90f9187e3d3c6dd877911b623643e9972912025ce4b989551198a3e143868ca32ae253ec2a488b7120a4f5447f89090f4e582c8698469191e314c8f2957d1a125764bc88cfb2d7a5714adf9013290e5f4ca5b92bb196632d48288765038a047cbb152f3905e59027a3ca9f1e6e3d44bb991db187e3d3c62991e520262dd483a8f4721164bc47ac96772bba329ca2e91d9237e52dc9e292f2a0b30c2c1db8d9320b253b4b5455d9921e24140e0931d27ce4facaec8f2928b23c346e596751d5656aaabec90f2bc655f2b0bcca32c5e55c4a7d890b116e24149ea88ff1f0a243c48487a712025ca4b0590d3153e3cdc5948f512ee6476c55a8469191e2edcb0b8f27187e3d3c8b98cc518a647947358f4b1ebe42546cb979925e2342467d90132cee521ca6c4e6b953e3cdc5948f512ee6476c5db8f4f2e52434c8f289051216243c3d38e99204e328c4808c8f16ea3ee497394e52d7a475cae2811f024656fc59d901319f64724a43939f25e259dc65391d9296e5f4c8208d08abb34c74aec5173953e3cdc5948f512ee6476c5db9617187e3d3c7c2890f121622dc48293d511fe24243d38f2722e611a474c9447204e328cb17957129f6433c48097292c16434c55a8c8f1cd608345c597912d7a4f3c62996872b8a59acadf90132a524e0484a8d97215a41d49788b751a1207d48458cfb2cee54b46538b3b23b2473c8fa95b12fa554a648280a7116e54a475a9729041a0c2c2a487d31116160481994e90fea3c6ca319122aed7242c45b84692bda1d3437f87d31116) (ReplayFast.packedGroup 6 0x4b8485683672b2a475cbe391a6a7af4f5c74352fba3f259dc8898ca725f653f29b7d0b526de385ca4c561d9206242c23487a72c5e2404b948df312125ae4482888b024e1524ab894fb2c3a0c841918ddf11fe582ca45902f1d7e52c4a018f72ac3b242c4818e7b2ae222dc23487a72c5e24046f98905024e5ca4484820f2d720d5c1a696bf0e161c34b0e8f3b27d6526491a88fe9ee724148eb8fab1ee642cc715950e9bbf5a5ca4c94b0a46b240c48588b708d24e0491a89052c5e55c4a7d87a71be6443cb5f92590e163ceca018efb1bbe3bdc9b091a6a05338348145553aaa63832a1ec53910ea15a4b95943c9be737cc48151e38f4e1bfca9c4f5da2665b0aa4cc88b29313f2e6518fa51212434c7e553d599f6585a6f9d4751be55f4ebcc97cb99f65f2cbe94f798fa6242c45b960f1ef13c9e482817f01463eaaab2d4b72c2d37ce6f9890d2aca3b5c2a4888b2992516c79393d5120a5ca43e993412ae2474c4848f5d28ae239c46c91e32c1252a4ad6874329f63bec41788311d565d1c8129009257a59048c54df392025bcc486518b8fee1fcc334918b20b6173c6f951e3ac16478ca1f8e391b4e3654a4554578fa62334a719457209a572c35887f52b313c960e08f24aacb2434b79956521fa2432ab2d5651e4e433c9ea8bb7120a2424bb995a52b6e2dd4b9489012c160c2c1358a9f16523d4455a9399252a2b2c56497b72d5e2e2c28a8081077656a49f396811e1a3684899888b23922cec08f8f23209e041490e93871219456667d8fa519463f2c8ac5773976e2a7c79b8b291ea25dcc5ba91d525ce5af4a779729120a4f5479389091eba331486990ab04d62404ab28ab51f4a328c867890d19f61f4c6298e092d4e34247e59487281e52dc88995bf2f3a3244b3e92f1116e577461f88732f024b648458f592eb62e2c47383bb283a0a3c9945159a90e5e748ac50aba1422432ab2d5652de62432ab2c901120a559408f9729121a43f49ea8f2712123d746628e091a12434c54f8f3716523d44bb990ab11ba239c77991db176e5af48ee90dd18a623644e487d319f612747d28ca311165ce442285a1299e5a2c6489037290e503ca5b91132b7e5e6cae29095187e475c753978129ca3c4ab9cc90d21fa42ac47389011e4e24145ba972927aa24247ae8cc51c123424869826b153e3cdc5948f512ee6237477991db176e5af48ee90dd18a623643e98cfb2a3e12747d28ca3219e5ce487c8c3f2b8a3f2ca43940f296e444cadf979d19224bc423487a72b4a4254aec959797164a52ab2d729121a43f448293d51e4e24247ae8cc51202382468490d3153e3cdc5948f512ee642ac46e88e71de6476c5db96bd23ba437462988d913921f4c67d849d1f4a328c8678b3b2ae24724ab28581108a533c6489037290e503ca5b91132b7e5e6cae295a5212a30fcacb91d72f025964a729116aacb222c6628cfb121a12747d28ca32a02559487c84ed187e57147e59487281e52dc88995bf19221e9cba854cf8afe2434ab887d32a3e127423487a72d2e3cec77d87970d321efca675159a2264562855c90d21fa24049ea8f27176e2414b9490ab266a3244b7f890918a638246848b292e523d7466290d3121a1f4c67d8a9f1e6e3d44bb991db1f4a328c8358c3f1e9e479481b9487281e52dc88995bf2b8a5af45ba92e69c130edc70456ffa66a3244855972927aa241448690fd19f62a7c79b8b291ea25dcc8ed8fa519463c9c5db86d1187e24246298f4f21a63d748f28cc5206e521cb7f8e691a12503ca5b91132b7e571477996bcadff5ca448690fd120a4f5479389091eba331467d8fa51946240499a8c9118a6434c54f8f3716523d44bb991db176e1b4461f8f4f23ca40dca43830b215609ac59d867723a6472423b96ff248e3824684940f296e444cadf95c52d7a5e44b4280811bd53826484952504d6478c704934ea66b243487e8f2727aa2414b9489091eba4cd2855d0a11219565e5ba91329e632ca447f93a515662edc54f8b751e613c9e793890d2b2e23643e988ff08fa1f0ca2d88cd2a3e127485596eb23461ac478b9598ab2f3c9c48693d5120a4d043e988ff08fa532424e972911162424b8a86772dfe5cb49b995972f713c9e79390fd12193c9e48696f31e4e33ec48296ad07aa33149ea8fa519462a7c79b8ab311fe4e949bb977323b6433c5db8b2923825af48ee890918a643748e5890d120a5ab41ea88e7266a23fa8e5cc91206e521c8e595a516ea4e628e5d72921a623fc9d28ab3153e3cdc9bb977316524704b5e890d0fa636a467d83d5198a239c7d28ca32f36444ca5b942123963e14870956f1c0e5204653967725e25d6c61f53358fa6538c99a4f27a1422432b56c90d2d5a2434b798f26ad5b5bcc4804ff3921a14e432e849d1c42388c21185011fe6136c3d0920b1dbe5ab4417883120124d5c95e8db51d053c9e79396c727aa09ac54f8f37156623fc9d293772ee6511c77991db176e5af48ee90dd18a624343e997291212434c44585491eaa23fc33b8549176e4f5454f8f3715664e949bb97731de65af44868fa51946547c24e8ea70a0240ecac08c3f200e1efcae28fcb2cea233c797882f106259048949009257a5672b3acbb727aa2a7c79b8ab311fe4e949bb97731de65af4ae29015111634245948f49121a1f4c67d951f093a)) (q (ReplayFast.packedGroup 6 0x5db481c920b266e4974a61530b9bc2243282dd3551206243429c865d1be65ae4a3a890502620f4448587a708d2424c45b938120b64c2ca3e91491cc25b629aad72912025ae46f9890328ea24149aa83d12e3659a44845355a6aa3e944868da919f6240cb5c9475176e2a7c79b8b7523ee2ca47a891d525ce5af4bbf83bb219e2e2c94a95a529de0edc68488cf1be65ca4480890502620f4465188ff1f4e1274aee96ef1f96242486996690fa60c84191838d071656d4662948723f2314cb3e979d222652dcaf490191eae4384a208d1925d6520465396772d423244a2e88b72c263a9cb7094370bf24a429aacdf32e522404b5c890328ea24141e893552e3659a44845355921a240cb5c94751be62414098935511fd5dfe6f9972912020d5cb5c890328ea241409883d1121259a4486832106465c6c47f977f093a4bbc0bb817f215a558c01f818b2ea65bb49e9914f2f5e3e249f88f2d02c24054084968b1e7242646e08f2b28323b1c7b88ebb0cee5602977cdf32e52240448196b928ea24141e889092cd20c8c190971b2efe56d46628bb7153e3cdc5ba91f716523d448ea92e72d7a4bbc7a491332d8653bca928fa504d623fc24e890d1b525a3468487ed19f657e41b4820f21a60d5c0988ca32c6a58ac89f8c91206e521c8fc8fd720920ea49c98c531df25e6c7ce9113296e57a480c8f5721c2510468c92eb2902329cb3b92f1187e21ccbd08ea72f023aec33b93329faf243448188ff093a222c7eb513f893a2434b948df3041e1e9c2348e7b20920ea414a8291272644fc11d887324f2576ca7f95e0ae3737cc1918321120a0f44b94971b2da55dfe6f989032d7251d4482890d026223fc9aac88b12165a5c45b84692c5e37ccb94890106ae1524ab88efb0cee4d54a5895db1c565dfc9f956b9920637ccb5c890d2c3a240c2a4865d2ed24e047889205119e0edc3e99198a40b240cb0e865d2ed24e047888de1121609ac9029211115a5cac8c952059206587432e97691bc2242c29c92052e52514c22e89091dbe1fb49199227257d3b7e481961d2ed2197429c8909240a05f40bf8df32e523b7c190902f2f163a54a45960b27ba480276fd61d120648146f0890b2ed25ca432e93811e2214e491390ad10ea44dc74a922b2c163b7ab95c7ed0a9237cc2b4888b10ea5cac915966d2ab641ecb974edf88463ed2bb4c9032ed2587490285491be63b7c46783b7285a59fc3f6832106465074a45890906165ca46f9820f0fda15242b4888b28ea53e41a0834b1e1a448c9098faaa83b240c47f957f233150b676f87d32c3a240c1db88cf0cba14e4a2984630a9246662b4888b10ea5cac80e4edf920658746f0890b04d614e4902865d1be65ca4b1594531dbe4664a168909041e5074481865d0a723784485826b2c56514c231943ca83b53d4b05813900ae4f74a1a5199ac3a3784485826b120658ac8cc89030cba14e4a2984632879466680187ed1d294f76aed88751f695da6b0e8de1121609ac4818539240a19746f99729077605dcbb4962b28a63b7c48493dd120658746f0890b0cba14e413583bb240a05dcb15945308c650f29eed32927d64f741d4832106463a54185919901020704a0e942d2916413c15d828905164efc0d3960b00ae47840748ddd20693a56481865d0a72514c23188ff0cee408e2b4888b2df23c729dec32106460d2c9de561d920651d448689012e5237cc484820f12065ae4482888b024e58741db83b3075e0eec467854920463cbc7868e951ee654948aa88ff061659ec19083230682522c968939322493dce4819571119e152479789012e5237cc10796b9120a222c0938357121658bc3d384691bbe53ec47f960b1ee6240cab8962f29f6242c45b84690f4e20bc3e989011be6049cb5c8df92d7e49643858f3b22ea3bec7dc8ef70cb2198cad7922b250643927b9c34d06420c8c1c5902f29163afc7b9960cacf72414b94960b061654946f9812707660ebc1078357244e0d3493690ad23ae06a4b3d91e71db6544c17691610192033c7d55155906a3a54a8f849d0cee55fc81c922b086a455472085cf24ae4cdab0ec90d120651d4b0e4fd791fe19dc7eb8f451e1a40ecac0900722b55876b0e826b120a24246f989032d722404b9494dd1bda0c2cb0597c7064240bc856942d2d5601f4aca95d09bdb240cab8961d1f4a2404b9489091be62414b468d09153e3cdc5ba91f71bda4b9c5db96bd23aa36a48698549219e5ae459d8b292392328c47f8ab32a3e127433b939f18a64374b538fcb26de33ec8cd832106460d04ada8cc5290e47e47cc938102ee42b47b08b8b1d7a5b04aee967d2f3a444ca5b95e920323d5c87094411a324baca408ca72cee5a84648945d0f4e3cec8c093f89f3333146f996b911fe4dbc67d8c530cee127413594dd1f4a2404b9489052d1a34246d4820f21a62cec651962b1f323cc433b849d2ae25a5c6ef828f29961c1ca398f0d26a53cc6648979b222652dcaf490191eae4384a208d1925d65204653967725e259f461f8f310f5a21cc99c97811b4249d49eb966aa33737cc67d8fa504d62404b94968d1a12049c6d4820f21a60d5c5948ca3244e0d3480193eb23364b840be8b8b1d7a56d47d397ad198a577464894872cfa5e6c97d57c7920a5ca4b05826b29ba54946f98127041e0d5c913834d24da) (q (ReplayFast.packedGroup 6 0x1f0ca3388dd121e05dc7658feb109e15a446d88d911ca14e49a285452b5a5dc44178831246e40247ed930f203e45ba9a2c4730f864914a009345216e3adc3cf8ebf121e05dc1dd93292e8209aca7a921106964ef404f95311d2e3ac488450b7a48a510c9e64f1d9e3a374c85981272871407e487817710fe0eec84b93292e8209aca7a90a70696027c36e94df202d598648696f3120e598448688e5203e23fca3386d12ae242dc7b080970ad221fc29c8e271e2a3aecb888dd2a03f243448386d12ae242dcb30901ea16f241c43f890b116e1e8c35090b69ec32434b798f6111fe025cb3088dd121e15a44728907121a21fc29c94670a92515478a9297210a243294bd297120e3fac2b4884f11ba243c4868f6111fe025c47294671e7a3aec72b91e0a52f4a5c94996b32e2243d2b59c90f04d63aec94e846f08b2188c314907921660d2cb59918cae235c449865455812e15a443f94552df2496434b90832b3655a494b92932fde43d4a9990aeafdf3aec94e97eeaad321fc75e8421215a55a27b0c90d2ae2241c368887f248a3d84b30890d203e5bca7b0c90b116e1e8c350922b9e76397a80fcfeb0cee241c92288dd0ad2519c4278549203e170c915869d0d2e3aec9498f60a457243c135887f0a7244e48ae922aacc31f4c4864f3d8b863cf42199660a473243c0bb887f0a725d0499487ed06420c8c908925b247240c421385c3292644d277ec6771df9389e23a8e271c3e380c2a49401119a5ccc47f94cd28ca025c7ad9381252644347ee513590fe14e48dd9321226a40fcb474df3ab4a42548dd8df2a0e72edcb5e8b7520e5457633b8539245e457494987d727a1519ea3388dd121d3c9647f8f25012e07049cd931d1f06439c05e92d2ad231604b48536da902329cb3b936d2e454576abf922f119e4572b4ec6772d39395e3188549024e06b48dd9701270205fc0be86291cae48bc8779015119e23fc9a19054a7ef55acb8050f5a1ea24027f1c6691fc53ff67fe9020a58318bc96093f6a5134a24b7b81871e09598e6518fa52cc55c8eb91909eab3704e409b8ea09be7599c59d8901164e43aca5195d2a22b243c3849114ad735ae46f989032b360f44a64559bab36240ca6496b8ab37240cacd8df31e320c6c894890cab37240c78c8df306420c8cacd948b28f205dca3a92b6a8f35ae478c87ed1be60c6c486959b0a920c84191948b1206516ca3c96b9119a529c44593a92c1e208433795912e6551e64808df328f24ef2acdc903121a3c643f68df3063623fc24e96b90f8623342a4959b0cee468c84094a7086a16949bd4f19921a1f4c78c96b91206516c46697291be624248e9957122525a3448093d910ea19742b494b12b9641fc35892290ff25662894d57111165ae476b854922521f4ca2d88cd29523cbca5394fb29623bec4178eab1dee407494e846308ea18848bc86691fb53c666f989091e3215240bb96b91206516c4669729041e2434b0687d3268244a4765900328ea3b5c445957129523cbca7d94b11df63aac9ec8ef7024e5494b74901d29ca397423195f11dd9556e41a955a9e335ae448188ff1c0624340bb96b9120658349a097409ddb3bb489d51298cc644a2a72d4e50ca6475ab06d6b92c1a5324481560d9216240cb5c87a72c1a240432e85690dfe3c64486560d92125ca46f9968d12161e9cb5c86ff121a5ae4a54890328b63becb068f7922963bda7bcc88b121611a47bc96b992065ae487e890c9d173a2cb3b53c1a78221ccac6908ea8f31f4c472947929ed5ae66f989032d7251d4482890d26aa04c4484887521260c2c02d83692e5219749d2817f02fa3dd498585391f7a42b4a1a95db1f69424e9aa890d120619749d2938121263244651905b1f4a51d45db8a9f1e6e2dd48fb930b164e3d448ea92e72d7a4254a77903719f624140bb90cf17163e9caee96ef2e52242486995bf222647d46f983d110ea23fc788817d04d614e46d48f8d27b21f4c894951f242a3fcc91592292272484492c979721063424ada91f9198a52dcaf490191eae4384a208d1925d65204653967718a659f29d2d30b26aa240c4868df32d7251d4482813107a24e940e28f27256e0294817967f2cb6118c3e996f91e054e966f9890328ea24141e8890d26aa242443a972921a62edc54f8f3716ea47dc9858b271ea2475497396bd156623fc9d29399219e5694a778ca320b63e946f08c91206e09ac6d48cfb0cba3e349ec87d32252547c90a8ff3201a342491492112cfe4ca41908323171656d47d38cc518a65774a4396a7271659f497d5229921a1f4c48185392cb65be489b846324514c2e4818df32d7251d448283d12e524c2cb8d966912114c2eb9489032d7251d4482890d26aa19746f983d126164e0478889092e5659a2985d30b2e5237cc1078908a617240c86796b928ea4d5447f930b19222edc54f8f3716ea47dc55993a526ee4b9cb5e91d5093a37ccb94835720b63e94135890d0a7236a467d865d120a0f44651932b0fa63424b708b8b252a5694a7790371212434cb34887506420c8c894951f2b6a3fcc6629077290e47e4629979b222652dcaf490191eae4384a208d1925d65204653967725e230fcbc0911726055b864868df3120a0f443e988ff12060eecb15849d121a14e432e8df3120a0f4443a96f92e2e5b8489b9259106a) (ReplayFast.packedGroup 6 0xf4472f890d1e2a241c48087d327f53f0e7e1890cadcf5b9c6d08faf05fa51da7e1cf15120e3f0c4838f152a6a15a448096050da2222c836946b212e0eec13583d12b9e53d49e088fea8d72424a3a890d120e3c54a35890710e6474418580970da23c54487826b111615243e995352e923e542c083d1120246ecb139533261a4e040be817f225642bc0e490ef03ea5444aeb51d1920e3c54486946b23a2243478a890f04d65752a35d57128d55756487890710e63fac47f86770da2222c2a487d32a6a41b4bc095d5264a15fc1e8900d2f0e2404bd0956b086a39142d9935b1c9239049a58697224d474661e8feb1676433c5c591d1176e3d3c55995532cce5e44b5e93cf11fe241c3688fa519463c546628d09111624346d488732ae21f4ca9a93250afe240459490b52b92528c648903716ea4a54ad29799222652dc79991f918a633ecbc092f12bd240647ec90e1288234649b692eaa94b2dd494a50739fd62cec8394f15921a3c54a528e8d11ca3c544809467294a237446d88d9121a241cbd38ebd28015e9ea338f151202529447288dd212e243c1dd826b29ea30f45db8feb167606b49cd8ab32cce40a47a795531de65af49e78b7526520ea41d58177121a58acbd38fa519462ca4a5188ff11b6236448388730da23314a8b903324ce5ba4a1c94e7013e070ca3f94851a125f2c48386d12a2e15fc2bb8c3d198a1e8cb388f3b2a7220c462987bf2eaa57147ae933eaf973244be595bf18a65712746ce8d120e242c3d1890110e61b4435088b710a6498473e4e8d920e242c35087a3116e21cc36895171d1a15dc2bf922aa80306b4487939b11fe1f0c0bb88730da2222c3e994012a2e40cc77d857724ce50e475f871708f212ac04f90b3279a3ffc881947f0f3e16a475895ac9d7b519c46e8ebca67f4bc48ac54f5921e05dc7c7809f29e93af648795cf11fe1f0c4848177024e425c1dd826b2e8253d419083231d7a088c6fb933f1fca3e749728479208d498648587a3116e498423387090ef21e0c79f890f1cb2398cae78ffe9e6b07ec79a54a5920e519c4868f151202239446e890f1cbe52927fed7011ff9397e43981ad0fa640cc7e9cfeb11161f4c2a48e032802233447f809723ae5a44b8093811fa55296483890d294a397c78a890d120e21cc480968b0b02049c812568b91ba243c13594a5120e243443994671fd6222c3e9968b106a58541db97a12e5e4844bc3904b0d2e5e5c1969381204a3bec2cd859d25b65dd44845615921a241c3e994a5106a58546488feb2d1630f459d90cf171647444728bb71e9e3c545948f53259e5de470697912d7a4f3c29e853719462374439946716ea4a54ad297992272389471087d31116407468488352c2a32447d28873198a4964be5890f04d63b24bd0921120f245f419d95849cbf242c746c7d31d1952964869571120e21cc36894a5121622dc3d186a11cbe421c79d52ab9fd6377c9fb92aaa94b241c48688731e2a2404a528581024e4092a52d4a51922237448788e51fd62434ab8890710e61b4478a8901035a519c8b697d319f62dd4a8b87d30a925e04a2f890d120e1a5c34e946711ba2dd467d916d294a324447286d11e2a24040d68feb2a2e222c2a4857f1df64a4c737955ca8bf15fcb9788171036517c04b809d013e23fc71c90ad27023b0c77e8efaa8bf1524a3389072e0240849c0955d0c4e517c94e877324f555766d48cc51f4a328c61e8b3b219e2e2c8e88bb71e9e3bbcbaf96bd279e40dca43890f16525c0481095b72f32444ca5b96172902329c84f95dd2aba11bc23b9659259555762a48c3d0c5218c4aae967718a64bc2be9d16d294a32447d288dd194630f47f58b3b219e2e2c8e888e5176e3d3c78a8901035a519c6628d092fa6025c55996672aa65e44b5e93cf2f965e64ad28b75252939be04b88ff0cee48bc75d8e451cdd5f4e68490cf171647445db8f4f121e41cc81093cf2b6e5f4a8b6c85310b62374487826b11ca236c4838f1512022434a33916d1212243c135890710e63facb979781246e3aecab58e57013e44aa91bc90710e61b44964927b0cd248daab5c5491d764a7472b969d2ad545b642d88dd121e2394a3392590d3a24247f58549035a420c86a90b325923aec94e8e57012e027404f88ff205e5a72a52c90d120e21cc78a94a5121223744878f151202589c093885311b6236448386d1121a21cc8b68f770f461a84b4d927d116e09ac47294670a92584c91e93f1276a0cec1a8969d11fe025ca998f5b06164b0471490aea94b52942c09024a94b236c46c89070da221cc8b68f7712021e8c350969b24fa06b435087a3116e55c443986d12a2e1f4c2a494a52a86496c2bf93ad08ce3cec3978e5921ca19a42e886290bf23992804c549201219a497452c1a8ce4e0432091baa50b14f494292c10cee55aa714c1c903ea575a78acf151c52241a78acf15121137ceb338bb71be53c56483890d0a721f4c78a8907121a59843e992392de53c56b09890aa4732374487817711b62364472946724723c5447f93bd2e8148e648781770ad221fc29c8f2524720eec84b93292e8209aca7a9211214e0c84191834b06924ef404f9531202e3a5c41788312586537c9878fdf21be1b7c36e87bf286645bc7ce905e9e2b14e443f8feb28ce237448781771e2a213c2b488e51e3a)))) (q (q (ReplayFast.packedGroup 6 0x554cb3388ff194650144869571121622dc7a98901219e323c5db890f1f8633146d487d31212314c86995e3263a2e2cbaf971d2d7a47946cc94671b42538c61f8f3b2b8a56fc80994872c0e59dc97895a52ba658bc3d3846929f64e5c94991b71f01581e4858f3b121e257c48495e3194624046539607296e585ca408cb5212258bc3d394fb2a2a50bcbc186db20b136666298fc31212434c9bc8b291ea62edc7f58ab52cce243c48088ff2736578c98e971d23ca2cecaa9975f2d7a2e2cb05921b061624343e98da9280a222c1db8cfb2946328c48588b7219e323c66294d31d8636647b4827d0416410482793812b6e4aa4a3d8b7524b24054bcd93e92956404cb4194872bba59f4b3b91d9194e52dcb0b93c5237e51748838efb21f14e6e5ba939aa63b025c0e0931d2af14e6e6848cfb1fd62cec9bc8b29156a528caa99667194624344808c8f280a2edc4878fc3198a4b9c8ea96bd2736519c1e583c91b4230fc9e7890918a6434cae295bf20265aeca439677281e4bc4a5b8f5d2d2a2d329cdcbb71fd62cec55a95532cce4b9cb5e91d5121a36a46848cfb26f22ca4a5188ff194624040d690cf191e242ca02890f1f8633149cd8b8b252a5694a77890921a6314cbcd92bb202632cc65a92ed290e1dacb528e8b29b14aee66291e52f36404c95d9698a6f35014b79890cad77328c64796baa9a7025cb0594d2ad33521cb4c4f299e5255e2a02d405121e4de4190832320624c341e88fc31212083c1a5833b23860cec1a58feb1116152417a8321064640c448683d10ad221d4b2b902f215a3d94782902128724054a6f90b3030e4e0caf388cf24b258acb8b51c39202470cabb8047225637dc7c7913b2152373ca1d9381072a0e2c121824111fe498ca285405921e4de4486890b116e0c84191903107a23f0c7f58549280a242c487937906422424445834b2fbd501648081ad008e0d5c093912b1bee5014b80942928764e049f8888b1f3a3dc42d985d51d26591a9bccfc326f243ac9368908a1d7243c9bc83d121d605dcba050eba19e3fac87593792a3e3f0c9868c3f20de243c1e88bb7198a2cec5c58e0311fe2ad404b95531be62dd4baf96bd279e467c2b4890921a6243467d87d31b525e646f0890caf333244bcc8c5325e259dcb0d8e75290e52dca1095e9287e3aecba155e9919a433c48783d1176e3fac59d8d091fce57a4bc69019164e3d5ca5190e12d063b8caee90a2a6f3547c487890b12124de44458901024e3f0c0d6940527e25a34a5496912b9e23fc99e96971cda3adc77d94b2ad232404b468549119a52a409381ad07a2380c47f809723ae5a44bc68ffd2e0224349c08e2326354de6487951f1216243445b853910ea4de47f5957129363b5c2b486ff0a925c5c44587d31bbe3f8c34f913711fe5e34418882f1efa42ec7bf9539204e119c725551f9f86547c487826b1212489c4868feb24da0f449f587d3274e04e4acd978b25c223fcb3f88cf0cee55fc81153a79fd63f0c98689092a3e49b448783d104d6489c486888b10ea15a49d396572fbe42b4ba2967f20fa5c5c74294d6aa3f2424487890b2a3e243c4848feb07a2573409c81371ece152419f81270ad2242c7e1820f261a222c7c68fe3121a21d445b85390fa65d9cb8b91371bbe4964418882f11fe420c80590bd012e5e2c9708ebf04ba233cb6294b11d02236c79e910d1f0e3df497994cd1ca639543bc91b4aa3f24040938fc307a20d5c4458047276a4fc4a1481ad1fd6243445b95712a3e3fac7e183d11202049c1078357069a243445b8047276a4fc43e98f6b111606b40bb817d221e4964aa194ab109a595c8568f671d8655ac6ef93f72591547e8dd91d729ce23fcb4b951f1bbe532c38393790d32211c4268871230a3a8c80455cd92162424487888b121a21d445b85392a86496484197df921a14e443a97670fa63fac2b483d11f86595c6ef90ad11fe025c85497deacaf595cae6943aa61b3f0c986955b12125254480890f12160f447e98177121a3af4a9a4fd3824e06b41e88fd3121952564808357008e4ed409381ad292a242c17a890f07a209ac9368321064644ac79690311bee3a846c795a102123e3c1c2838b2132381479597aea4db083c4808357024e011ca14890f2a4a06b417a83d1069a49b4913979306ce43546ed93931db6246411d82fd276e03ec6db8fe0aab74c34485955b1f8624344878177274e0f44ba083bb04d6425c99487ed06420c8ca7a93bf214e40c4b4786e12641556e986890b1212243443f890f07a23f0caad87d32f0243d4aad887f07a2397c7138dd2a1eb43d4135832106460d2c8188e571ba63a8447f924522b943d6486887f0fa65e04aad85490ad20f44913826b292e43d46e9929d2d3a23fcacd94552cae42b4b3f4ea1acae3a82a4bc3d11fd606b4093956b292e435275dd0ad2f16595a72bcfeb0a920f440d681271cae222c85497011d7623fc21a8fc0a61b243435088b71f865514480804706ae4ed49f888732a855e3604b83d123765e349864e4b9c964ab2854d60b21513f0e48386d11f863fba8eccc8f12164aec8ec92cd1fd93f0e7e193fb1e2a178c9fa890ca7f7241c9fd91891f854fee4838f151f8624344878da107a24fec0bb9535aa6a15dc2bf92672886025ca7390ed11fd36864459748a7f73f0c486890f120e) (ReplayFast.packedGroup 6 0x2432775c90f1dd63824050957b1cf6242a775ceeb120d3826a3a890d1c12428436c90b4a143382485094132dc624044848e09115a1f9c87e88dd1f860f44093968d24925474b718901024e3f0c1ab90fd07a224241078e0924920d3402393b527e206b49f190452d1a504c4568feb11161f9c46e81771e4a3e3ca1c94e721664ad4ab08fc321fa0f44b7189011212049cb74817706ae083c7049249069a0d9c02393b527e21f9ca92826b291a520c9c99156aac3242c3849561235e3dac72692591d8e591caa1551d8bc65474a2288c5216a3f9ca84890b250a15fc9139496ac8f2134b2354139c1222b43f388dd0e2a504ab71ce0911161f9c46e96e30db242d287ed0fd1219455e8ab94f2ac8f591c2da8f1f2c953826a3a890d1c125014867972d28ce516c484849d0cee565c480939b121e3f0c44587d31c065c548e993732eae50fc18f90312511433e7f58e091f864e6c48795971202549402381ad121a433c17a9405176e331459d826b28462accb3395531212434cbd8809d013e02dca2c888b1b521f4c67d8fa5076e50fc0fd97591c72486c81890ad24220ea4a3383cb2bea2dd4ba494e32d2e475461f8c532ebe3cd4ac595a3284e50446d14fa59f863faca028e092846242467d890d27361f4c44590d316762accaa996671f4a328cab88bb7198a3424629902928ce5d24a718c3f2b8e41bc64891e5206e521ca0794b7222656fcae296bd16ea4b9a814cfeb280a2434704942327365ec46298d091f86243cacb8909013a027c67d8da9120251648698b3b1566599c8148b292946554c7d2826b194654945db8ef32d7a3c2c7c58da9121e56dc85692bb1d86377c6484f8ba8723e2c1dd9329030e070c1d48b751fee5b9c1478f5d23ad3e2e5db8feb1676508c55996672052243c9cd826b2aa63bccb5e8f0b280a243470497b118a634247e195971212027467d8da9120251648698fa51946011c0d690cf17163e2c4e494a50fa61524445849d0cee22dc3d384691bbe1a6438393ad2bbe52aca9c91872cde0b0ca059007119e4b8aa52cc9125765294ad24f8b8fa636a44459571219e3314ba494e3187e571cbaf57b19fd6501470494231212243c9cd826b093a3f0cacb8901008e06b448682f511165ec4a1f81fb1f16160409294592a0242b475f80711e0a3e746dd80c7202a519c28391192a323ffa7c5d39b2f6233ec48783b7121a50143e98da91fd6222c7e18e09284624248698b3b2b2e2accaa9966704d62404a928047035a55c48678bb7198a3e2c9c8946707965d24a7195c7187e41bc629975f030e06e476e8ff72e063b6c1ac93e327fa5a7a9c8d39b2f6233eca118feb121e09ac1db9391280a382448481fb1f8650fc48687d31b52434c59d959716522acca5196670cee3d4c4808047035a433c17a8bb7198a42c480b90af20e62dd49c095b717165c7410893151b5a53bc9178f9d2c5a0b047c496a527c65a0c99195dd25e640f4b778c91187e3f2cadf909f290e444cb319564aebf32447d28ca317165d7cb5e93cf206e521cae295bf222652dc9ea96632cee4bc4ad28b7525295ec6a028feb11163f0ca11890921a62cec55995532cce565c5948f5312022434867939b176e3314bd8858128b23afc84b8c531b765c74baf946723ca5af45ba9024af63342448694050fa63fac4458fc31c12508c48490d31676565c5948ab32946554cb33939b1f4a328c48081ad2ae22edc4878cc51f165ec4a33974929c630fcae3906f19f6324462991e5206e521ca0794b7222656fcae296bd2ebe5a141dd81872f855ec6acb8901035a243c684890d280a1f4c6d48feb11163f0c70494231212434c59d8b291566528cb33939b1f4a328c33b8f53219e2edc8589017270256dcbd88b7517165c7491794ef19f64564aee96832ef6377c62991d6a2b3342466296ef22b2314cb3e51d799224aeaa11c90f2736565c48081ad121a382404b89090616508c1358fc328b23e2c8eb80d72771475e4878fc327362434acb89011fd615240d68e09012e24248eb83cb12be519ca11931d17160c2c17a80472e1a2ca47a99525219e2edc59d8f8b1f36035c5ba8eef2ebe5af48cf95a5252a5de45a68b4f27d25d940f89512a8b31f4c17a94592f9a40ca704d39b121a565c48088ff121e5014704945b23a7474c04b8fc3008e06b4ab882f511161f4ca2b94671212582ca8195b32daa07a4a698f29215a51ca704c90f27363f0c47f95971202382448795d728ce4e6c47f94231fd62cecacb8ab52aa6599c48090cf176e242498e8b8b2ebe5af48cf95a516ea4a528cfd40511162434ba48c3f1f8641bc9e7939b21a6467c629933eabaf243cacb890111fe4e6c7e1890d0a9224248ebc7d3284609ac04b9525008e06b417a830b29a607a40fa820b2daa40cc8eb8f8b27020724aeb835904b208eaa11c17f28455a5eb4b8295291138e6487943f215a38e299fc88b267d5226b6a9488a67f33146849749187e4cfa812d0d305ea243c684888b204a43e4b6a8c3f03d257148ac909525e151ce0388f05019e031aacbd4052de6243284acbb7212a56949449596a737242c48688b72ae24e6ca39890b08d253ecaf6873723c551ce48586ff0dae51cc34c873d265d4e6e7f5890d12164e6cb178ddeaa071604a818efaa7374e6c67d8feb16764de45948ab52946)) (q (ReplayFast.packedGroup 2 0x4a649a491c51216385c2bf94b91c564aac3e99032a4cf2424abd8e092a36241c48686d11dd6028493391bb2a2d55ee48788dd0bc655ec88a890aaaf73824484957b269a438aabdc90f0bc655ec48588dd241e2432abdce0901422424abd89069dd7242470489011dd6546c48396f32a8a242ab79d34d2de6) (q (ReplayFast.packedGroup 1 0x3824a3a96b91209382670494751209382670490c728ce0f541ec890f0fce2314bb59592a18f431c704957b1212546c48386d11dd606b4486887324ce) (ReplayFast.packedGroup 0 0x1206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008004000008080002000000000000010008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008004000008080002000000000000010008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008004000008080002000000000000010008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 157, 175, 183, 206, 219, 231, 235] 0x88008004000008080002000000000000010008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
