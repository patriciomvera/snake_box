import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1ea35469895)) (.fork (leaf 0xf61bc35863) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x16e25c1b817)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x114a27)) (.fork (leaf 0xfe1dc3783f) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xccd92242)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x20238468861)) (.fork (leaf 0xf21d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1821041c831) (leaf 0xb4561234)) (leaf 0x1d22a453829))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x19a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12789e)) (leaf 0x1ae32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1c43782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x110a1f)) (.fork (leaf 0x11621441803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc216424819) (leaf 0xd7da8248)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x73)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xeddd4254)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfa1c43682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x760cc11813) (leaf 0xf21dc1c837)) (.fork (leaf 0x1c23045089f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021fc3e871) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xba56d2d8)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x2023f4788e1)) (.fork (leaf 0x1a626c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xe7dc8250)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e21c436851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x15229c51827) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15224444885) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdd5b324a)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc5d84306)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3a05406805)) (.fork (leaf 0x1762744d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12c8a8)) (leaf 0x1e2384688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 6 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c228430821)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x127e48276))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd0599244)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca12422805) (leaf 0x11b886)) (leaf 0x2e0580a914c29044028))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1a22444788d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1288a0)) (leaf 0x1b234464849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21bc34851) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x16a2944a885)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x12e23c44887) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdb5af24a)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc257d23c)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1b627c4e89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd219431825) (leaf 0xf0dda256)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 9 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 5 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x19a32c2684b)) (.fork (leaf 0x1121a1) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1021f43c861) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd55a3344)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce15c23807) (leaf 0xbc5712e0)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x54028)) (.fork (leaf 0x16a25449885) (leaf 0x14685c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xeadce252)) (leaf 0x19a32c4584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c50861)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xb155b2b4)) (leaf 0x1622a4538a5))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x13623c4688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b736c)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc958b240)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1422744d81d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf55e3258)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1b235c69897)) (.fork (leaf 0xf61ac3182b) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c474871)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba15429845) (leaf 0xced96242)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce39471863)) (.fork (leaf 0x10a175) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb5d642c6)) (leaf 0x3a05c0b015229044028))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x19a2b446885) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe35bf24e)) (leaf 0x1ce31c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1fa3846e85d)) (.fork (leaf 0x10716f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f47d8dd)) (.fork (leaf 0x18a25444885) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd9dac248)) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d638c658ab)) (.fork (leaf 0x10317b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xc157b2f4)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x7f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x12b8a6)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 1 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xa213424845)) (.fork (leaf 0x1c230450891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1021fc38861) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf21d42c839) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xbb56f238)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x20238460881)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1458da))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xe8dca252)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1e220438831) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x119802)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1922a444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xde5b524c)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc7d8830e)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xf45e1258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 3 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 16 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfa1c436865) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2844f88f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd1d9c336)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea394718a5)) (.fork (leaf 0x108177) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xb85692d0)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x340580a012223044010) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xe65c5250)) (leaf 0x3a06c0c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1e21c437851) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1e23a4588a9)) (.fork (leaf 0x16a2b452885) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023f47687d)) (.fork (leaf 0x18e25c47887) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xdc5b124a)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3c4768cd)) (.fork (leaf 0xfa1d42e83d) (leaf 0x11de34466))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc3d802fe)) (leaf 0x1e230458831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2a04c02803)) (.fork (leaf 0x1762744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf1ddc256)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 2 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 12 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c62cc538a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1021e438841) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd65a5348)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1f61f43d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11d80a)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x43)) (.fork (leaf 0x1aa2d44a885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xec5d1254)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c237450861)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0xb355f2bc)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc7b87f)) (.fork (leaf 0x1962ac4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xe05b9370)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc7386f)) (.fork (leaf 0xfe1ec3785f) (leaf 0x13a844))) (.fork (.fork (leaf 0xe218428849) (leaf 0xcb58f240)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1a624c29813)) (.fork (leaf 0x1422744a88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x12d82a)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 17 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1ac3182b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf21641c819)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023c476871)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xcdd94242)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x20238450861)) (.fork (leaf 0x105175) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18210418821) (leaf 0xb4d622c2)) (leaf 0x1d22c4548a5))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x19a27446885) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe25bd24e)) (leaf 0x1ce32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1c23746689d)) (.fork (leaf 0x1de1c43782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1021fc3886f)) (.fork (leaf 0x15229451885) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x113183) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f63ac718cb)) (.fork (leaf 0x10117b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xc057923a)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7c078)) (.fork (leaf 0x16e25c49817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 1 3 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 4 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1be36c698cb)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x720dc14819) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1c23045089d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3c871) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21dc2c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x107145) (leaf 0x11c888)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4708c1)) (.fork (leaf 0x1a62cc4b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x129822)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1e21c434851) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1a2334648c5)) (leaf 0x16e2a453887))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15222442809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12681c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1da394668ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc6d8630a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x9a11406805)) (.fork (leaf 0x17626c4981b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf3de0258)) (leaf 0x1e234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 3 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43582d) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x15229c14827)) (.fork (leaf 0x14227c4d88f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3d45a875)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x128649490))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da394718a5)) (.fork (leaf 0x104177) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xb7d68236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622844888f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xe5dc4250)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e21c437869) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a452885) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023f47a8dd)) (.fork (leaf 0x18e23c43883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdbdb024a)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0xfa1d43685d) (leaf 0x11d633270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc357f2fc)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762744d893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf15db256)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1de1c43786b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1021c430851)) (.fork (leaf 0x1c62cc528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2022043e871) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xd5da4346)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xbd5732e4)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x5d03a)) (.fork (leaf 0x13a25442815) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12a824)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c237468861)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x133836))) (.fork (.fork (leaf 0x10b13f) (leaf 0xb255d2b8)) (leaf 0x1d22a4538a5))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13623c45883) (leaf 0x140850))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xdfdb836e)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xca58d240)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ba2744d895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xf5de4258)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1c43686b) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc21741081d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023c468871)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x13b846))) (.fork (.fork (leaf 0xba15429815) (leaf 0x122814)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1e43b857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xb6d662ca)) (leaf 0x3a05c0a914c29044028))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e23c4580f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe45c124e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc36869) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a25446885)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3105209411021441004) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12589a)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x11e88c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf05d9256)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 1 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e414819) (leaf 0xc216428849)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x2022043f871) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1f43d86b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce12423807) (leaf 0xbbd702de)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x4c018)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xe9dcc252)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb0559232)) (leaf 0x16e29c51827))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x110189) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xdedb636a)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x1131ed)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120810)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744d88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf4de2258)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(filled h 11 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 0 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 13 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1111d9)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe20c416811) (leaf 0xe21b41882d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12964b494))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd259d338)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xf21dc3a869) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a19422805) (leaf 0xb956b2d4)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x2023fc788c1)) (.fork (leaf 0x1a626c4a893) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xe75c7250)) (leaf 0x360680c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e21c436869) (leaf 0x132834))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023c4608b1)) (.fork (leaf 0x16a29442825) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fa3d47687d)) (.fork (leaf 0x19222443885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x11e635468))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc4581300)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x9211404805)) (.fork (leaf 0x13a26c4581b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf25dd3b8)) (leaf 0x1a233464891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(prev h 2 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 18 7 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1de1c437867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1021fc3085f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x14621c42883) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124898)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe57523a)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x64048)) (.fork (leaf 0x10f195) (leaf 0x1478de))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xecdd23a2)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x2023846c861)) (.fork (leaf 0xfa1e43a855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x11a884)) (leaf 0x1622a453829))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10615d) (leaf 0xe0dba372)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x124641274))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x121812)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744a81d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf6de625a)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 4 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(filled h 35 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 17 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3184b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc216410819)) (.fork (leaf 0x13a2544681d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23b474871)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xcd593242)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234450861)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xb45612c0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x15a27446885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xe1dbc24e)) (leaf 0x1ce32463887))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d638c35863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1141fb)) (.fork (leaf 0x3043085109211421842083) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xd85a9248)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbfd7823a)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xf3)) (.fork (leaf 0x16e25c49887) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xee5d5254)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 1 2 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 14 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 4 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1da1f43886d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1822844e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1021fc3e861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x123816)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1de39c718a7)) (.fork (leaf 0xf21dc34839) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x102145) (leaf 0x11c808)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023f4788c1)) (.fork (leaf 0x1a625c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xe7dc838e)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1c237c6b85f)) (.fork (leaf 0xe21a428831) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc608bf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1922a444885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xdd5b3364)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc6585308)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x5a09406805)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf35df258)) (leaf 0x1e2384688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 19 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1c628c31823)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x110619268))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xb7567236)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xe55c3250)) (leaf 0x1d236464849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fa3746685d)) (.fork (leaf 0xe21bc34831) (leaf 0x105603404))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d232454889)) (.fork (leaf 0x16a2a452825) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x12e23c43883) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdb5af35c)) (leaf 0x20230458841)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc2d7e23c)) (leaf 0x1822c454891))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x13e2744d81b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf0dda3b2)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 15 2 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 12 3 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc21742884d)) (.fork (leaf 0x1c629c528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1021f438861) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1d2394648a9)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0xbcd722e2)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5a034)) (.fork (leaf 0x16a2744a885) (leaf 0x1468dc))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xeb5cf252)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c23746c8a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x10113f) (leaf 0xb1d5c2b6)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023fc7d87f)) (.fork (leaf 0x19623c4688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23bc7586f)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x15e23c1780f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf55e33c4)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(prev h 3 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 19 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1be35c698c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17626c1d81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1e23a468871)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d639471863)) (.fork (leaf 0xfe1e43b867) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xb65652c8)) (leaf 0x3a05c0b015229844028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe3dc024e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x108a0f) (leaf 0x131832))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x15229444885)) (.fork (leaf 0x15a2a452885) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023f47d87d)) (.fork (leaf 0x3105209411822042804) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12581a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x104a07) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c14b) (leaf 0x11e80c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16e25c43817) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xefdd8256)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 1 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 18 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x1f636c698cb)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x19231c24847)) (.fork (leaf 0x1c230450821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1021fc38841) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd45a1340)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xbbd70238)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x42004)) (.fork (leaf 0x1a62cc49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xe95cb252)) (leaf 0x1b63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1e21c428831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x119882)) (leaf 0x1ce2a453827))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xdedb624c)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc8589310)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744d895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf45e13c0)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 3 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 19 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x15a2ac1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1141f5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd259d244)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10c177) (leaf 0x13583a))) (.fork (.fork (leaf 0xca15422805) (leaf 0xb8d6a2d2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1a625c4a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe6dc6250)) (leaf 0x3a0680c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1c237c6d85f)) (.fork (leaf 0xe21b434851) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x2023f46e87d)) (.fork (leaf 0x15222443885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b1360)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc458123c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x10a20c02803)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf1ddc3b6)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 9 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 18 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1021e430841) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215424819) (leaf 0x124818)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11d88a)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc3)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14785e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1c2364688a1)) (.fork (leaf 0xfa1e43a865) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x11a804)) (leaf 0x1d22c4548a7))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023fc778df)) (.fork (leaf 0x13a23445885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10215d) (leaf 0xe0dba24c)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc7586f)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe218428811) (leaf 0xcbd90240)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x420740c815)) (.fork (leaf 0x1ba2844e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12d8aa)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 7 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf61ac3184b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xce595242)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x108175) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb55632c4)) (leaf 0x1622a452829))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x13a2344280d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xe2dbe24e)) (leaf 0x19231c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1fa3846e89d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1021f43c875)) (.fork (leaf 0x16a29451885) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x12a23444885) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xf216424819) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x102a03) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12b826)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 1 4 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1da1c43684d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1822844e821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x112a23)) (.fork (leaf 0x1021fc3c861) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd3da0246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf21d434839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbad6e238)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c4708c1)) (.fork (leaf 0x1a626c49883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1298a2)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e21c434831) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b46e8cd)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1922a448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12689c)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc758730c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x11e21c07807)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf3de03be)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 3 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xf21a41c829)) (.fork (leaf 0x14227c4b88f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd1d9c244)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1ea394718c5)) (.fork (leaf 0x106a0b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13422805) (leaf 0xb8569236)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1a22844888f) (leaf 0x145683286))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xe5dc4386)) (leaf 0x3a06c0d019231844048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fa3744e85d)) (.fork (leaf 0xe21bc28831) (leaf 0x106605262))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x202384608a1)) (.fork (leaf 0x15229442825) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023f47a87d)) (.fork (leaf 0x14e25c47887) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc3d8023c)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1201c02803)) (.fork (leaf 0x13a26c4981b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf15db3b4)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 15 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 5 5 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 18 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1c437867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1021e438861) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd65a5246)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11662526c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xbdd742e6)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x60040)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12a8a4)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023846e861)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x10be10266))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb2d5e2ba)) (leaf 0x15229c52829))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15626c4788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xe05b924c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcad8e240)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a06c0a813)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xf5de43c6)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 19 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1be35c69897)) (.fork (leaf 0xe21b43584d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea15429845) (leaf 0x122894)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1e43b837) (leaf 0x10f617268))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15e23c4380f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x128820)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21bc36851) (leaf 0x104e02262))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x19a31446885)) (.fork (leaf 0x16a2a452885) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3105208c11021441004) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdadae24a)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1fa1f43d875) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc1d7c23c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf05d93b0)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 12 2 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 5 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 18 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1c43786b) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xe21a428849)) (.fork (leaf 0x1101a1) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1021f43c871) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1f43d85b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xbc571238)) (leaf 0x1762ac4582b))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x4e01c)) (.fork (leaf 0x16a2744a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xea5cd252)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023846f861)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x113189) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b724c)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x120890)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x12223c0880f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf4de23c2)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 3 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 19 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1141d9)) (.fork (leaf 0xfa1c43684d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1822844f89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021fc3e879) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd2d9e244)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21dc3a839) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb9d6c2d6)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x2023fc708c1)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xe75c738c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xe21b428831) (leaf 0x108609264))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1922a444887) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1fa1f43685d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc4d82302)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x11221404805)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12c828)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 9 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1c43784f) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c62ac51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x14622c42883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xd75a7248)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xbed7623a)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x6604c)) (.fork (leaf 0x114195) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1c236450861)) (.fork (leaf 0x1ea1f43c875) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xb3d60234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x2023fc6f87f)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10915d) (leaf 0x12781e)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0xfe1dc3785f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x121892)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x720dc0c817)) (.fork (leaf 0x1422744681d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf75e725a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(inc h 4 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 1 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x410c73c8b63167a2d1c5b08b4d16962b545738af7160e2c7459a8b1716322c345878b0515ea2b945698acb159a045c2f989aea0a341448218b08a0a3414473c8af8a0a341348288ae8a09b41248268ad8a09341248238ac2a09341148248ab0a08b412c8228a96a0972a3c80a8a90a0a7414c59e8b48a0a7414c8269051208639e48239045166e2ce45918b2520962b0c56c8ae915f22c2458d8b1d161a2c1c57b8ae715aa2b047388a9715562a8c07389ac9ce32a3c7388a90a09741248228aaf15622a9454b8f431521414e82990431cf241448269047209241148208b1f16422c345848af915d22b5c56c8acb15862abc5588aa31532009453d8a80a09b411c8268ac4a08f2ae480b8abaa0a7410c8298b0aa0872bf48108afea0a739e48298afa9cf32bb480c8aeea0a741448298aeaa0a341448268adb15ba2b2c5628ab91cf22aea829d05320a22b7a829d05320862b22829d053208e2ada829d05320962a82829d053209e2a32829ce611cbe29e2828d043209a2b1a821d04720862ad2823d04b208e2a7a825d04f20962a2a827ce5f1cba29da826d04320922aca821d04720862a72823d04b208e2a22825ce5d1cb629d2824d043208a2a6a821d04720862a1a823ce5b1cb229ca822d04320822a12821ce591cae29c2820ce571caa29ba81ed03d1c2d40fe70a903d9382384a818d03119ed40ee8188cf4a07340c46795037a06233c281ad03119dd40ce6769031937233aa817c0091486002a816c0091482002a815c009147e002a814c0051476001a813c0051472001a812c005146e001a811c0091426002a810c00513f2001a80fc00113ea000a80ec00113e6000a80dc00113e2000a80cc00113de000a80bc00113d2000a80ac00113ce000a809c9c313762752808c9c11372274a807c9bb13862742806c9b91382273a805c8c900154026463800aa00f231400550059186002a801c8c10015400645f800a9fff22f40054ffd9176002a7fdc8b900153fe645b800a9fef22a40054ff5914e002a7f9c8a500153fc6451800a9fdf22840054fed913e002a7f5c89d00153fa644c800a9fcf225c0054fe5912a002a7f1c89300153f86448800a9fbf002c44780089fbb002c44680089fb7002c44580089fb3002c44480089faf20bc0034fd5905a001a7e9c82b000d3f4641480069f9f209c0034fcd904a001a7e5c823000d3f2641080069f8f204c0034fc59022001a7e1c80f000d3f0640680069f7f202c0034fbd9012001a7ddc807000d3ee640280069f6f20040034fb58ffe001a7d9c7fd000d3ec63fd80069f5f1fe40034fad8fee001a7d5c7f5000d3ea600387f300093e9e00387f100093e9600387ef00093e8e00387ed00093e8600387eb00093e7e00387e900093e763e880029f371f3c0014f998f9a000a7cbc7cb00053e563e480029f271f1c0014f918d8e000a7c7c6c500053e3636180029f1718fc0054f898c7a002a7c3c63b00153e1631c800a9f0718dc0054f818c6a002a7bfc63300153df630e80029ef7186c0014f798c32000a7bbc61700053dd630a80029ee716ac0034f718b52001a7b7c5a7000d3db62d280069ed7168c0034f698b42001a7b3c59f000d3d962ce80069ec7166c0034f618b2e000a7afc59500053d762c980029eb716440014f598006163c0004f57800616340004f558af2000a7a9c57700053d462ba80029e9f15cc0014f4d8ae2000a7a5c55900053d262ab80029e8f15540014f458aa6000a7a1c55100053d0620480089e7f101c0044f3d880a002279dc40300113ce620080089e6f0ffc0044f3587fa0022799c3e700113cc61f280089e5f0f8c0044f2d87c20022795c3df00113ca61ee80089e4f0f6c0044f2587ae0022791c3d500113c861e980089e3f0f440044f1d879e002278dc3cd00113c6600483cb00153c5e00483c900153c5600483c700153c4e00483c500153c4600483c300153c3e00483c100153c361aa80049e170d4c0024f0986a20012783c34f00093c161a680049e070d2c0024f018692001277fc32300093bf619080049df70c7c0024ef9863a001277bc31b00093bd618c80049de70c5c0024ef1862a0012777c31100093bb618780049dd70c340024ee986160012773c30900093b960028307000d3b8e0028305000d3b860028303000d3b7e0028301000d3b7600282ff000d3b6e17480009db30b9c0004ed785ca000276ac2e300013b4e17080009da308340004ecf84160002766c20900013b2e10380009d9308140004ec782f20022762c17700113b0e0ba80089d8305cc0044ebf82e2002275ec16f00113aee0b680089d7305ac0044eb782d2002275ac14700013ace0a280009d63050c0004eaf82820002756c13f00013aae09e80009d5302f40024ea781760012752c0b900093a8e05b80049d4302d40024e9f8166001274ec0b100093a6e05680009d3302ac0004e978152000274ac001014e000a749c001014a000a748c0010146000a747c0010142000a746c001013e000a745c001013a000a744c0010136000a743c0010132000a742c001012e000a741c07b00013a0603c80009cff01dc0004e7d80ea000273dc073000139e603880009cef01bc0004e7580da0002739c04d000139c602580009cdf01240004e6d808e0002735c045000139a602180009ccf01040004e65807e) (ReplayFast.packedGroup 6 0x403a8e7c9af0c1e293430651cd825e26ba8e5c42503ed472606480c12019471e7ef8fd9088646ec4e451c5856a26f28e1c9af0c1e295430851c1885a139a8dfc8f511de404a8dec47f0ddd46ee47d88fd202546e62e785d9139943fe32f90fea2e326948b889c6a36f418437a51b5935616143b3854aa36723e44799012a2eb271c1ac84af0a4645d48d8ca1f09d146be179846ca35b061432989b0a35716cc37751a9a2ca11d2880d1010e21469e2d9864f0de9469612c8219084207da8d1c9b10cc61b2434751a1a2ca11da8cfc9ab13ca466a8cec4ed138d466e01b89aaa33321448995197935e21143128608a10b26fc4de87692109462e8c58d96a31346246f25195a31636628c9d18b1b3546468c48de6a31f26bc41b918d8bbe18328c5cd93204e36528c4cde1205a378a8c3d15f201e461636f86f4a2531a74894518387060d641dc518184c2097413189b50db61c3a8bfc7350db6177c8af8fbd1f761c3a89ed13d1b5545f689e8daca2f744f46d751799b760e5c6de51779c02110c7015175938e0d6429184af09d945ce4d7915f201e1754305517184aa26a44cf89c9084212c4275516f936e26cc4da86db0e6a1bcc3af873122c2190c328867114b6404c4928710a2db40ac1ec516b9392271425583e907de40448b284bb0a3545a60b080f6a2cf10842715165886e10bc80851638e761d728b0c72d1369457e2d785b7201d457642b8855138e0dd44df515ba04a11f41895155891a409c8aa51599392144c89a84372021455e2f08111136945561c58324a2a7138c4e351518962139a8a7c9bd057228bc15d514d857226f28a5c7350eb9452619b832b20193bce3a0875c9de327247788ef30a2d451e27489c6a28b13944e35143a02e005403e51418366105c0fc513f906a2104807513d9b4e40a46d4513b8c8a1a4289cc9151365437e35590dea26f0fcc1ec51358a263ce428b513391ce2582898c863201d44be41d884d201d44b610b86d7136144ae4c989c8a2531a5480951279366449636d86f2a24704bc890c08b1355447e36d86f2a23b11f42715115a056235c88a511b9e5e404288cc5850f75445e02f8565135544563b6889aa2270ed41d98ef91e024032881c3f52205444617c846d0766137c4b0910f91d2109c4df4f379e6e3cf423a510d877228cc1da510b9ec6403a884c7110e161b7c883cfc3201d441642c900ea2070be42375101a1b243fe3339012a1fb085423650fb8d2e1a8480950f98fb226fa87bc36b06ce26bc2c589bea1eb25a44e350f38c9a190480950f1831207da877c625135a26bc04680c7025d43b6259893d139143ae0ff90e9835606cc80850e7936a24d42f4872ca1cb26bc42488430266438e04989bea1c314644e450df8d6206bc809902d2021437619a83292019436e28b89c8a1b3197c36e8710a0fb26dc83e8756a1af055c0ac90d58eae26da869c2bd137943467298e62a19f3944731501fa03e35ca866d01f1ae1432e80f8d6ea193407c6b6504fa09e30e2863d04f186d43168278c34a187413c61950c1a09e30c285fd04f185d414e8298bc4a0af415c5d850bda0ae2eba85dd057175942e682b8baaa16f415c5d44e719ce22e2a85ace71171142ce7388b86a16339c45c250af9ce22e0a828d05116f142b68288b76a09b41345ad50aba09a2d62824d049165d42a68248b2ca0c7418c58950a7a0c62c42821d043160542968218b009cf339e457950a39cf22bc2822d04515c5417682e8ad0a14341745675047a08e2afa84fd0471579412e8258a94a13b412c5495041a0822a0a84dd0411501426672a8a6ca12f270c49f509593862462849c9bb0ee142464dd8542a11f2704261508d93821302845c9c1092542264e08482a10f26e4164508593720a82841c9b9053d42064d5803313ae00d283fc44f09fe0ef283ec155135941ee3ae89b6a0f300f44d55077936a12c40d58223049941d64d990738c921bba838c6610cd6404a837c9bd05160bc415a506d937a1f843f389bf20d70a2c15a5069925a2592833c435087a404280fcd69203e35aa827cc2b203a30b2828d04d16be4144827506581c640342e6905fa04a403a826d049209a417a828d04d20a22cd2824d06320922c52826d049209a2c62831cb0d161e418683089af0b6a26b406789aaa0c3032c4d6505f96622cf45a25049a092410c5825049a09239e457a5049a08a41245725045a0ba4114569505d95962b3482cc095135e161c04889aaa0a7415c8298bb2a0af2e948118ba6a0a7414c828904d17422e3c59e9057168e2ccc59a8b23162e2c3407289aca0af39c48299045209239e4826904317422cf45d18b8b20b62ddc5ae905715a62b9482c8af5160a2c6282dcb91171e2d945078b66a0b341148248e7920862e445c78b5d16be2d2c5a68b451662415c5698ae515ea2c1458a8b0d161e044c2f589aea0af2d345a58b91171e2b2c56681150bda26ba829ce7120a62e32738cb7f20362e02829d053209a41445bd8b7d16ca2d9c7388b17166a413c5ae9055969628245a6504f967a2d1a738cb6716ca2c344fe8b0ea0a341348288b1ca09b41348218b06a09b413473c8af6a09b41248268ae6a0a741148295049a08a412456a5045a08a411c5605045a08a412c8208aab155a2a8c5528a95150229ec4ef8a7ca0a7414c824904d20a2)) (q (ReplayFast.packedGroup 6 0x48f4916836d07724a3c91b811904ae26dc4e390f522720bd44df884b10720be44de82fd20161d24896928b136944b64d9812720c2095c4db8a35200a4024817869d0d62094c8969287201e1b948b086f51ed246b40fe845b09564a14510870ea50f0bd44df8a3505f20bf48139287095649641c191c913594a1e94389bca46f4a8c4d7929f02b248cc51a923d20123ffc916836d07724a3c12b89b7138e43d489c82f5137e212c41c82f9137a0bbc17e9005201640bc91b8137140e26d434e86b10d5a1a944d992451ebe1d248968f49201e3dd4943d26307d20fbc1fb845b202226c40fe817f13561d9c2b1879b1f721e527bacf7509553d264da85e50dca45827bac9b524b24a1451083970db64a0c388870f1eea17947a49287201d4abe2b189aaa48b452c4db5237a54626bc7ff82f9137a0bf48059246a51f26bc7ff82f9137a0bf4805924720163ffc17e82f505f226f44d79009245a0db49478f0d146a473491b924513594ab64df87670b121f02922c9af137e031c9529244a46f271c7ff900921ea44e491a92a7135a12ac77b91c8a54f116c23181faa46748cc4d6526b92be138a919c2fd05ea0be44de92a3135e0dac0ac929f146a48f41dc923320163ffc17e82f505f226f44d7836b04b64a3c7868a35246a491c93591cd247e118c10a9061018e47244d889ab13663bdc32b91bd095548ce8058fff135e0dac12d928f137e4014804869d136a03ec95287c10ece1da44d592a1242e486c1c789c92466298491352a5935e41642c491cd018e26aa951c2f5137e0bf47ff900b201249f494892a304b226dc4d9825525054a861b180cd22b54a0e4da873525054a8e8058fff05fa0bd417c89bd254626ac4d69009137e49f495092a5254e41642c585f9255248d4896923f031226cc3ae92370dea1d0c4da86e1049a12c43a089c8a54f4a94804900b1ffe26b495082fd05ea26fc93e8a352452457442885fb254e117c27184e723aa26cc95589b10dae1bc43ae8717136a12c43a089c8a55708b44d652a7a0163ffc17a82fd245217ec4df885122ba40244d682f9137a4a8c4d5927d146a4aa411692a713614aa691a9292a54f47dc8ea842109c54a9611589aca54726fc2c287670f814a8611589b6a53f0d0c4d6526b84b649aa94ed029201d4a6e71084911c454a664d5929782fe061c8b252958c921bd2949c42124394a462f685ef24514a3e4d789bf026604d482c89e124894a3637a89b2a51726bc129924702654a267228e48a50f3f143e989cca50b124492c52838db64582940c1630c4e26da93fce1923aa386a93ec9c710a248b293dc6db242949e611689c4a4ef09344da5275831a062c4e55273855a272a938c6010bfe48a2937c6f10de641845289122a4db063c0cb9010a4d7108417e82f903f6491c4de526988524042927c531249d3c9e2388f2708d9499e5e386691791499633289cca43b48740ff52478126491a931c3f9138949861b389c6a4bf26fc3df8a650f7949761ad83652019496e2a589aaa4b327244919252a4af0adc4ee90d2a4ab411c82e5253932a2722928c537249f0cfc1d9524d9396015c0d0524b99f21dbc67d52499a1a343c15482af1395491e4df9059011649163e087671355490e19383b4a4830edc1d98333243548e691c9228a47b3ffc804888510f248f4916523f83f22874100522fa0b2024c9145233932e272291ed23d246648ae10d912d136d48ce91e91b320163ffc43c8883246648a41b38a11110a48ac10a82190c4a43bc4d889af1356024c097813320c227dc4d9864f246e26d4080922ea47b402c7ff8879110648cc914842d236648d41b38a11247a26bc049812f026607ec4fb869d136a0404917523d8c4a48aa919d0590d7248d4919923b2367096412d91b3136d48ee10f842103f548ce35c923520b2220c43c8a11110a3ffc8058421245618944d689af06d6096c91991cd23f626ac83089f7136607ec0fc82190cba48dc4da8101245e48e64df8a4f0f8948de4d9875d0e2e1bd291ac6b1036a26d2919d05914220dac2ff825b239a031c4d6522f8a6628444388885200a402417a922f135a45248e483bf071627243a08990a45f26dc91789aca46327244c88a61132d48be11589c4a45b25944e3522b936e26b411589c4a4531efc4df522793222722912c9b10c96158c344522388e211b479c8f27202148864b389c6a43f26fc16d89e505b948764f181faa4370e0c1c5900ca357193c8d55219811605fc0fb51838a46460a90bc0fb0202403290ac7350e21484e4da82491d520932908c4e7138d483e11689aca41b1e8c3d689cca417098c3a189b6a413024c09752078eee1dfc8dc52059346236c4b0520386ae0e0c1de5201821a455c80651ff854a112c24351fd8e761d6a8fdc9af026227ec09951f985b226fa8fbd0731365439642390e4a3eb18444d751f381160dac09751f188f60a4489b51ef872a272a8f6c0c3019a40328f5d1eb097e27228f5c92f127a271c25c89b4a3d318941dc51e7a3ca277483c51e593563a747538034a3c704e44d751e193563a74753907900be26b28efceeb1e0e3a7480651b38c4a26ba8dfd1bf236643828eec6db0dc2476e12589b4a23b44744e351d98da21b5436c89b1030207da8ebc9bf052a0b628eac47f1389474e4e48261091e436a8e8c817102a) (q (ReplayFast.packedGroup 6 0x45ea98cd31922f94af695e913ca62f4c5c6d25319a632368a95ed2bd1b414c5e98b9192a6334c648ca52bda57a462a98bcd87262d4c666c29318a57b360c95e503399aa40ca98fd31f26114c86990931aa6474c8c98e5335a66a4cc299bd337257d4cbe9978c9f26654ce663b9338a09f413c98550c7a18e4caa862d0c52659430e861933ea18343049a052c1a582305485f50b7972642da857cb69215d41168229062a147428c8535045a08a410a851d0a3214941168228e78a147428c57090a1154e427a84ed09d213229fa959d1eb25654f968ea89c6a1a3392c8688e471c8a390c8678e4f14923932937d26f1365461e8c389b2a277019c89d507f948a41fa952c58b2549459e8b389c6a5430cd495051a58c924692871c8db21c542b685689c6a3e340ac8f853e3a3fa26da8d5d1ab1365469e8d389b2a26f40ac89b53e1a29626da88fd11f136541b63f1906ca7bf41842dd50ef8c5643ba896d12d13894f763ae89b6a33f467c83c5135a26a27228aac32922a94f6e81080bea7b3405402753d7a02e01f29ead02f08154f4e12789b4a7a309244da53cfa04605ea9e6c24513694f2e28989c8a7931cc44da53c78eb626da9e2c75f136d4f0e3ac89b6a7831ca44da53bf8e5626d29dec2b713794eee4c789c8a77326344e453b78c1e26ba9dac03913554ece01a89aaa76306844d853af8e5e26d29d6c6f313654eae37889b2a753182c4d753a792c2271a845d2fd21154e963e189bea74740a441853a18f7a26fa9cfd0210b59419606b9064a73b40b4455539b8f3226f280dd01b02914e6628a89c8a72f091c4da53958a2227229c9c51b13914e463e089bea71f1f144df538d8f3e26f29c5d02b11354e264b189c6a033406405753878d1e26c29c2c4ab13894e0e27589c6a7031a2c4d8537f8d2226c29bec68913614dee34689b0a6f318344d753778c1226ba9bac54f13554dce09989aea6e303dc4d6536f8dde26ca9b6c135135d4dae09b89aea6d340941895367826226ba9b2c03b13554d8e01989aaa6c340642cc535f8f3a26f29aec79713794d6e3cd89bca6b31e544de4ff1a00a3fc286fc1bb21bd4d5e0fd81f7036606ac78f9010a6ab26dc312875aa6a714cc9a8c2f508d94d3e03489aca69b23dc4e6534b8f7626fa876d1eb21da26d29a4c8b3115e404a972d02510054b7e4de834705e601748354ff19fe24b7a7bac9b121fe1a3a97ed2fd1ee93f2e30491f51f563f2c972501da03a083a9a3c367268b0bd41d953438d3a234c360504ba0962aa2960d2c1187d4d069608c40a67f4b04621533d991a324299dcc8d19254ce66468c8ea66f32d465c5335996a32ea999ccb5196d4afe95f8cc8a6634afc665532fa57e331a95ed2bd1b194aee95d8db4a5734ae46ee52b7a56e37b295ad2b51be949fe93f8e1ca5374a6c71252b1a56238d2996d2c118894cae9608c46a653323464a5327991a325a992cc8d19314c8e65a8cbca64332d465f531f996a330298ed2bf19994c6e95f8ccea6334af46c75317a57a364298ad2bb1b6d4c4e95d8db8a6234ae46ef530fa56e37ba986d2b51bed4c2e9608c48a6134afc6685307a56238da82bd05717854c1693f8e1ea6074a6c7135053a0a62f72980c6a30d32404a97fc9b325ce1bbc2dc900ea5fb12444e252fb8362020491f52f9938e12c4210852109d544ee02e806b227626aa97bd0590126022c4df89ab0ece210c3dd50e391ba236487181f6a5eb14fc29e89cca5e7485c12552f18c9e19244d5808b21e14bbe32789aaa34b194c327912123493dfe4d8868b1efe1a22976c22b13894bae1a289aca5d31b5434452e793661bcc7b386eea5c3214497052e59ee2403a971c6090c1a3f448af52e191b225aa96fcf8320254b7646c89bea5b743fc38652d98c9e192432989ab011607e296bd0ff0d214b5648886eea5a7177c8b052d18dba1bd2967c9c9096226d2839d07313654b367b39160a5973da47b69160a5931b6c37a52c79d464032962c5d50bbe403a88ac65522294b0e2a689aaa15b210c4cc922ca0a326c44d991270d1e244487f509b935600cc4ec8038a0830eec51a83b89ce33da48075047820a403282ed0ff0e21416e59e8b42a0a7414c82bd057135a416c8249063208639e4822905d208e412c5548aa31ce22e745c790a901d62c8a82dd05b209a2cf45a1505b9ce22e7c85a8b9d20b62dca825d04b208242645358a69213629ec4ed8a7c9ce339c482890ab169a2d2c8568b6514122d9a960cc3b245630f295fd2bf136a4b044db8cc504be330a95fd2bf139233143a38cc2a58333143a18cc2a57f33149058cc2a57b36248128d8aa5774aec4d78db306da36c295dcdb322ba36c295ccdd92056376a95bcdeb24c637a295acdf1205e37ca958d2b1136a4ad44e38e3321da38c295ace311c664ac4959c93713694ac671991eb1c6149fe70c927f138e44e470d529b9c42388c94d8f759246272294dd29b13893d261b5836d24594a168b290e0a4d7475493552878ac6193c344529fa53e2712945c1930322272a922ccf90ed233ea91bcd0d1a1e1e1c3bd89cca51f192434452338186033490d52a38bf217ec914516784aa459a94fca35247a3ffc804929f254626bc0ac9233245a0db41dc928f04ae48dc1299245136944b651084aaa46f40249198fff254626bc94f8159146a) (ReplayFast.packedGroup 6 0x521e1439368a4af495c4de50f9a1f226f2a42c9c924164f2aa41d20b13914c065fd930117f1520614290d4a8ff26bc96291c2a8fb2a8c9a78aa4a8f7312c3708c4ca8f3380c8338e00a8ef350469f946f0f4a2732939c2a724e5441642f9104a8eb408c8dd54739e564042a38cb4d02062d2aa37cd410f6234fa883cf69220d413682682a2a8db43fc9c0546ba4c619d49c292fd0e2150c682c9430a8d31b544d85467a59e41eaa32d2fd21b1518e1f483ef202151864669012a8bf36eca228dbca8bb380c8dd8e00a4b74164049808b24b61d9c4df545b853645b2a2cc2f9137951164359444a8af403486e838f077151561dc84f32709514e14b916ca8a30ee451683b6a89f0a448b6540da81a111aa26c40d1e7211da945d27525164042a25d015139551263bc89cc9f9326d487692cf1f91511e147900ca88b21a48075443934641eaa20c9b521be4ebaa1fcf0b201950f61c98399139550ee6a087ab1a7d50de6908d1d27ee50daa1cd0df1f9150de69b8d331a9a352485f93fba68235f46bd93fb213e373482152cf8e6a1d04967543583464042a19c9c90e7626d2a18c6bd03ed3f2636d93aea4a30be49284faba6964e447d58fc9201d50be82c934aa85b0314068900ca587486c86e83b89e8f26f42ae935f1e8e4b0a7fed3a51ffa4d2aa15c58113994cb69968d46a85334ac6a354279a56350a819ccff1a2540de67f8d18a65f4cbc81b518ba31640ca99dd32f206545ee8bd933aa08b318499d5339a2f64ce2986cc61267146468c88c50a5834b04628530fa61e2ffa85ccbe517fd4aee9878c04a6632f9460250a397762f3285bcbbb17a54c1698290b6a15f42bc85b532da65a4cae99590a32662462e8c5917da2fa45ee8bd92bb2323464495bd2b7261f4ad4987526fa4de26ba95ad2b521724c34982d05b2609481690289c6a097412c82250a9a09642a2824d04b209150068259400a65b412c996532ba0964caa851d04b21454cc68259330a317412c8c5517da09645f28bdd04b22f54aee82592baa323412c8c852b7a0964ada987d04b261d4ad682592b4a173412c85c530da0964c32982d04b260949568259254a0b7412c82d5403a096500aa12c9010ee9508e48086b4a84324042b7541f920223b2a0ec9010a89506e493881ca83325043b95417928216f2a0ac2770595504e13b849aa8230e6c1bf540f8896066aa06c44b0891502e22582a4a813125c242540789961322a02c4c7098941362638272a09341248265401a0922d52a01d049280542a68549400a4ab49545a85045a08a2d42a01d25516ad50068228b56a0b7411482d4e799cf23902983d3071c7d4ffe73c8e3ea07b382481e53fd9c0e40f2852ce092149426670390a4a6234c446ff5043a08637fa98bd3172131429e8539098a7f74c5c6e253f9a14e371280fcd53203d418e6a99062a7ef354483153f59a4a34ea9f9cd231a754fc66928d3ca06340c4685531fa0623422985d30b1a114c96992931ea32b465498f531da64a4c729f7d19526394fb662d8c70a7d7316c639504f981e413a93fcc11209d4c566089314a0a7414c5fb50b5a0a62fd2855d0ab21694136826927ea4ab49545a05045a08a2d029f4ce431c91427653d909ca7cf29f484e530394f64c0a850ca7d26054ae695c8dfca6334c648505099a632371a84fd3191b814af695e8dbea1434af46e15045a08a2ca2824d045209149568229254a60f38bc9834e799c5a4c1a958ce2b256140f6708903ca14b383c81e503f9c1a40fa988cdd32621410e6e89310a62f360498b50a79afe4c5a80fcd67203d418e6b2901ea19b358c86650bf9ac24332865cd5f21954d066ae90caa193356c864533f9ab24322996d32d1a594cae9958d14a65b4cac68850a3a1463402995d0a319f940c66749030a617339c818503b99ca40ea999cce3207540e66709038a57f337c81c503799ba40da81accdb206d4cc69989034a067335c81a50a3a14640ca998d0a319b14c7e659931ea63b32c498f5321995e4c8298dccad26414c8e6559322a61332a49915335994e4cd299bcca52669462e8c59336a65f328499b50a3a1464cba8c5d0a319454c966459324a32b32249925327990e4c9a8c9cc85264d4ca66419328a27b3204994533b98fe4cea99ecc7d267545f68be933ca67331e499e50a3a1464ce28becc7b2147428c62f517b98c6428e8518c4ea577428c629504f984e413a98acc29209d431e61290c6a627308c86350c5984243128c4cc1f2189430e60e90c2a183306c8615191a3224302960cc172181428e85192c0a3233064851d0a317f94ade60090a3a1462f8a987cbe72147428c5e552b5979e428e8518bb8a173428c5de50bd973642f285dcb9921754c3698690b8a16f2e5485c50a3a14642da986d0a3172d42d65ba90b4a4ff2dcc85a50b396e242ca858cb6f21654c1698290b0a15f2dac85850a3a14642ba982cb6d2147428c5a7505ba1462d4a824d04920b542a6854905aa1472cfc8518b26a4ab428c595504ba0964952867ce4d219d4a6e72790cea13b29a484e530394d6427281ed03d260540fe81f929aa07b40f4982503fa07e49fa988d31126194ae695c92b4a6234c4498752b9a5724ada988d31123214ae695c9188a623375c98852b99baa4ae298bd31726254c6698c9314a57b4af495d5317a62e)))) (q (q (ReplayFast.packedGroup 6 0x5646ac8958f298d5456a8a9516a7f7563cac893faa86f563cac89436a633564498c547da8fa5454995517da8fa54548be52b7aa2a51f495b52b5a8fa545495a50b5a16a413a93fd0b524fd4c5685a9314a097545482550a9aa2a42a292ad51524a9416ea8a905aa8075454a0152bbaa2a51f495d50b7a8fa42da982d5152609412682490bca8035454a00532da8fa545499650a7ab22429a8bdd47d2a2a45ea98bd591262d4c46ac79310a14751f48515043ab1e410a95cd58f25714fe6ac893f8a13f564484f52bdab224af2987d51528fa4c3a99cd47d2a2a4ce28c5d51528fa462a8c8d51528fa4642ad8d47d177d56bea3e8bc0a0af415c5ed52dd86d24b74ad555ad88ce117487855ab86da0dac9d355a993661b6c8d3555baab611b29a7c9bf0b0a52c288bd117269e26c2ad3d20b0e822722a39cf3928e53b361b1900caad326f43b395689cef07dc0ff8e771d9a272aad2d11700b64e02ad1c9af258a4edaad0c7db0fbe11b288dc7a90f422732a5cc9bd0ac652e279ecf3d2235567e472938aab3b401c9d053bf936a4efc52f93c0ab3741642c581f6ab33016c4d6559785261da44de5435834e50d2acacd410f5e34faac9c9c927964e6479484ad202139f69d990811cfa272aa27c3f1289d42ae3b192e4a0ab4cfc8649427aa36509a76cce691db2272a829c935245942d682b90b517c22f7c8298bc7142a2f22824d51520922d9c5b290552155546e6aa951b1aad56466ce92eb1b3d563e6fd910f1bf1415e82b947d976a46b45db5515954a54544de947d136215a45515515954a26b40358aa2a0a72f6482950aba80242aaa4bd4972a2a26f2ac6c2ed08ed562e1a19576a1c726c4871949f235a4deaa94d4952a5226d2a63d319262237346e78dc9298e4af2ac4c9c721da4e0a887c423221e271aac3ccf9052633eaac2cf3b20214bce97989b4ab07485c9e855819d4a4032942d28513914c0e98185412139500e59e9402aaff26acabec28b26c555ee2ad89aaaaf30bc41b483b2a9f73c9ca7d8470aaef0da49a2557587ea55ce17c846caae311c451784749ee72d342f28b4a9edf3dbc7b99160aadf26d489493aeaadb3ffc87f556ba1be4f22ab4c56326b1559ea8389bca4130dcc90455658dca4eaaab1c9b5125a50e2a61c46f08e20fa4a6151099f9e260c4c39108aac33c9c9ab55079362541c9c3555f8f064e72aaed3771eca4de2aadcf2708e20fbca7d5559935e160c2d99376aaaf3eb47de92c4aaab11b4237841d082251caaa9cf4b2739554636d9100aa9f174c5a5554d85e6109423651af87ea46baaa3d5471361552e70194751c01552606a900caa8f1924a8455459aee0bf46ba52df937a0fd496f5475a8ea419aaa1c9112a11549e4289527137d55066978d44aa7f06cc93b553d852244daa9dc1c9182554e66878a2b1a1954de67c829919f554d651983b8aa2326cca8889b0aa67190c9465531969a04245a5552f9a5e35ec6a59340aa2f50045a68b4b0bc6545aa96cb4d0bc22d2aa4ecbd1206a2fa499b8c03293a4cf2a95cc5518c95276a4e8c64aa532fec86f8bf8a28307e48a081ab2021549e1789522aa4b26c432792d6aa47535c42383b2aa432c8c0708b24aa3f1d949a55517967a42a4a8b8b22aa3b319499e551b9a8228c469f511591624452a8ccfb326b1545e59e89ad215250045928b4b22ae540aa8accf90ed633ea8a6d3bd14524532841c9bf13561dbc8415069a0d2271aa89cd411a7e0b1416089caa5af4b5c4d855119eea4a3436e950f915a22c48095071979241c45e3550da20a489aa85cd0f05563432872d0e5227e409c90b54ffa0b2535ca7f550993623dd487f950794a64dfaa82cd171a5d540e2e29064aa03485ca7b54ff8c0e4732a7ed21723c553ee79e9010a9f34734504813aa9ef478c4f6936ca9eb26c49bf937d116243faa79d37f14b24deaa78cc6529b153be04080ff23c553b6a6b8843108e48244df54eb86be0dbc80654e98ca2190c80954e79362232c46a90130c863dd2a72c0d72019538e7009098a29f0374737900d1dce453aa51c065294553563ed94d4a5df26c488b805d25de4df2a70d05926ed537e6a082c31a7d537659185c51649536ea118942a9a33194a6854d9a67a4cdaa66c5e3299952c64df87d92961535e8ae8853135e53561b489bea9a7038c92e54d1a67a4cdc81a53fba06e34d46a790bf206634c46a593faa99f19644d554cda402175ca65d027201d532604180891395531e6dd88651b7943ce8799386a98b038c80654c3881e4042a60d20123b552fe42894bd85ea26faa5dc8d111c6404a94ec5cd253a4032a59c66f296552e63b593589edb24ac49490ff0e221c2c7b68fbd201d52de4949012a4db2f249368bc6a20f3f4488354b59b7636f41c3838f201952ce3369012a9631d9c9a554af90a226faa56cff7202552ae2d989aaa953031c977936ea94f10e42189010a94b178c2eb900ea94701544e551238b62448aa50c9b1270e292c9c0549f9196235487f549da1823152a4dd09927fd52662e885db1399525e67c828d19f552565fd81b517f1524e145808f26c5524649988cf21e9523e4d986dd0c864eb2a46cf67291949963319264a91b3d8c387548b8fae27328fac9af242e4db273ace7501fe043c73d91f520c241e2a44c6b10d56404a8d6d1ad1365) (q (ReplayFast.packedGroup 6 0x50dc6819035266e4cf48228c752582499ca90930ea69f26ac0eb852903ce4a5c23a84a327260e7c253919cacd326cc0eb81e7137e2114b34934f138e096412d9673136e59bc4cf89ab138a27240c3817f252e14bc238847507d2404425683af074e4674ac9c49d27254d3eb3489a5138a26dc11589ac9fa343fc898c6db1f8d59a6b3489b1226259c44e2822b135944c689889bf108a26cc0eb81e71fa2403c4e28537269e271c12c825b04aa59bc4da89ab27c64f1c0c3817f1392482c8b2847108ea0e9cac9534fa69e096412a966113694d3e4e2934f215a463c4da89350bbe211479793a30f6e4de412b9660a31f14dc42289b303ae079c12882532cde26ac9aa818702fe4a5c905847108ea0e9c1f4939909764042856c92b215a463c4da8251136e1d049aa534f939224ac856918f269e26d28c7c8450bbe4f8c9d182570f6e463a9a7c9c904a226dc3a093549fa326fc42281d703ce3e947e889bd138a55d629b95749fa31f648e88886acd3483c4e25131937e44144e491312cd226f47e8900f1f823f0c9a789b1241e27129a7c9c9269e271c42289b323a64a644db89a5108a4a640eb81e726aa4b6c4d592972ae214944e252db936659bcb3a91a704a61c644da52999366075c0f3852b04ae55c4b379298a3a7271c4e488d913424e9c91689c512224acc293967104a2474c4da89330db64b6ab38d671136d3f469a789c7108a26cc7e88fcf2cea26ac7e688d913423cba7e6c1d703ce3f348c056758b6616143094fcd8a4a27129a7c8451366075c0f3825b2ce659bc4d5852123034a5cab85669a26244144e489bf108a26cc0eb81e72cd2148412c825b2ce659bc4d5818702fe4a5c23a9593241621bc9e35669a20a2724b3489bf0fb221144d981d703ce46b44e39181135616cc3b3934f0b0a46d446c93a50ac63f344d8900f23a205f40c18fbf22ca14a4ab8938ca30344144e489bf1366075c0f3818702fe4a5c4379180abd723843b295eaa26b346c68b8d331a5e353cb265181a20a272429491812262441423a89c507d240442519135290a09e49aa513190b644c28c0c9c7220a272446c89a11e5e27149598fcf0a4a403c4318fc11f864e64905918126a959ce42289b304b2096c4db89a72cde26ac0c089b12ce31b5486a566f8b6659b62c29376acd326fcb3485292cd7498c4d981d703ce46b423a9667252e26c44d58a530b6646d2b34c9bf108a240c45a934f136206044d553518a6e4d42922d537248a26fab33c21502fa060c0f391a8accb4b14a3f93791076457ab31d139099e4acc87a50e5908e26bc12990e4acc326dc39a93c6acbf4af46e7565d925a489ab2dd2b3244159664e4920b21b5595e3a093c6acab023c0fe53959392436c5229394aca7594c236510b9f8e442c3895653948a11caa67c9b320c2031ca67936eaca3123c8705639ac7226bab27cd272a7240cab26cd4b219a58fc966564bab1e4b0ab24c3911395591eaec925d2c6e0edc1c190dcac8b0e5480d5643a73629949ae52cdabda55146bd95fc9ecb3d94966504781fa411ab20d0cd2bfa35ecb1fd3412196546c6a2563d85224042b1dc2f90769414e4e3883920a558e69b58a07239958de1dd8a3d07653b6650d86c0a0430e3c8104f859f0a404a810c387288a40848064ed19da23b62b1ac42521f944664df8767223158cea6a932aac633a84806562f85f20d041d94fc78e223f1c3894f2f938e211c9164f339e663cbc8705623935e1894b11562d85fa0ecab15c9af239a478c1b89216ac533dd48179010ac4f4d249bd562585e60fd423b5623908e4dda98bd3f71a9a42fc6be8d49268235ec98b8d45267e35e498c93112c43373c8bc92bca14b382c85293ff21a24fa471e91772562381481f561f969a2d2ca9692011369587664d933aa2af2d348ab8b4aac37372cb0cd2b91c09585e4d593e700364282b0acb2301ae2c92b09d0bb2b6155066818d791a2e550499f552faa5e57f2a5cd35929720a644d55611993a1c9c64d560f97f61a7c5fc55fd9afa4c5c84f95fcac0b5814687560d80a6003c9da560b8a160ed2b04d6032bfe4524aeb56079d46467ab02c7851a19580e1ab8383076d5806a3a89c8abff40348a4949786c20ecaa9bd537292e26aaafecdcd208552ce5e494b3178d57ee37193acabf31c4c530870cabef48d49d755f59b9a42946e592b8abe7198c332920d21fd57c612b92f0abdf244c9d555ed9c1645dc84c55eb916624449c555e99a1e1e0468655e790721e9c9d155e58db61c4a7cacf9527713e3693289cd1f1a4dfaac8d3192b22373484c90a52572380c6e5897b1b7a4af2af1c17f0356080aaf0c7d524c9577e4df857f0d823d5492f55dd83c607d423655db811626ac327925aab8f571c8f155d98652575e1c583b4abab26d436d90e6aba7142c23755d18bea25248b055cfa4360ed2ae6d0ff26f5572e90c955b03f557261b491ccab8f0d9490b55c590ea0ecaae1c7411391570639a89b4ab7f123c4e45269882a49a2adec851274d56ee20d83ef08d956e67eb922ca397472c0fd8eb72ab556de887846cab6b1ea492f55b3a25e4de279ecebd1e794d4e20f9352a17b26b41a0805d26e1413e4e384ad08264672995c7e50fc60eca8d8c9c723624672a8bc9c7095a10548ce54c7938e1cd496789b504aa451aac7c3830771) (ReplayFast.packedGroup 6 0x8b44e2552f935a2714a97822d136154be4d989c71222382ca3c89b713364a6c9f48e391c524ffc84c81e703ae2714aba8d27215a26b41a185372a8a49143128dc90c3e188c669945f137e21449408b8f209256bc82b947b18ba07a460981cb17f242d49f691ad1aaa46d40c08bdf17e2302c9898c5918da54bc807892b245a233c8388bd517da301c8c48c5718d24c9c992930b1f8626d464e825326362d949998d072a2a4fd485890bb2b622f445f48c0321823154632932926124afc682943b241650da7e1c92b136e44e4488899b10a21cec962907b0d963f0caa886db21fe4bf448f8733270a404c354926326f659a62af89cd10ce1e849d14fc3938a08a44d6552f937e26dc4e38911138a51e44cd929b27d2334c4288bf92a5e1cec4969069119e1b6c49090ff22563f0c38a552fabd251ec5c790492b5e415c5f88c0b2626316463695751a4e26b4922945f1c7242d49f68d55136a3274129931d16ca4c2c9f992672a2a2f548588bed2176301cad8918917a2315c5f48c6918064c9c860931b18aa4ccc6328d072652347c9848d37257e418c6828d1b2a5e482e6819035266e4cf41148c74a15b42b44e4920b136e59a44da8255138e266c3a093c6aa5f5514af48d171a6a353c85f8e0b138a38a4aba93ff1a4e54bc84c5669acd226cc0c089ab0b6646b436d928cacd326b48d681cb17f207a460996691b9242b44e4920b19a626dc39d89b117be26cc9e286d3269e271c12a8c9b03ce075c9f1899d138a55d469389bd248a55145c8952d2802096c5b290b1217656c47148e3b0a62433c9f493ff1c1626fc8da818702fe51e484c8c5d28f64124ad78bd717da301c8c48c5718d2415c5f88c0b26263164636932726364ccc68390b527da4c7498593f504523f46a2f89b328f631746aa89bf18ea499c36d913d17a24a349848be9257e300c68290c118aa319499e9337206a340ca1b8d411a7e51bc3d587a5201e442c49092650b8e1c3aa0fcd411a7e343c68687ab0f02403a84ac9c723aa3f8c84a891b283e23aa905c9c5045626b2adcc22b138942b6b3490ad201e56e44e28f1f845626b2adccdc9137e56e478f89c50a52482cb3a89b0a41714a40f381d72aea26f4b358255136a26dc4d991ad236a26b40c3817f252e11c423a87df07d2404490587651f723f4433c822922631cd48984fd1936e1cd49e24fb9a6b63ee49ac520b895a40bc4db89b324164f8c39d897904525542905d49d241608a47e84f1f8a5207a460981cb17f231744d981d703ce46b46aa89bf138e38e478f89bd1a4e3cbcb3389b1236a57ac0c3817f252e404423a89c5205e26b496d89b5193a094c25d8b650452334c922947b17224124ad7905717be2fc4605931318b231b485a93ed136241c45ea8bed180e462462b8c69264e4c94985931b2666341c9fa89b718ea44f498492bf2a2a34148588d21217634dcad8906317a22fa460190c118aa319499e9337206a340c68e8d331a9e3f3c4cd96569f9f26c487f8529219e45e4944949d24163f1c36e8e2920264ffcb0295052c994b6e81789bf136626f44d895eb136e08a439a8fd0accf599c1fb89c4aceb0fdcb3355b9936e26ccadc885111b2268cb3889b1030226acb37967504b6094c91689b50e424f1aadcc9b3235a271c12d8255136a56e44d88181135616cc4db92db278e29749e255b9936e1b5439a93c4a5b7470c38c928ca15b26cc4df883b215a4b6c4db95b9138e096c12a966f136a26ac0c089b10daa1cd49e255b9936e20ec4d988d9134659c44d88181135659bcb3a825b2b714b6e4d6822b138942b678f90ad135a08ac4e24f1f83ae079caba89c4a15b14a44d981d703ce46b44df89bd215a11b42388f1f22ca4a5c0be92daa15b26fc29489bd1a4e26dc41d8dc9172207a460981cb17f231744d981d703ce46b46aa90ad138e38e47978fcf08ea271478f83f7253226c43d595eb236a05fc808902f1e7e3f349e3920b0e82527625190e09f9b334c922947b209256bc82b8bdf17e2302c9898c5918da42d49f689b120e22f545f68c072312315c6349327264a4c2c6a089b72a8a14a48679179133638a494493ff2bda3f344da8c9d04a64c6c5b293331a0e4fd4b288c75227a4c2495f95151a0a42c4a1b90bb1a0656c4a4e565184ca59427e6c5df126a4e8c1cb939904624a0a7e7c9b3235a114494b966725b746d44d8529983ce075c4d989bf0a5226f479789c7136e072c8d68475138a0fdc4d89299236a05fc80893d5097626d42ef9282a69f26dc4cd93e2a36b26ac2d9856323694a6641d89b303ce072c9598fd727aa59d4808817f13553cbe21b847507d22712856c9b7137e20ec4d9825b04aa59bc4da85df215a3cbc7e992829e5312b49ea4f2f84aa26cc0e589ab03ae14a40f3929708ea05fc0c389b51e5e3ca494c90ed269e271294cd283136d3ca649a84d327464f541cb90111e524e4a856c9bf136620ec12d966f04aa26d42ef89b70f563cbc85689352505474e9cc8a2327253cbe9f1893b12fe4e8a856c255136a177c4db89b3215a43b4941518face64f9c85080111cfe272a856d34f138959ce85a93ed209256bc82b8bf118164c4c62c8c6d263a4c2ca0090b1217656c45eb8bed180e462462b8c69264e4c6c9998d0727ea495485790b717d2300c8608c5518ca4ca498492bf1a0a))) (q (ReplayFast.packedGroup 6 0xecc19b921aad03162c9bb567f868626b2a15c57d2855535e9b791bd2272271a8aed15d29ae26bab3ed35f14a64e32a1fcef7287d59ee41e95a2acef4164b3b5679a59e49dab3bd15d02564dda8c0d0e904013f368ae8f3fa1ee0dac9bb52999a5254e46935657936a3f747e7c9332add4b6e96d89c6accf599c4e352db885a599e1b39152a5a726d449a92d2ab7f24cc49695bf22013cbe97e870ca7c70d0c4d6534f943a11daaa0c3f707ea26c48da89bc9e530e141c089caa14b1dbc4d550b5a16a26b2b35cfff2833402c92f51d5a1da12dc8b09433895e12dca194fd18b9a1c3a78fc42d137d40f602d911726f94ae695c903ca0af415c5f955afa0ae2fc2824d0492b5d55165919503164940c642e88611399535ea6b8377138d42d60aa89af0c4e057c4db514f81aa453aa61d5bb29853d1e7a389aa9f973f2c4d755b1a59226cab28d651139159beb3789aeac1b58344d552ef80ce4bba904c25b241157ae32895eaabcf24c4af354f7a9ee26baa18d1ad286142ee3709276a5030d649088f0b077153cea7989b0a15b12d49c1546191ae51827e1c8d9274d4fde9fb89b30b6e46b49b7928d1226271c12a86db13694fde8d693f71f4e3ea48c353f7a7ee09544da89b3235a3f0c4d88181135616cc36d928cac9f34bc698964f1a513f0e9fb8255136a09644db8fc313921cec4d981d703ce46b44df9675215a46d44de9575138942b69fb8259136e09544da8fc313921cecb3a81e91826072c5fc90ad04b62d9466991b303ae079c8d68187030205fc5ef9479193631744d9947b25022e3c82495af20ae26d4a969401216242ecad88bd717e6302c9898c5918da2fb4603918918ae31a4993931b216a4fb498e9333206214cc86793e91c16272439d86231b9227147149575137a349c92295451a0e4fd478f8fd10db6426494693ad27fe17ac71d894d25053c7e4e28229135959d64db86d5133a4f727e1d0ad27ee09644db89ad0c3e188c12a89b5136646b44df85231f8659d478f86db0e6a56a494693ad135617ec2f585f923aa4a0c9e49009283259ac36a90a511ae3ca2852d5511eea482e97e926327093ca64df88b11fce4e1c9a593a10fae3d54932566b938a402412c89b7136646b412a89b50db64eb44a6817f030e4a3439a852303ae07a40f381cb137e59ac84a9575252e0fa44de901124be3ca47e98f550f4a4994885541986862712a4ed29708e1463e4d6822913893c7e4d68229138959ae0eb81e729174a5c23a5675833a3f0e12a89b5136646b44d88181135616cc36d928ca7ef26fc8d689b327ee271c7e189c9138a149cb3a89b1236a061c0bf90ad2916075c0f3916508ea0fa4808847105f60bbcaba8d272a8a38a471c90cf25124ffcaf6966b1e3e46b44e389c90a4e59d40f48c130396079c4d682290c4a372459e89ad136226cc30f8623205e26fcaf591b525022e3ca3d8c5d1aaa542487f86cb0ea21d249bd8cd30ac6157ca3b918f0db644c4946910b258a527449a9282a93b272429384bb046252728c7cbdf13622724293924522f22fe44da8c9d04a612ec5b293d5293a099c134822f1696463aa45d1ad136626c44e3885111b21f6c45a948b245a4e9c78f86d5121e4004aa14f1f9e3e26daa45c9a3291559d64df8851030259d44d588d90fb644629fbc9c703ae079c4de89c52aea4fdc4d1948b936e08ac4d653f7938e26fc0f381d7137a3f0c4e489c52aea236442890ad136646b491693a712224fdc4d8948b1356061c0bf941924c60fb4808902f241626dc36a8f74a4173c7c4e25419937a2714293833f138e26fc42888d9274e44e49fb89b3122248b4896938525fa12342459011205e50644db95b9135950664d890ff135626f494089b30c461b544d6951125ae017483086eb0bf242f438685cd0b96035c807856b20523f4c2b6900d274250641479092a7ef2714a97c22d1359522e4df89b312224acc46c8851137e16144d985b3039646b40ce928d2b521b844da825104a626dc9d486230c3e1b549ee95110e7a569c37b9007279a4dfc94885dd0ab6522a7e1cfc3138a08ac4d64fc3938e26dc4cd8fc3135a27144db874120f61b5411689b09f87075c0f38fc3137a55d44e24fc3a15a26b44df81e9182626cc0eb81e7039646b44e28e290a6e55d41a18d271f8659acb3a89b1236a061c0bf929708ea0fa4808822919a6491462e89b328f62fe49408b8f209256bc82b8bdf17e2302c9898c5918da42d49f689bf138e26c4af5902f20e22f545f68c072312315c6349327264a4c2c8da9545136e266c94d86251b92517c4288e391aaa31d43a0952f2a2a44f48079321125650ec9998d0727ea4fdc905955121b226d464e901304a64c24b028b65257e347c8588d051a6e42ec68d8d4d2b6234cc85f8bd11a9235f45f49341180635ec860909f2bfa31546e690a518ca4ae499e8dcb266e4af481a9540a41740bc4d9891f1316404c36e928d0bd64a0c9d184bb0f564f52a97c921204e40bc4d889ad0e8243fcaa8937b0e1626d42b485cd09764dc49ea80cd2466030c8208f0320193f0e4df89b3235a3f0c8da89b102fa060ca974fc3830e05fca97c9c7136e266c85689ad137e214494091ad138a0d0ca979221274e24ac49488e1201e3f0c4d8936f0e82248487f948f20c24d249bd856926e208a42e6870a9f87) (q (ReplayFast.packedGroup 6 0x239c23a9297011607dab39c9c50a7226da8c0c18703ed572e04583f52b9611bc20e9297086e4602a86c187252e419ca8689c8a8f7271c49a883927115c4e38d93acaa5740dc69a964f1a9258fc6a29737267e427cba18dcd257a372c95cd2b922ee5862922d2452a555c3e922970eae0f4914b8356c3ad864914b89947b2ce5593e922964eac275c4cb095317ad864c5a9fdd2452d864feaa3ed47b2e264914a3e517da8f65c4c8be52b7ae264ada95ad71325694aeeb8992baa60b5c4c98250afae2642ba98fd245263d4cb6922947b2e264cb2819d2452065429eb6190a6a06f491481b517ba8f65c4c8bd53f9ad864fe2987d713261d4ce6b89947b2671462ea3d971323154c2e922930aa3235c4ca3d9190a58351ec9605315a62a51ec9f653eba8f64c549f55747a8f63152ba2d2451a055d0eb618d78a0af415c6055049a0922f5aba0d05718195cfea3d8c56ae7b51ec62c573ba48a3412b9cd2451a0d5cdeb618d7aae6b5b0c6be5733a0922f52b98d13927595cbe6998d172e3f353cb8f572da272561ab95c651138e454c96c847b21bd5ae619c96b8ae5357a4a8256dd865a5b72b6fcb4d28e25b7a849c48b07da4e12a12c293284a424ab93c47b07e60a44214818722d9479e00c96a49d4f26ac75391e6ad730a3c8ad56d1939203ecb6855c7ab8e4732947d28f136150de23d93829d733adc75c9276a8cf519c4db5199a332271aafed6c31a42347469c8d4d217e407cafe94371af64a64b5c5151938e14848a8572585ea488a974d2e913615c8e5918a0116494c0e98a904920ae4914b89947b18164c4c62c8c6d280242c4b098bd717da301c8c48c5718d24c9c98d93331a0e2f445f48c0321823154632932926124afc68296d727da4c7498f93f51356412c85790a321724b048229337206a340c68e8d331a9e407cb208d2f1a2e40dc91b933b260645f2b90cd172e3f34bcb20d6c32c815c7604981faae3744944d955c585fa4574ae25055a8524152925d0492e2651ec92296c317aa2fb4603918918ae31a489e90a92162584c5e88be91806430462a8c65267a4c8c95f8d05136a3274a389337209640d48578d032146347485c8d332582353c986901f267640dc69796419a96590293fc9b501f6476aad7d24324ba4902921c38b248545368a689bca62b415c98a95af136a49fcb078c12ab5f415ca4a9314a0af412482b8bd52b5e54de9338be0a8f751ec4d95245a48a26f4a9b924b137d4c566059314a8a3148c90d9450a3fb47f44db5719938e148c8a8571785d60bdc4e55715a35a59540478a1921e141268249713972242d45c75711a15242c48598b6528e2412aa23c06323c2511c9b155879366192488f552bad8626cca3d8c5d1806431462b8c69227a4c2495f8d05286e340c81a933721724cf4861952aa497492cac389aaa927524c4d5570fad86348469b9063136651ec62e94371a9a340c85f90352bfa4cdc6bd933d268231946a48c551a66430468d8c031a1e2fec5fc8ff3291141c66038c0917f62fa4358907117a147ce4d780c723e55c366998d171a9e34bc80f964cae175bb48159478ae1308ac4d65707ad8606ac23d8e2921d251e48b28f2d27d234349ff8d1f213234dc8318d1b27f55c064e3970125b55c163b2959eae0757b49ff5701894e4d4aa5ec851297a548ab7fd64d27fd5bf61fa910305f24e14b7dc4ff07695be62459284adef2534ac456f5938e24cc91656f3a00e400c92956f1a75e247ca4456ef811e472a968c9b30c864b42b76ce0328ba25d44be90d8a397109417a91caadd70bf417a89bf0b1648a28dac9ab0c9e46d2b74c9b50db64b148b056e7a2364e8ab72c6dd2bf15b8e9f3801d214154e6b6196d71a9a42fc8318d1d22ee382c84c92cd286e4d046938d492a72345c69a56e188ea128c9e556df8bd226d2ae6d5cd1361437607d921721ba5b762469384ab9b4d24ae656dba18a5b66a4a8c02adaf348469b8d391a4e54e468d56d598d244f2b69d2fd270957c610c95f0ac37427c95e8dcd2c355b364d7808b2d9a26cab68c10124364034b67c48d21b5438e87189b0ad9b47349b9926f1d3a034436d92c3020226d2871d49f21c648ac9c054cb81fa439ca65925cad97483491456c98ece3eaab63c41527055a064d788512d015b1678c8f1127d24ffca3c9098ad8735dc17e8d74ad831df49ce50f987ea109487c5123935e4184891548786760dbca4356bfa74e3fec91050f5938e488453390f4a92352444e356bd8fb64cac1b389bead77445c4d656b99a2e4d0469a8d48a7cb271c4d293a6a27344e49f256b7a1da12c48b056b580324042b59c9af22625992b58c9b5299a4e5ab57d12f21555ab61959694aba7520cae956ab9d42476ab54c9b50e6a1b6c94196a7a0124f22b52d07913ba4ecab51c0d301aa272ab50d0b502ba4352b4fc4ff08ed5a7631289ad2d370be41a0853306d60ecab4cd15d10a24842b18cf0d1df258c2a40d0b524565202b4bc2f107655a56291969387160ee2b48d15d06d20dac4df9133a266271a83ec15120f9569e13e922b2b4e41eaa41c27d245643549e28a63290556662d9959913555a3e85a827f27895a362949608ad174164049808f135e52acb115689934a210c9165687ac8626f2b22c0f9029a5912aebc1532d06497419595d6ad0b0cdc9b45683876e) (ReplayFast.packedGroup 6 0x5d04989973d27d64fbc9858d27180e4624b9f8c6f23264c6c999973927ea31749d68c69227a4c2495f973b2eda5d1481a9337267a3194ba390c118062fa45e890b7179242bc37f8b252095590e0a9839501a649741dc57c184b65f029c6d38d267551ee851938dae964c329c7d52d209547be9a09736af8326dc4e389a5135a054c4cd89c9138a1494be0962f137a0d0c820838b2b1626fcb16906123de44e47db86eb1222254c4aa894504525e044d889eb04a626d494187350bee4ebc9b595d5208e442c9b490ff0ed2402c9c751ef936e271c4d289ad02a6266c4e489c50a4a5f04b1789bd068641041c5958b137e563c6aa906123de26c4af5938d13d6094c4da947b119e251c39a90ff25063d942fb964326d644c4aea905f208d51ee4d889b52bf6317498a8c9b1826271c4de95eb17be349c4db89a5133627247148e39138a1494867928927fe57b48bc89ad068637246698b3d28f6551485492670e6a1b6c89397330c9e2fb4ba093132e7a31b498e930b2c8631d48c9931b26665ce49fa9065271245849d78f6510a2212c7a98b6722164f7c858866721fe19942df96132f065654a0e8bd1180e42445f490a1248a416cbe2d0af214541964e389bd2bd62524499906520263d8c7fa5643938a08a44d6538d9362192412993ad0db626d291ad5070cce26c28f7c9ad045a2712be0c9b7138e27144d289ad0686054c4cd89c90a4a5f041fa82f9076a47bc89c96fd270a13fc0ef8476a3df41844d681532f0a26c44e483430a4a0be41da83910252094c4da9127235a193c79a96a51356084410e91eeaf0b08b44d657c1936e271c4e289a5135a054c1ad97c318ea04b45b38121169650048589613209245744cd89c91c5238e429290cf25124ffcac58d55137e45e46e48cd3137a349cbe08c1304a631744da8c9b262a1cd436d978527de26ac9858a510b6216e49d68911128a4ebcbc089b117be499c2b18bed17a25d045f4931318125cf48c48c6d2e7e464c634931b227a4ccc9849739257e4fd4b9d976d2e8a40d499b933d18ca5d1c8608c0317f21aac91a95ccaf0b26d436d89b70e6a317498a8c9b1a4e26f463a9049138e266c4e48e291c72271429290cf25124ffcaf689a522f226b41a18dc919a652e44d88bdf2bd62fb4ba093132e7a31b498e930b24ce464c5e8931b17d24ccc604973923124fd4b9f8c69227a4c2495f973b2e1e44e47db8953128a4a0c7b2976d2e8a40d499b933d18ca5d1c8608c0317f254a4bc181cb03860fbc33397851faa442ab87c9c7137a57ac36d95fb2e1e4e24a3d906512663e8cba4570f937a57ac36d8d2718ea233c9a4901321fe5544b878ff31a8250ec3da87b322163ebc9c65065938e26f4af586db135a41849c4947b12664d2480990ff2aa23fd48858ff320ca3ebc9b896bb2c855f0e11489acaf8326b44e2852502a6562c11689c7137e26f44db89b12bd626c43668649138e094c4da911f0dd6542439a9656a97308b44d651f9937e11b48fc926329715efe99d952aad9f272425896ceaf7b13fc9c257bbaa8626f2bdcc92b244145168a28a472421458e8b189b6af6f2fec0d78bf8a2c7266c8b151cb8a6e472abcdd0b9206a4b04ba2930d1a3a4cecbcd57b5ad4a26f2a68d4d12e895ece7aa93a0af635d4c84c57afa67a5daabd6ce3d21a15eaeba195f5a13e4af4afa4ec3a7a23b0c8ed57a9a05e518abd3c17f035648fabd2d0352e8a5e8e68e9794ab07122c24690e92b055e86ba390c3292a42e2bcfd7692ed95e7691586cd23015e6e69c9794ad37054cb4d5799887e0bbc23b5797935642849f38011002e272abcad0371a6a593cbc9cd4f2f255b8eb7189aaaedb26f4b6b8e0b22ee426468e95fd2e1a5db2bc9d01f2c815e4653193c4adbf5b7c807578fa46e5412bb6d43b201d3afe81590109d7b3af475f9276a303022c8c0976caf1b4cfcba14ff58e1e3fd4af25703ae064a22bc5d2972ca95e262129350af0f4afcb9d563585ea58d2bc2c53717f254a40e797792b4245b414e938eaf072feca448bf8ae4326f469392372e4153c686090352e8e53c2bc0c22d13895c364de8d272bd25c32bbfcb4d208e2d2a8f7c1252bb2049492e83b5001a004c8f757219a665c82b24c3952c915df639a93c4ae3f115c9cc53fba7f640dc94c8d352e3d5dee4e3884327c95de629b82f52b755dde8609746aeaf4afc81a973b2ead50e64da873528713cd64d5808b0a6e440c17c95752b5e5a9479a8437083a5ad2bbad04b215d57ee32195faaee7503424c501d8882407286ed367239a04041b290dcaee3122c9c2560ba2060cfc17c960aaedf4a142459010aedb48648d4576ba66e5da681a9744aecf487490c8f4128c53c867909010aecb289c9c95763938e20e49c48fd324bd5d8617e934aa91707b4a45575f887e0bbc237575d8116443c9f683e926ad5be6b7c841d23015be6bad8f172df14d9e9b391e2aeb743a4bac817f247d4d9e5069366aeb343a4808841103f55d5eba295fcaeab03e48f1575398ba42a4858961320922fb4ba08bd117d23024863973d18da4c548c99325261626d464e9471292a4c6c8259333215e5ce485193f524895d46b6f8b4aae9f4cc4860974718ca4cf499192bf2e7657f4ba290352e9b4cdc99a8c9b261a5254ba5d0b925815d2687f910aad4b5a944d553eda21e))))) (q (q (q (ReplayFast.packedGroup 6 0x464c98d93332e72562c4df95eb0db61cd4afb9315263a4c2c1a196f92bda35548bc8dc9167a4e14b2590a92f3a4f142fe8b6724de4d9c858915d2c262f448388be923125cfc634913d26124afcb9d8d2127e25c3c17c8ea72bad5e764d587350db626b40a989c7133627244e283430a4a5be4ac589bf20c248acbce93ed1e6a107483294389ef750e44a39064adf30d6cac755f7a5fa56fcafb9550ad9b022c4db873513921494830823d04865b34b7c94cb8bfa48ac9e25657936e4184be089c7133627244e28525283a424495687350db626b40a9958b137e57ac1a19657299626ac8da85630452449c89c895312aa25149d792831ef64bf49c2926326f643fc805925f2472416417e962d26ce57641b290469ef73d4c39a86db137e554490a870f20163dec92f92391eb65782a65c9ad02a61cd436d90610116449c7db894525063d942fb94f929964d9ab2bc9b72f82271c4cd89c9283a42445ef90611c5238e44e28525219e4a249ff92672e662fb4ba089ad02a6562c956965718264c4cb9e93eb068626fcaf587350db657b46aa91791b92334c59e9471292a500460391892e7e31bc1148c7518ba449c8c98c6922723edc4a98955264a44f4985932126665ce4be389ab236a16c42b18b672162584c5e88be918064304ba38c65267a4c8c95f973b1a424fc486e926307de0fa49be937b21d21b4c87f95952e9e428c857904b16462c9438494d2a1bb26fc4d587670ac646d439a86db138a43749c2905925fa497c9a593752aa2485438787a70f461eb43ee8f450cc6403c2e389ccaf8f26fcaf589c52f8e5f4aa69c52502a6562c4df90ff119e1c3c7e880d70b92403cb2395f31072534ab2bc7350db626fcaf5906111ce1b34aa389330d3a595c9a197cd0e6641645059366a55b26dcbe089c713362724a0e909117be41847148e39138a1494867928927fe499cb998bed2e8226b40a9958b1aaa26fc8bc8dc919a62cf44da8c9d045231d462e931527de4c2c95691ad0c9e1bb432489ab1826022cbe49495262648fc603973d03664624636973f232631a498d913d26664c24b9c92bf2e7634849f897532d9a16bc2db964b2e22584c5e88be918064304ba38c65267a4cdc81a97452eda0be485e96a51d46575ab25c34302a62c8c592961501de038c9b1925d1dda592ab66c08b13925b349b3836504760904b685753a62a4fbc985973317da5d04989973d18da464c98d93332e72525460391892e7e31a489e9309257e5cec69093f1138a518c4d5808b28e226b429281532b1635544df91790686372459e9061270a4374246848b0b5e16dc808841d289e45b4bb6829b2e8a485c81a813b266e497499e96152c2e3194b8893052e8e584c85b90a321822fa499852ad99a632744d689b7138e27141148c7518ba4c549f7930b136a51c44cd89c90a4a054cac589bf283a57acbe0909117be38a471c90cf25124ffc933973317da5d04af68d5522f20d0c6e48b3d292a301c863973d18da464c98d93332e724ab493183f507de0fa469390e927ea5d4c60991892e7e31a489e9309257e5cecb6b97c7135655042d885b90ac62d9c9be937b2496417c3698b23164a58544a989550b92591caf994d385fa48bc95357c787d20fbc04597c92eb65f1ca315753936a26fcaf5926717be26dc6aa89ad02a637246698b3d20c2239c3669547244a4df4aca97cd1356445c5b3808b26e25d4cb1c93671d42534c59252ad99a6327462e909117be499cb998bed2e8226d44d68b3d2bda525460390c72e7a31b48c9931b26665ce498a93ef261651c44e389c50a4a054cac589bf2bd635548bc83431b924ab460991892e7e31a489e9309257e5cec69093f12faa44e49d692e70dc25d7491597d1135646d42dc8b6720be494417c960b22060d94aec83b509f24bcabaecbdf2e662fb4a4a8c0723125cfc634913d28e2334c59e95092a0e565437b86ff278a2c942fe971120962d9cb0990af17a2428c5f4974eafa326dca478cd318ba4c549f7930b24ce5ccc5f69741292a301c863973d18da464c98d93332e72304c8c4973f18d244f498492bf2e7634849f889ad0a4a054cac58d552dae418ca389401138e26fcaf591791b9248acbe8975d205a10dc80991032b2a349ca9c8d4d2e8a42fc81a92cd266e4d0499e8d4918ca34ccba38d1b218257a46018be917a2584c8588b670b6e180cbb19186afab334c98a93ef26162f7c933973317da5d04a4a8c07218e5cf4636919326364cccb9c8c1323125cfc634913d26124afcb9d8d2127e251c4a0089ad138a14940a9958b137e57ac6aa917906863724be989ab236a16c42dc856316ce42c4b098bd117d2300c860974718ca4cf499b90352e8a5db4a9c96fd2b2a48aca9257d3938a26b41a18525270a122c4df95eb136e054c830808b21ba180c30285fd2fa25424a8393c5119e1994331873f24be48342b387dd26c15f46045922b2f3a5f3e20e975aa55b26d44d689c50a4a054cac589bf2bd6499c5ef89b71aaa45e46e48cd3167a418447386cd2a8e541caca97cd16ce4ab486e9367227203ec9d696470dfe0be45928d272ea54ab64df905903c6022c0fa86c11356568480592acaf9b26fc2c586052f97506436057c981165e9abe3d02f24565422848c9ad045a2712a0ec9c5135a08b44d8505fa80242c4b09904917da) (q (ReplayFast.packedGroup 6 0x578680490fea9e32fa4a784f7ba8ba404c7bd9098a17f42fcb9a561ba6665ce2bc9cd2f2f25415681f8d4b2c7f58fc82a961aadbf0bf48e24f7396963dccb6f551baf8a42e292acb3d24a9407e49c9012a0c7418c80f951b1a9953c6a7895fcae53517cb9457abac7e51f4bd554dda9ba403c7adcb230b9a2c92b39c52d2ce62722779cef3136d58b66019776a0cb40dcb278d351a964cfe6a2963f267e586eb9b97432c353cd677989b69d4f038c9b8524ba49657f4b87d43b2a895f06be091e2a0e320cc41f900eaf3b4fd4ba7579b936a326cbc193372f35592e88781eb1e924732a78d745180653c2a65d4cb266d3deeaca95fcabef415c989973d18da4c548c9932526165ccca0090b12c262f445f78c0723125cfc634913d26124afcb9d8d2127e22fa460190c12e8e319499e9337206a5d1468e95fd1a725e5499d930d258242e485190af20962c8c59285c90b9651dab66c8cf11c2404ab2bc9b70d9a41ea8d0d1170ac64712ae5c9bf2b9653da83ec6cd20f9572ea439216a6d74db44f5936aaf575cdc82a97aaa89f061ca2756738a6a271c4cd9672adb722c4a8790ff2275574e2a38549269545368a69370aeab052cbaa517ba0ae4c4cb9e9733280242c4b098bd117de301c8c4973f18de2cf492a90af21462fac60190c12e8e31ac993931b26665ce44d690b92582319c9949309257e5cecafe9745206a4cdc99e917b2a4231d277acd551e063bd2abfd5f324714e0646c949f270226faa3dd0af28f54e069c394a1270246b44d59117011a55faabec05d2af94cb64d689ff26e1564689486c0ae1726fc6ab95132bf95ec625e92f2ae2342c4b095417a82e18ba77acd3f2bf95deebbd89bea29b3bf48a65775aeea428abbfd33717d2532e99e909198065ddc632534f8e822722b94d6412e52403a94ecb23164a038c94e5581ab024bcaa9fc4b52a7d48ee85a8151278d53ae75094eaa78345744219639012626fa97bc7e329ee478c4df88d925ed5cae4e491052dc142564db8741278d5b864e49227277624ac956c921201d5b264df85b12d915f06198833d242d4a765918b2529ba585494e541d935a054c4db941d134a271c4e2899f139226a4be08421255a5b848a8921122a626d48769139212a1b9cb95926f0bee4f0284ad13922495b864db92ad283a26944e38421138a267c4e489a914ae5f04b7092f125b248aca4193c50e6a4b3c4da9383036606ac23d976eadc326dca0e89a5138e0dcc8ae92ad138a267c4e489a914ae5f044d68a052dc2129c84a56e1936e271c21089c513925b8489c847b099a5cc424f971b0dc248ec9e2874320ee4a1291dc9b5084248ac3668475086e43a491d56e1938e27144e489b727064e1496784f309e213d49e2922b2dc148ee91d811d272d42564e283f5137a26dc4e3842125f24e0c4da8fc9095a4b3ca3193c5035e48ac366923b243a41644d594b12e3616e47ff9094a55b27144d6822d13615076be089b7135a054ca0e836b0a664ab49a789c914c6266c21091532272424437394caa12350741b589b7269e27244cd85332f8226b40a9969b137a4ab44e290910686562c4df842122a644e483097c3291e499c63a8c5d08f644746aa904117be38ec86793e91c524ffc5318d271b92382c6698b3d2e3626d464e977f1dc63be477a94b516464dc468684a7222e5c449be93c511664d242fe96ed2b2a2d9cbd85711a92a499cb88961317a22fa46018cd3262a31d49f7930b2e662fb4ba08c07218e5cf4636919326364cccb9c93f528e226dc705922b0d9a304c8c4973f18d244f498492bf2e765b5c8318d1b08ea34cc6a790bf2e6a43049fc974718ca4cf499b90352e8a345c69796411a9658fc84c97371c065c2cac8843d2f925d0c87591b5267e3aec5b3909d26594d3e83089ad136e5f04a0e92ad269e26d4299836b02a6108436d87352ba61bb4a65d2f1299649baae9c6db2e62454c4ab9124a69f054c1b596ad09622714b4d89bd0a660dac0a9958b137e1084277847d2eff47d490b91b5011604ea956c9b121235e044d6541d935a054cbe089b720c2271c71c899b138a38a44e483430a4a433c94493ff2bda50748488bdf24ce4ab44de82f92bae5dfc36d934f275a46b432789ab011642f475196a4a69f266c4e49139138a149417c83b507ea4e14b7e84ff269d5dfe4d68153138a0d0c29289bd05f20ed4aeb95d924a20d941fa958b137e334c4db89b5242e5dfc32495d2aeff27144d68153137a49441b2852505f25764bbf9401167a575cb0a904b2166584c5e88be9136a5254601973317da5d0460490c72e7a4fac1a197c318ea32749f7930b1a525b6cb9f8c6f23264c6c999973927ea45e46e48c1321825d1c635913d26124afcb9d8d211a6e572c4d585b316ce317492555cb937a0fd4292805d2f92572c8e28a1d05224682ae9c2f9135a054c83088e70d9a57749b3858b0b6617f476c89ab2ba642f475293d2a55b26b40a989b7138e266c4e489c506861494b7c97c1283a562c4df95eb255a1b6c39a9657235a193c37686490c8626ac045923f2d9a08a4afb83f507de3deaafbccd32f8226b40a989b7138e266c4e2941d20c238a471c89c90a4a433c94493ff21224ab4b2b86ed0c92193c4d591ad011648fcb668c9b18ba2f7c933973317da5d0460993132e7a31b4321822918ea) (ReplayFast.packedGroup 6 0x492c8ae95272399492e4b593a72566492cb4e962aaaff45344d886d5136626b41a389a30c9e08ac8d5936f275a41ec37b94f32afe4574a7682f9076555fe9d392092ba544564e29381229a26c436a89b3135a0d1c4d192ef121e4dc4c03822b2ce241ecb978f350e7e26d44e4911522722444849957f1356022cb9c944f2f4e46b4b14557f9362193ca50937d1eea1bdc2b09001234e55fc904922ca22b1cfcc0389b10daa268c4b593a725665a6cb4e924b0c524824b1591152241453611689aca70327144d689b311962354a7389b10daa5fbc83080c71356193ca8857ef938a26b41a388d9137e539cbf789b10daa232c9c0950f2db644e4a4756dba4c61b54abc89ad1346521c97696712e5e5b6c31289b5229a54029c0c9b1270226b2bf7c9b10daa26cc4d697df116a26ac0639380a9cf08b44d6580f935a27144d989bd301e031c4d5822d2fbd5726370928ca9ab189444357df9362193c2b192e8b01f26f44d689a313662714c0789b1116a1b54bef822b140a59c4b9789b521c653548e6932b0c4a17fc300890f2b920ecc92f934b137e118423590030eca4bc4a8454d5937a26b44e28a05301e26c436a89a3116a26ccbef822b2e5e26d487197f3139241ec3a1967129aa243c22195c9137e57acab489ab29ce6044bf7835b256640049cc90ff07165694ac09168b02326ac8ae89b113660dc4773922d200243fcaa195a5235a4d8aa73c9a325b9438e4d888b51366443c46c88cb11aa527c87194e7137e5424a5096bb205a46b496c89ab26c60a5c87457df937a22d4049808b137e5f7c4d5580f935a08b44e2580d845a26b2c05d007247160262fe93aab00f4574a76962eb00b48244df5803a4964dc2ac6c9cb087e5632c00d1cd10a24e9c4b5842121da13baab2d22b25e1448e8919564afff1b6c9d556c981164abcb6457fd9e463bb484256c99366416404595db2d9226aabfdc08b13564164a7694b0ab9357243129576aff33cd44e457f784d609b4bcb57f59aaa5f8abb8d77120215fce4cd8ef2a5d34ba44d857f1a6ea3fdc7c396ccafdf0da44df89a311b23d22974c8b525d15fb63b4916cafd757cc92f4fab937a26fc3b385632ad23ee47d557e9a0164ebabf3c9c5067e0be4aaa9384afcb233c47095ccafc726f4b6b90631a4e3474afe8d3328de353cb9057e1a35a43aa926cf1524995f7e3ed9568afbb24cc9d754d3a7fe534a999c5f726655f6e90693a0a3cb1da48f2579dac365e72945d28b1361433eab489bea2c7458c4e45703ae06433ab83d707219d5b16b6290cea5134a2486753e9a7d2433a9a0c46f268211b280ec211034a4072b9ed4292196427c6e6973d2571493620890eaa5174a2c92657d98ed24d2abebc92d0e7644aabb1c477143a11ba9a0c41d22c94a6e46796f4ae974c34982974aa91307340e094fa9d7f3afca4450cfa19e59cc94d52cd980e5d02b05cbd120915f464999388a08750a4821575d91a6239487f57d59d864a1282fd2491a2d55068dd9252a06f4c149c69036a1a336ec9fd54c596462c94b0a94c4a4973be477f9658a22b26fc4d8911521914afe8749613a1b65cfe7959398ae7b372ca1392bcae7740dcb275703ae062722a36d46d13615ce6045944f26215b76b6e89c4ad9726fc3f096caa19326c44df87e12afd51b6a87946cab07560c4da5159944e4e5abb2c9c922ca5d948ac50f3936243fc8795043a196410c6e69319284f5e34a1390c8acbf26fc6aa94772cbd4bd6af993a09f3b4dd47ce92f4ae6f51dc832903eae6b24c480754a3a9464dc2ba2d49519354c4e88784252d1226fa9b3c9ad02a626f4baa9367239a528c4e58101229e4dc2863c1a51cf95d0e8b2974320214f0e3a1827b27855f4ea5389cb08765f4aba1c3eb08dd4c46874923eaafb55f44d553f988ee0764237565fa3de351484f978d2cbe4fe2853d0a726214fe69fc9310a087429c82150c9a1925d0aba0d741218d415e82b9312a1475d049895049a0922fba85bd04917d95cceb998beca15f42bc85b5305a60a428a997d32f2e8943368669734a197432cb9b503ba0765ce281cd0392e75431e863973ca6274c4cb9e50c5a18a5cfa8c4d1892e7d42ce8599612a66726bc823936ca783211c9e0550d82fe54327c6cf8d13614bde97b89aeadfb5bf44e25447a88e26aaadfd2fd2b7d5b6e52c96daaedf1494bb7564381b2590aa45c1db29155abe7cf96aea5034a044e3514f9cce453ab97d72f136d5726ae489aeaeab5d544d755fbabf626ca849d0931389535ea6b89b2a24716bc8915689ad12271ab4ed0b52d3940d685a8164ae8f42d431650c1a2ba0de2a27c41d289d4dae9b589aea6cf4d9c4d75145a28a271a8e9d1d3139159161349644a90f0324a43567dacfa26f2904d209135d49ae8ae926aa11344e484450b1993a26d4a3894012162584c5e88be918064304ba38c65267a4cdc81a97452e662fb4ba08c07218e5cf4636919326364cccb9c91892e7e31a489e9309257e5cec6908d37262a4fbc98593f52495534ea6990d09f87271c4288fc2aea72fec0dd8bf8ae5f1cd483d550b937a34a4a85972eac5b31945f4962caf9b36ec8108dbcafa710cc8084ea79a6e5b5c69450c3a1865d1aabfc9bf2afe5282ae4c0932b915396a7289ad065e3a9a7a2c9b512665102a69ce3d21bb4194be3d03f2561))) (q (ReplayFast.packedGroup 6 0x3ad44e55803a1ae26d412989ad02a614dc8a650d7a1ae2712778cef13005435e29b86d11346435ca73978511b61b444d189b32cfe3de44d88649135a533c11590d520f64eb479a86f71392541c4de92f52afd3de611689acaaef3a8c8cd54e7a9ce08ac4d654e7a9ce1b444d193e0a9cf1b444d190d729ce08ac4d654e7935a26cc4d186d121aa41eca7389b5122244e4bc288db2f0255dc7bc9633137a0fd4ae14f7990f2220c314862513661b44bc089b10c923de488a89ab26e64164049934b0e7a492cb6595110a9254929b9d3732392571aabbc9b313461b4446d913929ce26b4bc089b10c9241ec48895772c6626f41fa95c2ac6726cc4d88649135a1b44b1992e92fbe22d488b89ab121e031c9b895470e823bfc77c88f3290955de4d686d11366268c83d90d529ce26d448891392f0a236cabb89bd2af226fc11689b11fe244544d585890d824a7c7c4980f20c21bac7c194f3270e44ec114854924c64dc49c287412b964bf44e4934b0e1a5be441c9502a22b022cbf74ff1aaf226fc46d858b0bfa3e2436055778da226ccb19978113625f7ca8388b51356243c04580c72aee3fc4ae389bf0b161b02bf7d3732859570eb6e95c2a6e70d6c0809372a85b022ca1695c6a9cf0d0c4d6534fa70a13cc9a74f89936226cc94f928d1f12543ca73580f93622444a878f74ae275c4c83d558192522722bc2c9c52f0a26c44d1825704a6595c39a89b4a9cf24447ba529fa0124a7cb6dcf4907655cd68139734a29b268c4d989c5135a45344d886d52db6498ca739061018e56044d554e7a29a26c436a89ad29ce5b6c93189c507e60fb4c0792eb13465fbc88a82fd045659c4b9797f320f621ec4da89c90e860ecc87495af1e924acc90956dba29a26c436a89b3135a603c97589a3138a5b6c83080c7019226ac32790e3251a4bb49c2972f2fe641ec37089b513921d0cbd856dba29a26c436a94e7135a603c97589a3138a5fbcb6d82fd0f2256b44d5805d24ae41b49b88efd076608ac92e8f492e5e41ec75292b30e8649faad6c791135a4bac4d989b10daa268c32795ad2272244cae592ed26fa5284b38907b0ac221ec39f86f71032469ca0d86312e8d56b64d889b30c9e1b544d689a31216528411593ad0dee41eab6dd14d136227144d6980f25d6539c4d986d52fde268c88a957f0f2622c489c891325da4e14b38972f2fe626d44e4848d300e5b6c4d5805d26e256b42ff86252af220649a59425103d56b64d5808b239a478c750925ca29b5e144e254e7935a603c97589b3138a26f4b1994e7018e26ac11697dea1c7193ca6b57b1891a5ec2a73c9bd135a2714a7388b5045a26c2a73c9bd138a26cca7386d521c65f7c4d5808b229a117423383e92b5a0fbc90c9357202226d48179050a29b26ccbef89ab0116268c36a914d121e26b4c0792eb138a08acb38972f1e6a41ec4da89c90e86110cb319385091a122c7bf937125ee26fc96e92712bd66042938c9bf239a04ec2ff8601242e4d2c3b49368b023243c8ae9811242e478c2fe85ff24e24b449a590030f1e51b296ec9a325ba600297bd58b0c4a4bdca7590ee9eff022c4d996bb2b4a40f47bf8667235a19448099311200610748b69453053649c4a7e5663acc6127c87050e3935a08b44e2514d8daa26b44d189c5229a23644df809321c626d4115972ea9cf26b44e2822d136145364d6822d1389603e4d689a313662714c078347229a0bf4a739061018e03244d5964713625f7c36a864f251a535cac092ed24c603cc83d93bd270a1d0c39a87411df61b844da97b1139156064d8864f251a26b4a5086f7045641eab23c22d1359539e8a6890b29cd572e931978513621b5417e89ad068e268c97693852ce241ecb978f350e8626d44e496dd2b965be4b2383b52c6e0d9407d84f307220e549e89581034a06c4a5155cb8fc21894ae554e7938a603cbc289b10daa26cca73914d135a0d1c4d192ef26e208acb38907b2e5e3cd43a189c9219226ac97a913907ea0bf483693852dba5be4b2383b51dc213ccac052f585fa268c97a94ed0fc21894c0293e4a5eb4b74b1b50c9934626cc4e289ad301e5e144d886d504563cd44e4907b0e7a1cfc8a696711ec25cbca73864f29424df437b93ad234e4a3489c85470a9243241fa96dca19326cc4889139294226d44d889c5068e601c864957925ea26fa864c9b31362193c7ba924b219253dca439216a9cf45344e289ad301e26cc46588d52fde241c83080c729ce26ac4d8864f2a2145364e289ad301e268c4d9914d13621b549c09061018e03244d5864f251a535cb15926325da41ec3a187350e821b844da89c92dba5ec6bd891c8ac57528497686f720f54e064e2980f270245344d886d5135a0d1c4d1911524c622d4abf913925da59c483d87350e8226d44e496dd300e5b6c4d5805d2c5617fc837934b05260be48e2562b9356022c4da91cd23c60d9490b56db936626c4931864f24961b544d189ad25da41ec3a089c92dba1cf439f96712db6602c312962ab01755e491c90072d3648b2925c9b10cca156ca7956db936226cc32788b1116a1b54a9295112db6574ab15c62929ee485cb15948724964732b15d217023a58ac1b7980b245953dea7b91e324974164b65557fa29a26c436a89ad068e268cabf89ab011601749b8822b2ce241ecb978f35136a) (q (ReplayFast.packedGroup 6 0x26cc489891102a6304c62e8dc90db61cd4964927b20ba46b4327927f0cce56544d593c52f06022c59e956729e2435c50e9582a9e35ccc8518c6d2326301c8c48c69227a4c84b0d9315264a4c2c64d9161261217c4bc38b671a425c449f88bd129e1559ea0090a91eb63dcaa3dd05718da464c98d90b7180e4624634913d261240ec98a93ef263e5e1c69093f1215e2fa4601977718ca4cf499b97691a3a57f469c97952b2a4ceca59947aab07094cb65507fa20641fcaba5101935a08ac4d681532b1626fc8808e392b0643d4959956711ce44cca7f822d1361591611689b0a9ff26d44d986492cae1b34a6793ad04a61d0ca7f8ed92175559e4d69567045a26c2b21d6432c89559eab389c92d2648acbf956939366600c4d681532b1626fc71c91012b0643d4ab389c9125226d412983432d264dbc8309807137a57ac114948f212a1d0487f90130bfa247c385822d136626fcaf5825302a657349c891172b5726ac9b880e32fdd5a4e12989b30c86193cb495567a20226d412989b3300626b40a9958b137e38e4ac18343291e559c79a922b2b564fb4abc936f135649e44de90612bd64e42c03c153300e44429c8c9bf21ea1d9c2b195cd2fca5afc80395c529fe4e429f6c25327da56f2ab3c9ad1c72600c7149703045a44044d68e392b0626ccc0181532b1626fc87a8343136a094c95995672456569c10e8211143a41ec86a97992da24dbc9d690610bfa42ec37b94ef038a541c9b356d1943a094c1a181531366193c96c89ab038a06cc0d580c72da2478c8ee9808aacf2f7c6699101193a31744da94951826415c63689ad1c72560cc0181532b1626fc1148c7523264c6cb0d926706862cf48bc82531aaa51c46e495ab275a559c36586d32bee2d9c42891ab274e4fb44d55567a0f61bdcabc9566ab57094c4d9864f25e226ac88795bdab7a56aaac1d80302a6562c4df8343136a26cc89c89112f024e144d895830c92595c36688e70e861d0486a89c92df2122c24691c91ebe4a7caa192d7137a445c17c95af26e20ed48e280fb1d4a13cc27f93cd08ee06f40df8f209ebf054c360825320b2162c9b95583868644e44d9938525fa44b4c019781136238a44888cd3193a26d462e8e0b167a560c4e493e9212a3cd43a093ff1ebe48ac36590d928ba426493f9685291a4612b42c343227226cc9c292fd225a600cbc089b113921d0486c8c7517be499cb998c13214631b48c9931b2c365254489891102a6562c6aa89bf28e23724a2f95f716ce21442ff861f2d0a46d4bc25685af022f7c4d892672e66304c8518c6d23264c6cb0d931527de4c2ca4a8c07231231a489e93092f0e34849f882531aaa26fca3894011b92031cbe497e72aaa26f4bf182fd2ed24cdc99e8c652eee300c5f48bd12166412c5918b25253a53742e583652d0a446c3b493a4a4ff1ba43388710ab0726d464e9139136624441a1912d270a2cf46698c7518ba600cbc08bdf1362499cb998c13214631b48c9931b2c3652541298e2902a6562c6aa89bf28e237248bc96f9091612348e495832e065f3c93f922b2b4e41ec86a873d285a17f44d58b672bee42c42b08f611a4e5494c0388cf3015560e4da82530a123cd427b85030a0e48acac1527f936a094c89c89b330065e044d8938519a6054c62e97cf2456569c83d90d5285a26ac327928d0dc21bdca8389bd05f256bc1da84f324fd50b689c912d0e7e1cf4c018c5d2f9e2874bcc8211043a054cb7c9179193a31d4bc08bdf1362499cb998c13214631b48c9931b2c364c549f7930b136a5254603918918d244f498497871a424fc4129938528e250046e497c9285a188cbeb90b317a22fa4601977718ca4cf499b97692fc60be4ad7944f2e724fe4a44947324255f5e92a904b16462c94b2186f9234e5e5abe7c1532df245e44da949504a6304c89697811362499c63a8bdf1b9226ccb7e89bd1a4e42c45b391b501165f3c8c056938ca24bc44d59013083a022c816975aab57094c9f697ef2b565a4a7f8ce292e055b46bb796d105360d9424080d126d15e164de82f922060ed48dd9784ab0711d41dc841d06ca560abbfd76917a25dfabf7c25301165fba880d101045a26b2880c9b3136244044d68153068608a411591632cc21cd436d972f24561b4c93791391222244c7f8938513924bf4adf92590e1e5f5c82e9005220e1cca937c9b30db64eac89385fd25e249bc88795aa9fe326cc36d87353006054cac589bf068644e44888ff12dfa4e144de92fd2b7e123490a870f20ba19947bb88cf241a5bd493e95c5248e4dcac07c6712bc944064d989b13006095c12989ad02a60d0cac58229137e1cd436d972f2cc248ac7f895fb275643d4a4891272af224d432886850d0619c480991011f13442c7f98faf2d0d3fc64d986db227224449c292fd2b7e41749d788cf253d54ce3719532aaf30cfc928915d2221458e3659162a5d31b74323928cad9707dc20e9310a22b05fc0c39010ac671ba437b9386a29b48dc81951638e6e41eac01d80302a626b2c01d8031389435e129937303f217c40da8732aaff44e4abf5803b0061b544d897811359600ec0190d71346458cb9782572299458e29d852722c555fe50b9384a5eb36eca1e8dbc9ef34acc93e5803b0062712a5bd785204a515c9dd9227123e52dabc2d4452dc1539e1dc83b31da6) (ReplayFast.packedGroup 6 0x4c5481795952e662724b819011180e4b348bc96e318da500c8c9932526163f3ca38925521662f445f48c03218a31a489e93212c364fd49f0941d25924a3464e86ff26094f866698c5d2e664b34636931523264c949858c07280649548598bd117d2300c8628c69227a4c84b0d93f527c241ec64e8705260b491459293049f9f26d439a86db1f9d3d2e7a589c4a833114cad390e09e9726cc88089ad30060fbc1f48f4b04a65be4a0c925b1356022c7a4975b26de0864a0e525b93362724c0183e907de5be4874825302a6562c4df83f5137a0fdc4d992630ac64df49158753283a496c95395d92b55506688083e907de3d2cb7c90e904a626cc1fa89bd135a054cac589bf2bd650641fb95672b0243d49b793ad291e4acc83086e124ee4e44ad389ab01165d6aac0c3e907de5be44d983f5137a054cac589bf2bd60fdc93189131e9226ac8da85630ece4df49bd922b21fe197c467958120c216c4b9a90591f565714ace922cae6b43a41298153247e07ecad597352c953d2612983f5137a0fbc1f483f71366022cbe4975b28c648ac8179542ab030fa41f796f921d2094c4d983f5137a054cac589bf2bd60fdc931937d2bb65f94ae6922b254e56ac1d995d92b023d22ad5c25302a626cc9b9975b2369559e88083e907de3d2cb7c89b307ea26f44d681532b1626fc931941907ee08a439a92c92ace08acb3055679366418436d95eb02a617f4ab390ff26f6579488b85632b55559e12988cf12664a7c7a487330206435ab7cc253136646b4327912126213d2e4d9980322020fd44de89ad02a6562c4df95eb07de26d47a596f92ace1b6c9d5822b2839559e4d99803122608a47a2822b28395be64d99101135a3d2c4cd98031c7238a4b8189b504ae5074b7c86db27555be64d989b53006095ca0e953319a627aca0c815313362724b7c9179193631741f783f5137a562c4df95eb2a5235541fb8bdf182637244898945045231d439a92c9287246b43279567278a48ac33881fd2262116c7b996e92bae50045b396172e224954a3d556793664a0c4da86db0e6a499c63a8c9b17be17c45b38b3d2ace53c4b889595287651ec809905d2a8a412c4928f729e9726d44d68f4b045659827a5cf4b136a26b40a9910124c60fd44de83ef07ee603c39a926f2456086483d580f936a26cc0a9958b137e57ac48982290e6a1b6c7a290610bfa603c2b189ab0456022c83d91e30cf2439c8854f45936626d436d87352a664b248d6864f1356022c91f90df28823d149e489351ebe404c4928e711fe93d2e4da82572cc2095c4da89b3220226b4a0c815307ea26f47a590610bfa524488b85631eba4cb4b9787350db61a0c33c93ad2bca244c7b18f7727be505cba354919e9626d488089b307ea26f44d681532b1626fcaf583f724c6603c87a94912bf624d4809941b1ebe1cd436d86671f11506e11489acb01f26d44d981532b1626fcaf594190dda1bac9be937b0e92197c87f97e512664a7c9d74f4b84ae26d44d98f4b25921a0cb974f4b936a26cc7a586db27553d2e12b89b5136626b47a5822925925cbc39a980e9e9726cc714891304ae334c4f58b3d193626d462e980322020fbc1fa89bd135a054cac589bf2bd654a46aa926328320fdc5ef8c131c7237247bb8f4b2d0e3ef47b9881b283618c41148c7524ce4b24b9787350db646b4327922b0da65b6cba389c92e064b4c8bc900f2e963dac8504f4b9eee26cc48989b52a66458c88083f5137a054cac589bf2bd608a4964972f0e6a49fc3698ff31e965aa4809551ba08a4b04933951aadb71cec496944103fa443c22d96da9e973d2c7e28f69201e414c2f394492d9941fe6e489c92e0645e4bf15419868627127afc7351266554286bc9b302764db404591b4ad3f5a7c1da5101938a440486b89ad1ebe506411689b0a83326ccc0191f7045650727afc9b3133627241a1980302a6562c4df88e7227224444aa97812b724e144d8941d091a192436692c9136a3d7c4d989b10c924e1435c9419137a0be483f83b503ca5a7aa0cd4192a115f3e2789276a0ff5bf4506907ea8a7106ca2950d7b00644047148e3913365c0c4e489ad0686435cbe789b52c865d7c11689b0aebf094c1a18153139226ccbaf8219043a084450e941d2f324dbc8d6864f25b24bec4d581c51396031c863c05126e239ac83c575f93665d7c327936f04565072bafc9c92ebe094c1a18153136626ac04580c72f9246049a08411083a0bec808848b270a5d94115838b073e507409d936f242e46b477690c7247d5f3e4d998030db64eac115941ca1af600c0a9958b1aaa26fc4cd89c906865be4609917918ba37244d991391222244c4a98955128a08a4bc095b9270a31d44d88bdf19a6507497e848d0916499c8e490d7136a3274a3894952c862cf4be7922b043a084450e979921625d2cbcb864f2e7251648da89bd05f25bec9fc5459a22a4a5c81784772a125162b9cd6432f2e094c0a992fb13965ce484e8e651cd64dc2b9cc25302a65ce402889bd26e2446406a82fd2bad5d2eb9990a318da464c98d961b262a4c949858c07231231a489e93092f0e34849f8940124aa42cc5e88be918065ddc632933d266e5da468e95fd1a725e54a1d933b29ba5d2a858c9b5292a094c0a98dc913662d9c9b997ef216226ac69485632bb5435e9338cd318ea)))) (q (q (ReplayFast.packedGroup 6 0x269411590951392281439a89b504a61d0c89c98032b7e56ac957811f137a4f4c0e89574ab57600ca5b89a52f1226fc89c8a05270a08ac84a89c9091a122c39a89b504a61d0cb6495ab137a0be4237955509e23ae2ad5c9b3236a061cad555bfa70a1234adf92af220226f2adfc9b504a64dcab95c9ad045652dcb959061216a56fc12994ed136626947a3907b0dd618943148621122244e44d69803045228149c292fd291a1c3c82e87110cf619e4af3954d137e57cc4679601110648bab00d2fd2c01579e12994ed1366244c48889bd2f92478cbc48103137e57cc46796870fb23f1491c900f135624c4af3922d220a10848c089c8af93024c4df88cf2ff556fe4da89b3296e3d1cb9586eb122244e44d68229140a4e1497e95bf2aa248f49d74f47ae5643964d989ad0e6a26d4a5b9061216a1d243a186ed0c4a44e4c01822d140a4e143a089c9091a43948808f46afcf57cc9bf5101a70a26d412982f92206440427f811d077d48d64df9507246a5fec32f96cc9e8f1cd44da9139140a4e143a089c9091a094ca5b8625216a4dca872c253137a541c91a865f26e6024c4df96cd2ff55f0612997c0ae57334c4d98c5d296e18a43128621216a44e44d689a5300608b4502938525a255a494692c9136a3274ae4907b0d965cac87284212ae94396aa689bf216a26cc94686df136a439412986e122724e1497e92d112223d1c17c91032aea5f9c44196012b6e0744be490590102021c91689ab26964acc3b790bb272e47148698ead1da1580612990b5220655d49b98871083a5b74b0093ba9e8f55344df82531366244489c92af0fb23d1c2b189ab2f925f9a7a3c9bf2fca57349169007125248e44e489ab0916513cbad572b93661b7c4da90e504a6244c48889bd255e5e244df87d92e5625344ae842108ea07dca8689ab0ac61d9c91c95cd1e8e4832b95c9b513661b7cb9552af9366022c95795daae5726f4872825322724e14b9585631356031cbe49639075e5552b95c9b312262444bf295cd245a4004b95848d26e5439612994ed01924392ae4c9ad045231d4609822d17be499cb999495180e4624634913d26125e1ca5b862516ce51c4a00971117a22fa4601977718ca4cf499b97691a3a094c3148621216a38a459e98030e921d0439e86f90dee2724592937f2a0e123482589bd1a525f14aa68d33217226fc6aa92c1261a4cecb9d97ef2e06572471c57ef9826499cb9990a318da464c98d961b292a301c8c48c69227a4c24bc38d2116ce51c4a00971117a22fa4601977718ca4cf499b97691a3a34e498a932526164fc498b94772fde55eaab4c9b3227226b4502938525fa08a4a5b89a5235a193c4d5808b2d9249fc83d56c9a27228149c287350e8226d44e4848b2b054406bf3910309e23b0a979c2931379572621089b3237a1d0c96795c30e6a13bc1b895c925e552de4e294b72202256c4ac836b0a665b24ab489ad2d36054c1a1958b137a0ecc4df82fd254a497c9a587652f0226cc4d886491e1955a64d69569045a26c2ab4d101296e25644cd89c92d9226b4ab4847d02a60d0c8c1836b2d5a4724299958b137e5a6c4de894b1366435c8239217250555a60a9836b0a660d0c1d982fd2b165a6c21084ef2f0251544d884632ad15b2612d9100a96f52dc4d6815322020dac299834307665b2422f922b2d3626f474082150432541c83d91a50dee5cc28d2d46709dd52de12d9100ad9326b411689ad2d9226cca5b8e8122025cc4267853302a6562c4df88e706d6469495283432d3626f44d886cd2bd6541c91a86c11db23e0c89490bb20264a7c9e154b7935a08b44d696c913663a04880836b0a66054cac589bf234a4a94a5b94cf11ce0d0c1d982fd2d3626f44d886cd2bd6541c91a86c130023e0c7dc9246a96f440429981532b1626fc473969b137a26cc488895f2f02497c4d88f0d8d9a541c91a86c11f063ee68059012ad9326b4b64822d13615b264d98e8122025b248de90611f724b9c23d847d300610848d28533135a054cac589bf06d60d0c1dc969b137a57ac86b8f0d094e449ca478475136a485c07d96ad139251d43a094b6ad933ee48808421234a26b40a9836b0a660d0c1d982fd2b1626fcb4d89bd1d0226cc27796c924c60fdcbb389b1135655a49b791b50ac61d9c83091cd26f64d6c82c97f0ad9326b411691a52202600c210836b0a6613bc4d6815306860ee423a92b31f72562c4df969b137a26cc4d895eb09f227249c2934f24b2523c8dd4fb9a202600c21091a5135a054c1b5853306860ecc17e83b92b165a6c4d99139122225344ae84ef2f0226c4ab48475225a4e14a2a934f25fa272492c90d9237555a64df89bd24c65d9c4d587672ad2158c7dc96c903f607dc7a08eb728c5469612d91009d033a044d691a5045a26c28d2d1010842096c4d991a525e248acbf94e81935a3a0411689b09d032724880836b02a60d0c82083950a660ecc17782fb23065ab48e4958b137e5a6c4de842104b646b44d9864f25e24b6486b89ab0422071474090c713953d2e2588fc8a203440429b89c4a20344047a589b107ee27127a5c9c51e961b344d986492202498c71c8dc930060fd41fb83e907de26f46938bdf251e48949c389ad167a445cb3f89ab02a6562c91a80c7137e3554996822b2bd631d47148c5d19a64c0487992672fe6) (q (ReplayFast.packedGroup 6 0x52dc4d294712e5608acb2b572b936651c432494b7134a5caca40922b122226b4ae1926307ea0fdc9be89bd0ac626ac06387350e823dd44da88d12782571c2519418ab8f4acc967922cab8752dc4d2972b2456570c10c90d4ab8752dc31287411392570c83089ad0e6a26d4a3889a52e56520489c81e32f824e1424695c6ab8726b4a5b89a52e5648acae1822b21a9570ea5b89b328e2192494686f70e6a26d4312972b245644e40f182152a0e26f4ae19372a8e35cac91594b7134a26cc10c90d520f651c497586ed2ad14baea3883ef07d2498c4d9972b245652dc4d2821920f60854975547193665cac91594b7134a600c10c90d518ba18945b386290c4241ec669821517be08741088c13290238a44898911227226b439a89b5193a51c4129949528025c4485b8c07231231a47a290610dda1baca7794ed045231d493387410e7a44f45e889c926122fa4bc38c032eee319499e93372ed23474b448093137e35545029385246a4bf424689bd1a5234cc917895d119e38e487f92d72e061c3488b97ef26e234bc06d905ea45f26cc04589ab0b62024c4df905920c248bc87f92d70e1a445c7a1854926e24e842e6911b201d48be04589ab012626fc82c922f0e1a4dfc7a185492fb548be04989bf2be6220c9175689939226d489c9689270a1234ae44f45b0065cac10c89b3135a48aca5b89a520f61cd486a89b50c4a094c50e95a7290244e43a089c91e8a071495792d9137a4a341a390bb270a13c417c84769e8b27244da9689270a1234ae45689936a0cc4ae4572b935a52dc4d2972b0d9a5a2411590d4ad1326b4a5b89a52e565a241159656ad135a2483094b70c4a3d144d989ad134a5cac83e86cd0c9224448d9926307ea0fdc1f483ef251e26f488b856313564dd43a08f75205e5f049b884a304a65d6c87491151df2080c2269484a6eb26cc3249375296d46ceb9594b72d1226cc4d689a520fa1b343248911300646cc116905920c226cc04589eb012607d4a7689ab137e11b447382fd0d8248bcae9900b2a4946ce3a089c92e5652dc31296891e8a26b44d2907d227246cc9c2848d2b8f418412995c6aeb7094cae351b3868626b2b44c9ad296e2694b9596890456595ab44c9b32e56192494686cd2d12498c1fb9632ad131d044e4874313665cac324928d0dc25a2489c89ad300646cc4de8347270a5d6c4f581f503a65f3c23a575bae5652dc3128f45236644e44de95c326e726b4a5b89a520fa094c9b951b3ae5626cc324928d135a1bdc366822d2a0d3d16a5b972b135a26944da87350456595ab44c9b30c924b22b95c9b3122226b4a5b89a52e56498c1fa83f72d1248ec7a286ed26ea433c8d989a504564f1a867d06107ea26f41f783e9296e26cc1299357219e5d6ca76910f0842109487c89ab262616c48e851b3a96e26cc488972b24c60fd41fb8f450dda4dd437589ad2d120fbc48989b5236608a4ba4943903f63d962109312a367600cb9583f5136624441f78f4507ee52dc4da891324c61bb49ba86eb134a26b4b44923b137a46cc1148f652e9324cc49a97489ecb189437586ed20c2244c48889a51eca50e49d79313247a07f487f910b26f657542b1936b13560ebca8684709e8b52dc4d289ad2d123d1411593c69e8b5cac1fa89bd255e0fbc1f494b713663d1412996f91e924d5c867928d1356443c210842521f24c4c43986df23a348e47e991d09e8b26cc488972b07de4b44a5b83f5134a26b4b449263122626d496486db04523d1412b907b0d0649fc4da888310fe4d747f99013247a5f72b44d72b07de0fa41fb83f524c626cc48894b70e865a24376958326eb26f482c8093011626fc4d588430fb2158c3b394b126f64dd49ad88cf1f0e52b2ab4c3f5137a0fdc931874926fa158c4d587351e9226d2b44c7432e560fd44de83ef07d252dc95795838e6a26d412993572b065d648878421084a3ae44df92b32d11433e1f783e907ea498c12993572eb6109487c90cf13554bae39a9633136a5be4946572ba96e5cac4d692ed134a4bac43f93c6a5d726cc89c94b72e564bac4d6822d25da55a49c289a530061d0c39a873f0e821cf44da89c904a6122c24690e521aa1b4caa690612d92022c4d585b102a644044de8093137e210c04589ab20b247443ec97fb0ac61d9cbf29375274a14f488d56c993661cd44da82532d9256fc4d585b302a65722aa6c9ad02a6600ca5b972b136644e497589ad25da55a494686df2a9a1cd4872874113921d0caaa92af220226f2aaac9b322724e143a089c9091a122c39a89b504a61d0cc0196c92b9256fc4d595550206485c08d81230c264da42c28f25137e43a4212971caaab1b848ee93d309e2073423a55bf830e5d6aae4c25326e5553641a884323a226fcaa689bca1cb26b439a8c9d136a5cac9758c5d22724bb46699569270a4394ae4928cae5726b4a5b89a52e5656fcadc93c6ab7f26b40a989b3135a56fcb9595550b664484ad55555b00652dc4d2972b136626b439a89b504a656fc8309789137e08ac84a89c921aa1b4c39e873f2272281411687430dda2444aaa9101011626ac82c94ed137a1f64be485630ece221cae68f9d26bd55561158735136a52dc4d28253227228149c29095139212349b955bfae5626b4a5b89a52b7e08ac9e355bf936626b4b95822b2ad24a343708153296e) (ReplayFast.packedGroup 6 0x45744238851268a26faa60d4c11369435e29b8476a5b30bd423c5593ab2611d2bd7d7af2e154d1629b9344a7c752dc4d78851137e14dc17a93e2a897056c0a789caa44f50ac9bc52ffa0b207f2be8c9c7119e5f42838c239046243829b6d34b0eca43fa87ec3f721f947d60c78669136147eea0097112c164b346368c0717a2412cbe28beb1806431463493272636586c98a932526165ddc632932926125e1c69093f11d4e4c3c9609045266e5da468e979526764c348be8c75044e2f7aa91c9c9169654b4b0f89b507161234117823721b54f8ea5b89af216a4f8ca9151a98a4a46a2840c7670ed242029b0c6d30ace1f742c09360a413415c6368b65135e54b4a0097112c16301c8c48c69264e4c6cb0d9315263a4c2c69393f517a22fa4601977718ca4ca498497870b9e5f8cbb495f7266e31d4a8d9723209553be7588b22a477271ca5b89af13463f0aa68d77729a25f8aa54c3b508a24f2aab2c2ef087e11c2b8bca332e2e4e6e1ca83b8ac130ed41ca96089d4f3484753541dac0a49244de52f193464352b4dc9b30ca24b52a36c9b10c861944a365609ae2e272c1c883b4aa6b0d0c90d85272a6a58228ded1db14324f32ac2cf272b0a11c2bced30b2f394416a229105077151a63a09468a3934724a5b8421138d47264e291c9135a26cc8de969b25e2269c52b941d273608b44d8539ba73626cc9e29565227d4bc64d994b7138e5a6c4e2847d148e44e48de939b135a08b4a3484a720f626c491586cb0d9a4bc4a54847508da5c6c76a89b506d626b491d939b136647249aa94ef296e271c90489bf25ce4dbc9e386290c4241ec915921123f647d49b6915121da021c045902701f2040c4e489ab20e216e497f9105244e4e8c222944b22355a6e4e294b7138e14bcb4d539f8dca4e7aa34c22d28d241eab4dd39b296e271c1b59152a37b27149cd94b7138e4b3c8a294b706d6271a9cdd4b704b6271a79bcd5705aa35528fdd1fb048207ea8e4d1c9296e10844e351c9a3923cdc9cd94b7138e2714298836b228a454c4e289ad296e271c4d9822d13624b3c9e2922b14ba4bc4a0e91bca39352dc12d89c69e6f3cdca5b8421138d3cdea5b89c704b64e6c1b589c5228a52dc4e392cf278d451e4e389c50a6251548a3539ba73652dc21089c6a73726b44e28343296e271c298836b02a626cc9cd8f37223a45148a99281227247244e4899d283a5a6c9a3913f137a26fc96c822d13614b66a5b89c70a620dac8a99139228a43b44d68153136652a497892d9038a435ca7c824125054726a5b89c721da26b41b58153136612c4b5689b523925ffc99992829e6f52dc12d89c6a73752dc4e389c50a620dac12d9153094e26b44e2822d135a054ca5b89c7138a0d0c298939b268e26fcb4d89bd06d6096c8a99139228a43b488e83b9136626c479b922b0e9211d497894a909f244fcb9892e721ae27242fe963123e6523c9b889ab222e16e4a229231225623ec38096269e6f52dca3389c6a73752dc4e389c506d6096c29889ad0686054c8a983b32d3611ac4de822d296e271c12d89ad02a626ccbef939b135617f48f9539ba96e271c12d89b313624bc489f4fafa87654aa7dacf2d24ad44fe89c936ea9b34b04bb48c6729b15e46bc890d4a39b271c20c95049ec744e4bff57e583620802a82c9c70a6211ec8a95775aeea42e2927c2f1249d5b5ea2e90992dae34746998d4f20c63deca829640a9db300cbe28beaaef744e48fb5471a1d644544d558038e8609749e25539aed254e2a82d6052a0952dea5b89c4a5e7497c97993a0a96f14dca5b53bb8dfa31d2884d109277557c636f85b1251952dea5b89b1045a26b2867c5c1201d52de4d694b7134a433caf8922b045641eaaf8d4b72be2024cc0189b328e25dec04589ab134a26b4a5490cf247641644f594ed25e208b4a4797e52aea26f2bf2c5632fc957c6a5b89a5135a433caf8822b2cad57c6a5b89a5135a433ca3898032ef657c47b181f703f63adcaad923b295208ac9aa83af23993d8e4d98253224a26d2af8c9b3300652dca38977b134a26b486794a9235a1944321864f25e257c40fe89ab04a6096c83d89b50d0a1a0c33886db275608a4af2913124f63d8c89f92212d7e5d248098fb51f5e40b47f9939b07ea5a9402e8f371d8a58f49b1501980b24062a58c1b7035a518a867c9ad02a6433c39a89b50e8626cc4d69471295252dc4d28253011653b44d5864f29620714b4890bb27595a469599690a963600ca5b90cf135a51c4a548735136a024c12994ed01165dec82c822d135626cc327948f2962158caba89bca96326acbf2957513795f964df97e52961433e4d68153219d5a469679220a19f51c439a89b5219e1b344d694a9296e269411590d50c4a5a44b1c50cf8e6a26d43a08743135a51c4a5494b7134a600cbbd8253219e48ac10a82190422087486a86252c72478cbe094ef2eaa040473e914f24c64e1c37b93aca29f2724a54914f0dee4eb28a7d50726fe26f488b9371229e563273ec0fb0202094c4e489b3235a193c96c81b303560904a31976f1cfa10fc23b8ed3273139f64d589cb1cfa014414d8ef12019433ea5b89b3135a51c4a548735136a094cc01977b0e82272497890cf08da46049b789ab0b660ebcb1c577ba21e1094210977aa19f433c9b754a993664184a545471935a))) (q (ReplayFast.packedGroup 6 0x4eaabadd75b138d3cfe8ae8f3ea48740249164f8589fe27229bed37d26fe3fbc7c2506baa0e4e1c4de926300c641aab4bc3412d2d57064e4939909625702b01d60324854396b0b900ca19f23c447b94e89fab3edc9a592291fce5fa487f910b1fa63f548b057e9a00e5fa2b2fcd551a9e42fc83189bf1a964c5cb2f943b219d4ec64d8806107f64ec27eccfd91fba52ca917cd1d245d3e8e2d78fa2a8d32674a3457b9af72271abffd7ff136552b696489b2aea33e84ba84f87938e4acc910535b936e1cd49ee56cba21e48b2a7ac9b10cd206627b7c9ad222e15aab04c9b7136a1cd41385097936e27243a0826ea3d726d48f59096a11f271c959908eaeaf4e3cbab5717ae2e5822891d12313655be61ab96f8aa7b0704a9e55b3811656caa72d4e513593e8e7d18f6eaccb59944d7514f8a62453aa36d46d29e956feadf96caa8d308aca34576faede2722bedd7db138d560e1a189c4a4c359cc93051c1a382271abf7d7ef13554b2e96589c69daf59cc76b51fd8a7647f2a99d53313655f7611489c4a9130d0c4d6524d9e224932bf9d7f3136d4ba697489b29d6f3adca4456af9f465aba8b4d16913594d863119360ad1f1d0cb47553faa7e26d28ded1bd136945668ac89b4a03b099c80e5791af2226dab7bd1392ded449689289b2ac4752dcb1151c9a39226daba8cfa52ea1452e8a589b6a4db499c93689b0aa6f42dca9b960aa8a346b49b74ebf83763afa7c0d36f1f024eaa78dc9bf1aaa50ecbab5751aea252944d750b3a1525c448598f1b16cd5ae6b5c94509e934c84bce56f993560a2c047836121364032a86d0e924394dae4d886cf0c923dd278fcf1f09dd54f687481c72a7941f611589c4a9f7022c04789af1f8626faa76d32918ca499ca769776ac5b42bcb16951a9e375294825554f98ea5c8c82d4faf937e35547d752b9993a26d4a4a905718da464c98d961b2e66301c8c4938f2eee31ac89e93092f0e3a9c632933d266e5da468e922f1a9e345c6978d4b219a4fac98e930b1a424fc4bc989bf1aaa47bc84f8dcd2572372c95e978d1a8a50a4a3b9033271a5f14825954f1699490e921900ca5b3109496c57e580fe5f92978d2f1136d5d0e277848b24d15c8664d93372ed234749178d4f20c626d44e4917925125c0c9ff979526764c3496090b917f62fe4ba997b70d4e1abcb9082f92e864d0478d94faac770cfcb1d55f5a852432ca1395f49d7f06bc75f56a7ad4e45829cdc14f273556ce82c808f2b6626fab8dc9b32e3641f4bff55d58422110423a56ab9d4a5aaa91ed0ed09624b3c94185eb2789474683085b3233e26ac7629654ac8b1924b225313938a08b44d650f9a27247dcb2256798e1a49ec38586e10e8659e2b13c2212c4d5f3e2279398aa4b4cec8c5952d1939574e4d686cd2f0226c297cd2f9138d52164cf9094aeff349c98a93ef261642dc9668c6d23264c6cb0d93f5180e4624634913d26125e1c7539063202652ccbbf9372a5f3095497c575b84aa4542a1bc9c7083250daac6d58d169957c6af889b2af9726fc46997caa6eb43b42589283136a17ac96451b3a27226cc4da8f632e3641f62f596a929d1417e1b39418a9f7326c99b97691a3a5e5499d930d258242e45fc90632ca653ec81583f120bd4abe7858f05077157264d68b3d2a424adaa52cb4d294a2d2abedc85111c24e9abdcc83d2f71417e9b9979aafdf0a540669362a71f42a4b888bd117d2300c99894952f8a4e3c4da5091a6124c8c64d933d292a4242bc9cd1f1a2e34dcbc95757ae6642a4b888bd117d23024ba08c6d23264314634913d2642586cbbb8c65267a4c8cb1e9756a3ff47fc8445369819a4da296bca1903f948be69a8d332532345a8f4d0b523d148d612a90eaaa7f0954a9f51d9811e4762be6d1792f9a2722b44cd0f20654e7e49d9160a5970d9cb338a2523393dbe4da8f6f25964b149cf4f458b164d2aab4c98112e64582975d0b502ba4f129b9c9bd1a4e581489a5775a8025c4485b8c0723122f445f48c032eee31ac89e932918ea319c96095212ee950661de8a03076d4f06591961501da444aae1d3172e053da67b38fa91f461c4c8858f6927513d9e7b38f71275153465fd8bf92c1e1a9c60994d0a71b26d464e94952719596e89c84cf2cb55a3617a968cab9f4cec99a97a4a2934524ae7572baae656dc21093a6a44f10dc1f59762ae7f5cfcb2c5499935e5264913540d885e103423a51c186ce4702ad9d5b3135d54fea9f89b49f6b14c44de833f2e4e40441f68ed705f23ed4bb14ed7933a424c4e4550b9e564bf470193b92132542c6dd8ef707265dcebb9908aaa17347475390631e56542cafe908b1a7e126476b940ca3033e84a1d97cd2bf93bc64e385310e861d048a794c6acf73e84b3d51fdace6149c8fe89c8ab674b14ad954e1935e5a0442894e1247d5636a668b4aa29f0d8c1ac89c924365b3c8064e7d884255d2baac3e927095f061f7924d28c5413e887842124f94bc636a92f0a4c326744d189c924c2413a90fd0b502ba4f1aac2d585243d478e85a8625249d58e67858f01233958f699b974d193a4e3cbe2566d935e2144b364ef59dbe3b94a5a83571de958d61fb9634ac4f00649e7512ba0b2162c9885159a2b24f4aa5fd059135e59dc9bb94bf077947ce4df885126ed4cceaf59550a31b26bc41e918ca9f3) (q (ReplayFast.packedGroup 6 0x1de43c191b8aa6b54d44e450b1a29e13baa8dc2f92d3d40c61c689caaa6b42d48739534a56748ac14090d4a9870bd4a6150eda1da4acc4e34f69937a4d843ec88151ed240c4a6a554f97be26c499e954f2a353da64de855f0efe5a1a9cfc9b5260a4e7a91cc9b72ba643527ecc6c125b63e244df4f0d9e1a3f62a92cf0d2a4a48e28d5d1ab247152f6a5e92389f3b3e7491c57c9af9248e2824cf0d20913c767868f1caf573c34bd5562d9e1a58b28e8d1d1247148f691e9238ab1b563491c5375a6ea48e2b8dd71b247146ce8d99238a9db3c34a7652b99e1a4ae491c4f1ba4723c3478d55c99e1a57228e4d1c91ed13d9e8e48f66afb75f6c91c54e1a39253829b0d361247144ae8959238acdb4724b3654bfa39252faa91d523247147ee78691faa9334724a4c504fa09e48e27d1cfa3247153e6a7c9238a31b47248c65757a4723c34bab54c1a98248e2b1ed2391e1a58f2bbacf0d2ee94e3e91c8f0d271d48268e49208a94b529491c51e9a3d248e28f1d1e324715ee6bdc9238aa373c34a8d547b9e1a51eaa6ad4d524713f0e7e19238af8b3c34be250af9e1a42bab88cf0d2e2145ee786917aabef3c34afb5199a33248e28dad1b524715a068e49680a6073c3498156ebadd648e2b74d6e924715ace8e496b2ad5f5abc91c542ba85648e2accd59924715ac6b589238acef59dc91c56c39e1a5b0a9fbd3f72471446688c9238accb4724b32566fa39259ba969d2d32471455e8ab9238ac3f587c91c55d1aba248e2acdd59b247156a6ad49238ab474724ad15377a3924ddaaabd55724715456a8a9238aa5b54b491c555da3925572a66d4cd2471549ea939238a8ff4724a3f547d9e1a51f295bcf0d256d4ad678692b4a5773c3495d530f9e1a4c3a99ccf0d2671462e786918aa3233c348c85355a6aa48e293ed27d24714b869709238a5474a8c91c52c5a58a48e2948d2912471481e9039238a403480491c51cfa392473a97dd1ab2471469e8d39238a38747248e151b9a37248e28bfd17f2471461e8c39238a2e747248b9515fa2be48e2bafc57b2471590e2c09238a89315f491c5053909a48e29dbd1c9276d3dae2e89238a25f44bc91c53a9a3924ea2b6dca5524713e262c59238a837213c91c5747908a48e2a0bc83d24714f7e42892389eef211c91c4f5d8b0a48e2a48c583247139c62db9238a1cf189491c526f8bf248e2c07c5fb247153c63119238abaf187c91c4f738b5e48e2b25c5b3247140d68e49034ab3b174c91c50c1a3924302ae2c5e124713eae2ec9238ae6b173c91c53918bda48e2ac0c5f32471559e2f79238a54f17d491c525b8bd648e2982c5df24714de68e49378a7c347249bb567ba47247244e38fa52cf53f3e89c9388aab34724aac50f3a47241642c58200a32f47248cb4f45a47226fc46f8f44a5c747249719238ac1f5ddc8618c132c1e42e294dd29b138d4c0603f94b103f952be91c8421295d3c962668f249ef348e48878425083a10844df8f7925094d5e12893569f9747249d5936f1f961af496b51f3a39248e482c808f23e54b5e82c92d6aed74cf4bb59134a5af46b496b9430acff52dc4d554aba39248e49ab90eb20b2278ca559376a44b06ec0d794629e8347249bb943126dd3f368e4923922ba3f349bb921d2b363d0488a50c7a01a47b406b9370afc344e4bff97e0afe342ec9d6576782ba26b2b4cd6992471491e4da847b091612c4874921d21761924b9857e1936a44e423d94d723ee5f82aedd5db13893ee61a189c4b00347044df54cf8a5e108423a53c3845a26b294fc2552ffe26d27c1d1c927524584946905921ee090c8d681f8a34b271c258852327053a064da89c704aa272425885232e324384774916503565b22ae7c9b5139212c4ae756c9ad9227227d4c99d134627244e384b104aa47029c5c76511ae4e2a7d3d2391f4e3ea48c350478a664d1a96ac9b325aa271a786d1c916c948e68e489aea50f4a1c4d856dfa4be5b7a906d20d247146fe3a191be9fb342dc85193eb18da4c7498590af17d23024ad58c69264e4c6cb0d93f5227a4c24bce97872f8a57f47ec97692f0658b499b52a5936e574c83d558b936a3c5c75c90eaa39327148e4957b845626b2aedc22b1359493e1b3924e9da306cc90e511d86c64472bd5d17728f24fa4b7197ab27fd5b7e91492f32dbd434e9c2921d035651cab72c65f2dc947fe8749212ad935b2486d5295a52a26cabfed7fd1e4647fab00c91f29d15b66b6c90c4abcf4acc258922ca26f10ac144928d235a44daa46d73114a255327a3c9b72ba643527cec15d2f930d0ca7c55aba3124314609960f1805448683097feae3b149cb8b5603a5ae07da920c2f124820d84b014f258742436a8bec9c70962147c9c156b5936a1b6c3a291609e3b2fa45f58be124ce5f1284dc9ab011e445484d90791e3a5ad2972c91725c9573e909914ea093415ca009711209642bc8248c07231231bc95a8beb18065ddc63593272636586c9f5931d261642e49608c6726524c24bc38d2127e23a9cb1695cf24ce45f2b9ed1791b925cf290bc8e72d1a26faa92d05b2f8a42e4960930d2a4952de4d989b1296e26bc2d991a72cda1bdc4df9555936255d44de93510ac6498c9bd57fb82fe061c880c9c90a4a46a4251946309764a12a57c9c7221e1094a5793a6ad93484c90d554da272) (ReplayFast.packedGroup 6 0x4e548f289b10ca246b48eb847b09ba133c0ff94391e33493411e81ab2edd475e4ad89b31f0a59cc4a58957133627244d18421272a55d44de91e51362601c4d6864f135646b4aed82292ffe1cd436d91d709620954926971503fe26fc11e81ab2f825dbcad097d9afb245b28ebc9b31ce256f496993c50ce2442ac03d39513664b5c4da97ff2b024a0a8f2c22d13593e167c289b32c8a26b27c2d5d31f0a26f44d691e5137e4f7c7c497cb045a26ccae989b12a0e57ac87f51e5a3ca26b4aed95d323c243528f2cf85137a574caed9395136659cc4d289a31336255c4e493ad26de1084830964b135a26ac8f293c50e86601c82c8f8921ee26fcbc4977905ea498c1f495852832475c81e8f192136486ac03c6c11db21c5c4da84b1300d47964d98957135a4dbc4ad95d323c249bc9e189bf2f9626c4a8395eb21fd3e169ca8f85134639f27c2d3951cfa574caed90d5216a439c19f8f851359601e12a90ba9f0b14c49ca842105f20fd4b1d925108f2136c9c294691f09478685a90e70686411a9cad39523c25ac4c03828124563cd42989481135a0d0c1d9845f08ae0954140922b21aa47a4ad389c90962479427790e108f611f424591ff24354c4e989907513615b3e4e4853107165b3ac03d807193a26ccb58899b139245e44d191771c524a24705895b12ae25649ca91e10a6237241408cd32456317498a89ad167a0d0c9cd8ec52d1e3b2413296ad23060ee41d99251268e31d4282839105fa0bec23189bd1a4e26fc6aa951527de49e49c291192e224c2c4d88bdf08fa5e5ca9b9267291e57acb0f94c5292a4ad48c8938f259a301cbd08c67208a4c348628c6d18d64ca4991933726764cbc8c9932120765e1cb9d922f1a3a4fd47538d4b1a9e418c866964d1cf24ac481f90652c7e565481993491eea5814a744ec5ad6226b41a193951336272425891e10a623b1485a83b308ae117c8708255093e13ba762d6b113364e544e484b1135a601c4ad895723c23b14298849f084209542774eb98dee541a762c343139212c429890db21c20e2c22b9613045a58dc23d84dd08fa26c407880f522ca5f54b6492fb1d8a3ae4900907920b24de2c03c2812456601c39a93c4b00f601c4d996b1135a0d0c9ca899b139212c44ab894b12b2478429890b50e9a0ecc9a382fd08ae5f7487092fd2ffe449c36d87112556496c95189b10e66402c32890feb00f26ccb5889ad0686266c4e4895b12ae252c4ac939523c214c491587432d1e520c13296ad23060ee41d99251268e141417e8463137a5ffc89386db24f24e1488c925b254626c423e89ab0e66402c328864321fe4d243898e83ab4a431a9cac9b523ca252c4ab93ed936a0a0491587352b7a4f128f2c2812456452a8f0c9ad136648acb588367137e08b44d8821109b613448f089c923ca4fb410e834306c60d64270915d0a620a049ca8e832b4e452cb8f89b507160e7c0d895791356592c7ae91a7275254f637094c09d074e5411689b109b613448f089c92d6247949f6821d06860d8c1ac84df0a62268c4a5895725f626ac74194831d9254f4ade82690362601aadec9b3136a4a0c92d97feaa7b136c26891e1139226cc1b389bf23ca4fb41f783f5137a57aca1c83ef07d247844e484db09a2479487493ec9d072724b8f839f2c2643842518476ac27114cbde571fae3e0ed29cac28119a631741168bdf13665ac41b18359298a2cf48549711216e26c4114926717a22fa4604974118da4c5463a9193264a4c2c8f089c922f245dc94483671aaa26fc26d84e109a245742988dc9245642d40a7815b25d65a3c1d092f12cde1cd439f873d272a4e64b098e0b135638a44da8c9d2b9e1234220843f2db24c6ca9d961f2f2e31a4b0d92bb256e44f4bbb92c126123194822930d2f0e4cdc997933b1d4e34849178d1d27e2353cbca90bf2bda39e4958903f20ca34fc741944b202a51dc9b0953d13794446b55914ea3c30a04915899b1e694fb6140922b27da5fcc4e453ed89c24fb491f89ad235a26cc1b389bf09c20854108821d245647844ab92fb135605fc888926307ea518c4de902f2bd63dd2888c9b32d6213848f08957275a1b8497d89ab1336268c1a1836306b210842989385091a449c80689b52222042c8ac53ed93665ac41b1835909c21344108821d084214c4140922b135a0d0c8f089a31336252c4ab92fb135601fc888873525d64f14bff91210db6496c8b093ed08c6115c1cf980704d24e629f6c9ad076a4fb48a45111935a0d0c1b183590a6248ac4da95cf2d1e520c134980708c60ed4abcd14924664fb6b2480d500a24dc2c03c3432f324e144e5848d00a247b480680d522d14786140922b20f6569c39a87412b9d479610a836703b6078c0e491e4ad63439c4d292b2a3cb26cc3248281245613844df8f8911ce1b048f296b121aa41ecad3925b0e3a42ec94a56b193661924270895720ea4eb41b18e710dc21c8cb5851e5a2ba26cc4df8f89135a239c324828124561384210852f27524de4b2590b521ce0d0c1ac83632fe65a4c4d18957275a449c370915923ca498c231928f23c245228f2c9bf270a5a7c24682fd05f240349a591e513795a4e140922b2b4e452cae754ffa8f65d2c82597971646036c5925133845231d2732c9c9250a12748d453f9926a4882b7dcec7233d5166bb49134ae73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47844df53959f0a25644ae894f2bb64e5412a9259936a56f4b3057c1868626b29cacf85135a25749ca89ab25f608b44d85395935a4e5411689b0a72b4e547c2910f243a25644d6895d129e576cbe08f1308f6061c0fb807f010a023c4df88d90a5e0fbcaad94cf22da0d0c1778ecf053600a4013948f2d9a471c92c84ef06b20eb49b893851dfe5a8c8065259a59e4f1cade84b124b24e12a1cc22913595f069ca8f85221e48744a789b32f823f948788643011e26fcb66902d21d250e2be0cf8512b214c44ae9395221e48744a795db2f8243548ec89bf119e2384970943913655f067c289ad272a443c90e97c123c226fabe0cf8512ba26cc9b7925b129e233c47092e125053e169ca89b31f0a5f048f8913908f6291c26e84db09ae44fcb2589ad135648748f290b521ce575ca78980f24de4f0c4d8834307660bf4b8995752dde26f44df92292bd655044b5874f2be6541aaa0d00725c244944da52e1a1d240b4a479012ae2747948f88a472f8244e44d6913f278626c4c0784d7099e137423d8f852bb64e544d186d512d641ecb8987432b1651a424f89c922ca43828f2c9ad2bb6479497892e0a3cb47c4be0913923ca44944da5111ac0a404a8f2cf85272a47c426b84dd13665f0489f964b1356487423d95db035606cca3191a91392266c84a51f19f0a576c9ca91f123ca255c4af89ad222226d44d9954125e208b44d8554186860954210978113625504becc3e907de52aaaa0c4212aea26f42988255299e5e249c289bf1e5642548da95bf13924164aa05111a3ca26b44d9895f23e226d412a8f85272a14c41a1911108424784bc09575137e26c44de91b5243a06ac0d9955b28c60bf4a6793851e564454874959bab365f62888d1e512ae26b41a18531136647c44da82552f82576c888928d2a7e27242589743300e26c436a907b0e8658cc37b907724c64dfc9c29117091645a493496ab2161601e11689acae8747944ab89ad2a7e47c4be09111251a08b44da89c9096226cc37089ad068614c412a95db13621b5483d87432c665b3c83b91bd24c6477cba19384aa7f51a44d65111935a51a44d995db278626c436a907b0e86592c4d59061135a439c1a18531216a26d412a89c909625ae44de88b5084240f4277911122d15ae64da89c9096242f4b55914f2d7147968f889b52f823e14aed939513664eb49b7964b135a26ac8f290b521ce49bc9e1980f13620d0ca9f89c90dba55044d186d512d641ec37b9507270e4dfc4de92632a1e445c92790072dbd550629882552dde10844df921d2aea06ac0d989bd28c6533cad091a9252e4d2c78fd59722d954fe8f2853113665f049b793c31362603c93794f12bae592c4d593ad23e226d412a8f852bb64e544cd896b125224ac8af86dd0e823cd4490967523b226fc210921d2aea06ac0d989bd28c64d2492f95eb299e57cc80991bb2d8147964d997c126de592c4d589ad275a1b848f88f852bb64794a9f9095139154feaed89b31f0a47c4be093ad0dc226b49b7964b135647949e389b504aa147c258953f131225ac8ae93df1e3d54fe4d997c1275a1b84aed8f8523e226b49b7964b135647949e38743136a12c48de825520ee147ca9f842109de55041b389beaa83576c9e3874327be26ccb2589ab1ce209549ca84ef06c653349bc959b030e5dba8ecd395085a4764b7751e5936a09549ca96731346266c4ad96ef13920d0c21089bf0962487427781ab03660d8ca319385299e123428092972982566c9bc51f1af8244944a689572f823e14aed939513661cd436d95b12cc2592c92d89ab25061ccc12a81b508424872be0cf85272a26cc8d697c123e241648f2926f27225504bff894d300e4a0aaa0c4dd09ae07da8f2d7c123ca576cb3051f1af824794aed966123e25504be091e52bb626cc8eb93dd0ce24f8cbf691310db64b4c8b9915f2bdd5fb611489aca3af1cd4be051f1935a08b44d85541884214bc9ca8f85235a479412a81ff135a5f04aa089bf25c24f7c0da81ab2bb626cc114873522961b6c36a86712ab655d47e382fd137a4d2c3b19173258a24d439952e1845a26c2aa0d39513665c544d5864f045a26c2be0c9ad1f0a4e544d989b52f82135caa097151356193c11689b0aa8326cc9ca8f8523ca26b44da82552f8244e423d8a4709ae46b48758f172a823c5481684cf2bb626fc97091f10daa53a483d89290e865dbaaa0cf17205a46b40ff955b07d20bd48d489bf13924f7c4b5892929d208b44d851f1845a26c2be0c9b5300e25448768255135a46b47c29395136614bc21084ef2c064b5c0ff81ab2f8247c4aad82fd05a248a49a589bf200e55d44de876922da43ac81694e9045a26c28f8c9b51f0a4e5412a91ad084207fc0d589ad25ae26cca3491f11391601e12a91e5235a3e14aed9395300e272421081ff03565f04aa093e32129550629789c923ca26b49ca89b312d624441a1978128d24e144d894cf25fa190c3a09540b00f108412a89ad235a3e149ca89b325ae07fc0d591f18a3e12c42778367137e0d0c8ae91ad2f825e049c289b10916193c87589ab23e245b44de87692b424d2a8f2d1ad1f0a4e544d996731346266c4a5895712b627242109575137a47944d8864f1356601c8eb89b504aa5c540ff89bf03565f04ad091a9269611ecbf651d793663e144a5899b0842) (ReplayFast.packedGroup 6 0x3a9c69092a32ad660049fb944103fa416492f97e91faa4b449d595b127524d24341867129d25794b9c95572d0d3f5692f89bf136639c492d916127923f4c7aa910b0ce249949d687d51fa9510636a9575137a1cd44d986db137e5104738925b24de5aa48b093c924be48947e995a126da442aa20c6d524ce54b482597c518ea1cd44d986db21ce3724a7895d71c76317496893ab2b6249fc343865125fa2f7c7149385271e583c1f78c6528824cf4b90891f203d6006aba89bd137e14c47c289b3243a4e0cac48fc9250648940d7939124b6533cad095b130024d2c8d68f1eaad756a44d5873513661b6c23d8f6309b25cc492d921d0ca255aa951c6d52b5226ac39a89b30db614c47c28255243a090c0da81ab2706556c7b1973105fa39c492d92a30ce21ccc7e9910a9d03453c1b389bf22ba5a4c8ec89ad068614c4aed8f85136626d412a8e812706519c25a95d30daa55d44de91b5243a06acaad946305fa533cc0081872b353a064da8255229e26b41ac8363298a0d9c6aa89bf22ba5a4c8ec85312bb6334c59e8f851c7626cc89c847b25f626ac74089c927d21d0479a92a52cea1b2c609921d1c1655d40d581b321d251e4a3189bd1a4e40b4a6795a11e5a3bfc6868c75260e553489f86df25ae53a492f934b2de61e9c3b192ac9d035a4c89c92fb135611ec4da8255229e576c8148f351d0140a6ae986d5243a06ac0d991a9a8c646a2740d693136644e497d89ab08f626d412a914f2bb63e1483d8743248e3a028a7d5db1f0a48acad3914b28ce3cd44da89c9229e09548d2921308f643a42458e80ad2726b411689b0a72b452ca3389b504aa45128ecc9ad23b208b44d851d9a3b226d412a910f0a62576c7c293952456569ca338f35228a4e0cb49847b035606ccbb75395967a26b47c290e7221e0d0c29890b523b226d412a9281223a5314854971124ce2f44aed8cd3193a31749ca8c13292a415c6369537180e462463493272636586c6e48e3b136640a48a992cb234a4e0c4df8d5527d2519c25a86d51c1655d44de8d27236a48740d582412ab6518c5a5839f299e412c6dd8f1d29da300c98497772f0e319475398011e1e061c8b695bf005a008ca5c97c327ce2f7c63a904923164ce4a3e954f266a4cbc917973b1a9e352c85f95f51c524ffa7fdc0e3218d6006a399384a05347644da8255272a443c29895db1f0a44e423d92fb291e26ac90e90e9205a40a436a946128ce6002814c9b3272a476481486df136a11ec887825522724bec4d5921d21d240b40d592672bb6334c64e8c5d1826525482b8c6d167a26b47c290e7068614c485a9281223a531485497112a6e301c8c48c69264e4c6cb0d9315263a4c2c6e48e3b1c1655d4b778f2707d251e44de8d27137e355417e94cf23524fd4796843d13924fa477f8d0d0e823cd463a86cb260e44fc34392d729d22f7caca8ffb2462494c7148fc127fe44bc84c8ffd2eae1d8ca2f5307993a31744da949520ae31b485497112a6e301c8c48c69264e4c6cb0d8d1f1a6e44f498497871a3634cc6a790bf24ce439c6e494f1136639c49e1958d2f9a2f7c82595f72c5a5f1484c963d271a4c1cbb4973b20664152814c9b508f6443c12a89b322724bec4d5921d21d240b459e89ad1f0a439c1a18531216a4a0488e94c521525c449338bd12bb6334c64e8c5d1826525482b8c6d2a6e301c8c48c69264e4c6cb0d9315263a4c2c6e48e3b2a9a5cc473893c32e2a53a4be1958d2f9a2f7c4df8d55119a31d4825977517d2382caba962d2f8a42441f48d272c7a4e34bc394cf27ea5da4b8351d9a72a443caed89b323b21b6c39a935b245640a492c847b1ec6523426c84cd2e6239c492d93c3135648748d68fe51362437c33893c90e66442c49d8f18a4b3576c66991d918ea31749ca8c132a5a5004b889537214631b48c98b3d135a439c814835906c6531482590af1e3a3024ad58c69227a4c84b0d9315264a4c2c84897871a424fc41b38d55137e26cc9ad922b0e6a1b6c88783430a623724a7895d71f0a38ec92c95a922c61b5493389ab2aea5f144de8fe3226249ec97e8e292f024e145ef83e907de4e3cb078c65267a58f4bb4907f123e5434ad891ad29d23ffc7fd9235275d54369c78c131ee639c48af945f1e3638a49c2970307d20fbc9cf82552a193f8e39a89b30db619f4338865f0cf244949468fe324b657347ff8ffb0e6549664d6822d136140a64d6822d21ce42d429889ad06860ecc17e91e92bb6334c62e9395182654b4a00971123b254dc8518c6d262a31d48c99325261626cc9ad922b0e6a1b6c88794f12bae2cf47c28e3b13622f7c8b186d524ce55d45e891e11a4e2fa44df8d55181256ac634913d26424244b0d978727ea4b847f286430ce21a1434191310e2640a4591938f2eee319499e963d2ed249647b184a71ee639c48af94cf1c5241fc2869105127654668dd9230a4b31cd44d991b122ce43b492c92832dd2555ca8c52e18a623e144d99731251a46c48b3925b25c140a677c873513661b6c7c291310e26035c814900d2a0611f498291b122ce4b868769282a05340a4b1c915f1ec5476611489acad4708a44d64eff845226b29cad10f2bb63e14ae986bf254a1d0c8a589b504aa14c4a338f3527064514a1b89c92e62573c83b81b32edd3e16aed8f8512b226b49ca88e72472)) (q (ReplayFast.packedGroup 6 0x4cf499b9769245e353c85f89b50dce1b848d6913925f626acb4996731f0a38ec6a08d3f2b2a53a481697e121d24c44108821d21764e5c03f8ead283a58fcb719797058e4042b1fd0a92e22372482d952528f65cec81990991a964ffc9f497ad07164ac4b1d903f1a4e58fa81bcc9d18ba26c44d9864918261944a94905718da464c98d961b17be5ccc603918918d24e3cbbb8c6526524c24bc38ea7267a4cdcbb4922f1a9e42fc98a931d261634849f890631a3a26d48d6961f201a585c81b95252c9e352c8f790dd2b2a53a4816912b21d24ea49009396a1bb3514bc693191b9a429c84c93ff27d25eb48bc90dca98332744da89b30dce1b846aa89bf1b9231744d8864918261944a94905718da46b44d58bdf2af6334cb4996731f0a38ec4e4928929823fac8bc93ff135a575ca7897030452531459e8c7524ce464cb99938f26362424482890d180e5ddcb0d918918ca31a4994933d26124cdcbc397691d4e48bc68e8d4f217e444c80691ed2c2e5494abb952b27525654895902d29d155de4df89ab25224e44af9934b2b4a565cabb9370a22727241c595d908b24e4a8a7cf6313653fe638c93c49fd755ec66996932ce632744d682291fd553064da89c92386600cb6794c09fd731744d889b30c92304c328952920ae31b463a91932636586c98a931d26162f7c9339733180e4624634913d26125e1c69093f1139245e44d68b3d2a2a5314b88975728f634fcaca904b20b653a4b0f96e3205a0e2c8088f3b2725476e23e89b3227e39c4b49957b08f6135424f84d9099a26c489c92fb13565cc483089ad0452476cbe68dc919a61b6c64e8c7518ba26d45ef9267253a2cf4ac6904b2f8a5454b888bd117d24cc4bd08c65267a4cdcbb4973318125d04b6c8c6f23264c6cb0d931527de4c2c634913d26125e1c69093f11c52129cb398f851c76411c7f58d551ff2411c6aa89bf136639c4be68f852d2659cc9408cd30db6327463a8c5d136a2f7c4d89267135a4a7459e958d20965f14a8a971117a22fa499897a118ca4cf499b97692e663024b6c8c69227a4c24bc3974118de464c98d961b291e1b8483092fb135638ec8a78a63133a5e4470595d729e2444c6a08d3f28de50ec3d2915f24ca409c490937f0e16445c8635113936a5254753922f1a9e42fc7ed8dc91a3a4c5464e93ef261634849f88b3d20965f145ef89b12bfa352488989bd1a4e4d243b2959f18264e34b9d97ab2132534a8a7ccd313661b6c64e8bdf1362499cb9995152e222f445f48c092e8226d4b6c8c6f23264c6cb0d8c5d18d244f498497871d4e2cf482597c526625e84632933d266e5da49178d4f208e355485f89bf1b92347498a93ef261634849f886e125f626acb4996731f0a38ec8a786650dee198c9e295d729e251dcafe91132e0626f4484938aa29f2724b3993872a0e24244de82f92c76453c2858476a3b726cc36d89b5135a26c4b3990e7133e272481493c530061bdcb2c91dd26fe58c488b9370a05348ac8144febaaf6334c4d99731136244e44d682290db6327463a8c5d136a2f7c933913f1ce211f494e8b3d2b1a412cbe295152e222f445f493312f42319499e93372ed25ccc60497412db231bc8c9931b2c364c549f7930b18d244f498497871a424fc4a4792fb135638a426684d9094e135423d96932ce63e1471d8dc92502411cbe68d551fd63fe691595d314ba11d490e8c131c1655d49c68d272e0d3fae66989b30db6327463a8bdf1362499cb9995152e222f445f48c092e8226d4b6c8c6f23264c6cb0d8c5d18d244f498497871d4e26b4738929d167a563482597c526625e84632933d266e5da49178d4f208e355485f89bf2f9a372468e931527de4c2c69093f10dc241848ae96932ce63e1471d8feb2b2a57f488989bd26c2541c37b93c52bae57cc9378d55262a32749f7930b1a424fc44df95952bfa3f74753922f1a9e42fc68e97cb18264e3492f89051ff2382cb818e031ef6534a889c9b5292a372464e8b3d13560be4b1d90bd2c62444c8ed93972c2e06ac8c89479261a4cec83293fd27fe4fa428792889fd71b6c4da89ad13624df487f90131eea542488b902d1fd626f49b890e929ca59e2b49d5db2d264e54b38852f08424f1c3a1923925663e14b309095259e26d44e4825525f250dcac58e64a72b26b411689b0ad271084b49514f935a0d0c4e49183136a5b3c8f696b8ad275a4c4d690e7068614c485a95db1f0a26cc8a791e907664e5491595d30daa55d48f082fb137a26fc8da91d9136a0954b8c911d250254148a2921d21d243b40d881a503560fa4a6790671e7a3cb49189457287a0354028800d27b14766b4989ad1f0a576c8a7939523c248acae991d91d0208a49514e81ad2626cc7c295db229e4e5436a86db135a47849159575137a1d248ec94f12bae3a04937980f04523f52740d69313663e14aed914f272a1b5436d92e10ce226b48f089bf2456439caba89bd0e9242d4298834307660bf48ec954d236243b4941956727224d2c3b192c5231e3f1a8a7d5152e225a4c9338bd12a6e47644d683430a6253c4aeb95db19a62cf47c28c5d262a26cc8ae836706b20d8c4df94c5229e3a04a9696a32b52458c36d873526b6412c63a89ab254a1b5478e8c132aea3024ad590a3137a349c6378c69232644f4992932121224c2cb0d978727ea) (q (ReplayFast.packedGroup 6 0x4d2c7c993a09e57380c700897511fe499493d50d39f0a38ecb498e2927d24ffcb39914f13622674210938317be499cb99899f06ce35541b183591c163724abd8cd318ba4c5460990a318da434ca9695a9280226acb888bd117d23024ad58c69264e4c949858f2b07ea349c4d68229298a31d489e9091264240ecbc393f51d4e501c5fc921d180648ac108821d2eee5e44632933d167a58f4bb4922f1a3a353c85f90eb08a6538a875cb3d18263174a00971117a22fa4601977718ca4cf4b1e976907ea349c4d59043193612d4a3196e32f4e549403f979525ea52d406a8051018645a2821d04b2f8a42e4960930d20c64cecb9d97951a96410ca5a961728f9501e4d98243244a3f22795ccd318ba2f7c4d892672e66304c8518c6d262a54b4a00971117a22fa460495ab18d24c9c992930b2b5226ac7c28e3b2d2638a49f493ff1366267421096732b124e0c4cf83671aaa26fc1b183591c163724896938518ea4bf489e909124f64c8481d97870cce199433186691a424fc47958e01299e11dc84c922b073e5e446dd89ad2bae53c4a628b3d28ee5d5a795cf2b28e63ce488a9407076a115c90e90eb1d7e3f22a03cef7287e422c00c8495280e423411f8243279d434e62e8bdf1362499cb998c13214631b47c28e3b2d2638a49f493ff2ce6453c4d9899d08424e0c4cf83671aaa26fc1b183591b92298c8ae957b19a64c544da8c9d096a525498e8c072616462463493272636586c86989ad2bae53c43a78229298a2cf463a938f227a5ddc9848c652f0e4cf4690933727e25da487889ab236a592c8d38f5d25d226f49d486e107ea55d4b1d93852862084477b90d11e56422c900941327a609d475a9096a1e332745ef89b124ce5ccc60990a318da26d4a4a8c07231231a4993931b2c3631d489e93092f0e3a9c59e94c5271e5ddc632933d266e5da49178d4f217e4c5498e930b1a424fc48318e0b1b9243c493183f528c60fa44de8d2702fe4a1c87596e308c6114ca9283b51c025cec84c8d4b2c82410c6de947d071e587a878cc9d18262f7c4d892672e6626d4a4a8c07231231a463a913d26125e1c59e94c5271e5ddc632933d266e5da491790a318da4c9c98d961b262a4c749858d2127e237249c292fd21b2434490e821121e23c5c0bf943108ae0ed477b943f2116088400c8499279e503c8fa94f50e16014486354319c1626c4700847721320be41cf89bd1a4e36ecb6b97e30ca2198ca8350f19c1651e4a399011213211dc79882f9073e34346938dbb2f25434664e9733136a5254603918918d244f49849787271e5ddc632933d266e5da468e90a318da4c9c98d961b1d4e4c5498e930b1a424fc48318e0b048206ac5a5947928e6412c84c84772f8a0e7c9c690d0a1a75e44b37922b13565f6486994cea29f45745ef89b12af6334cb4996731f0a38ec62e9315136644e423d84d508fa129c26c92fb1c5226ac8ed86490ca2190c609952920ae31b48a7922b0e9e1d2c52e867108da43c490e94311e82382c5e48f37011e39c43739733137e26b459e8c070452462463a8fc72d6631a494e9193227a42cc97194a5136a327499293211b7a412c874902926124c2cb0d97c52c5a40b44e493e92f0e5d344cf93ff1a425da46e493f11ef5453e4d889b323b619248d6913925f626ac26684d9093e135423d915d2af65a4cb39914f21ce267c9e28743250a3c5c83b89bf011e450439a89b4a0ef26ccabd93c50e86127c23e847b2d2659cc39a97d5a50a3c5c4e489b52faa41dc895954d26f250be73894cca29f31744d889b323b61924609865108f654a482b8c6d22724bec4d58e29099a136424f847d09aa45745ef957b19a65a4cb398f851c764c546e4928106ce26fc6aa914f2a9a41847b98e712f8626b459e97cd18ea5314854926723265c44b99938f264a2f44603977726162fa48c48c6518d24ca499e9321212258f4b0d97872ed23a9c690922f1a3a4fc46a790bf2a96272494493ff1e3650bc4de8d2722264034b0b95252e765e547d78d4b22be5cf4af49032a85f26b44df91ad135659cc02e90bd120a2434889900d1d46466c83c9597285d3c6e94493ff1392415c636931523264c949858d2127e2347475389ad298a5f3459e8dc913565c0cbb6979505f242f4a9291491d464f9aaa5ccd318ba26c44d9864918261944a94905718da31d48c98bdf24ce5ccc603918918d22cf49c7977718ca4ca4990961b262a4c9498590a92e222f445f490912f0e34849f88e7120c226fc531899d2f22552c705925b1e36442c8af86730cea24847e8870f217a53067e28fbd2d0d3c6e5ef89b124ce4e3c63a89bf1e3642649ff93e912e625fc4bc93a30f4e41728a7cd55137e3e14b4996732502372462e89b113661924609865108f654a482b8c6d1c5244e497d84a7093e11f45ef957b19a638ec98a86e10dce453c4da8c9d263a4c2ca60899d2a96382c4d68229298a2cf463a926723265ccc9c7931b180e5ddcb0d918918ca31a4994933d26124cdcbc397691d4e34849178d1d27e2353c85f90371dc652d4bf095fd21324ffc9f497ad2f3257541c595d925620bec81f90652a4a5b8cbcb916504d21472bf0c47d1dc652d464e8c5d136226cc3248c130ca211eca94905718da464c98d961b17be499cb998c07231231a49c7977718ca4ca498497871d4e) (ReplayFast.packedGroup 6 0x26b4bb3822d13615d9ebb386d513665a4c4e389ad068e01547448e851d220bc4b508e9d24824bc49ee90e70e861cd43a089b5139258dc29395d922ba0d8488695ff045a55e406a89ab22d24becb25864f23be3a7c7bd9511237a232caf34ffd845226b2bb3c4252d26271caba94812d625d9a74ec9ad06ae08b484589b0aa6b3b9476f9693138e26b436a92f11de654d2920c22b13595d9eb7c89ad00aa14dc115963b07ea0d048458367138e0d5c1b0842505f23a247428e912ece1b54978946927ba4d6c4e48743248255e406a89ab22d24bec74f8e9d22724d3c8de5767935a08acb1d8e891d0a3a44b1291af24563bcc4e495792c2626ac89c92faadf3422c1b389c7084a0be4b39899b134a268c4e289c92c765764b1291af067e584c89c92fb1356014c94b96f8a117422cbb38ffd134a49444e24ffdaece3ff484589ad2bb61094b4b90e7134e267c4e289c9235e5d6c915977d13695d9ebb389c72d262712bb3d08b1ffa26b4b4b90e7256610944e291af04564bc27fec5371389422e84585371389422e85a842505f2422c4d5828b011e0b7c7fe94812ece59c479395712ae63cec1f88f3120213ff64d5842505f2023c14582df1ffa27144d5808f00a60a2c21282f907ea0afc1568e6d276a4d948d6911520c2535c79d92612c49422e7fe90b5084a0be497d913921162714ad489b51f5245c4b129575077a0a0c91596132f222722845d0b5084a5204bb39671235e2712798d1152c193ff61a089acaf3b5f14bce567d938e236493e52658d521ab48095773abae1ce49e2544d884214cc8a95119a23226f28a3c70318e9493e4d689c51366592c92790e3045a26c2927d0e7216a271492789bf1eba26ccb2596930e9a3e1429889ad06825e049c2912d13624bf48d390d92b521b844da8255228e27244ce842122ce0be4b1d95732706434ca2684771dee08448158f0f1db646ecbb95147936a09544e28f8521ce14c44d68341216a424cb6e914722fa45741b18429275243a49009158ad8f0fd44e2537593663e148d693f7222a4dd4b63546ba336278c9b252e584aa26cc7c28f9922fa434c4e44fb7abb6334c4e28c5d2a5a5004b88953713663edca569139204a3eb47d98f85216a26b487397811362192460990a318da4c545ef926717a22fa460495ab18d24c9c992930b0db6469c4d5953306865a4c3a7939129e23ec49728e3b2e6a3eac39a8e29137a349c1148c7528d644f499090912c365e1c9fa926526b259f433987111fe6404c8f08ffca4cb08a463a9267167a37241a182fd2d7a0ecc9e08e0b06ce0d649c789bf1aaa5ddc3ea8c6524ca4cf438995a52c7a431cbb48ee32bb252d44e493e92dae4ffabd9d15d06ce59bc4df5473a662583a8f3c29b201950fe4d6822913893e5625885232361588682597c4a6334c64b104f9b9f3626caa8dc3412a353e664e39153233a43b45129282a3ab271c1ac91d523393e6e32c964b26dd4b7eaa392de9ef724444e29693138d3d2e96793752789497e7c289c49fff26f4145805d05e20d048e24fcda09651ea853d05b28f55886b1090a6a7f35e4cb814f918e3e3e44359534b937e3e249ef88e72695505e4e3941727f151c6ae9922b04aa5f647a094cf281a592c21b9470acf74f7c8f991c327c259ec7eb89b524fa56fcb0187b927ed45fe4d8926713660d9c4df86d52ba610849159575137a46d48ae96930e9e59bc4cf8dc918ba3e14aed8cd31c16304c5ef8d55229e45fc4da8c9d04aa52549c190d3243a5f648158f0f030e0904896846d2dda3f34adf916d169631d41cf90991ce2008c6dd8b3d27ce5d2a8bfc9b3137a46d4b49874f14c63e14ae98421245626b4114967704aa4e0cb78c243243959de4d986db24564e7ca60928d275659dc8d6865124fe07f44b696f0a98339c48af910b124219e433d94c10e1d417653189b3136a1b6c9cf89bf133a267cb39897312f255a49d7905d2f2248ac36986cb2dfa26f44d6822924f619c433c867b2b62457c8bf92072d0d4176b9a95a9135626cc36d89bf135a53c492d939104524a3493d870f0ca2540c82e95f31ffe48a492f82fd137a0ed491990bca1a75a4c4cf8367137e26cc4d88421229e55ecb398f852706434c27e92f909ee3d2cb1d83b5136a4e1491289bd08c61b6c8da921d252a574c91e50d3936626c4b49899d08423e14b39914f2b124e0c5ef92672e66267c1b389bf06c60d647148a6322ba55ec6698e3b18ba4c549f493ff21a6574c32490f72f2226b459e95152bae53c411494c5271e5c4463a8bd117d23024ba090c518da31a48c9913d264a4c84985961b1e8626d464e93092f0e34849f893bd2bbe5d747ec55df9362198c3328bdf24ce4e3c4d986491c16372435d95df139a3e5c380928d1ee63dea7cbcf9724523e6c7cc93b89f2f3e5c7ca55df8d76577c7a98f55137a4ea4b7583f52aea58ec830964b08ee57749c281db287e26ac8f394729ef726c4333865f24ce35544df8bdf18ba26cc94693ad1ce2517cac6904b2f8a5e84632933d266e5da47bd8fdb1fcf3f9cbd98f92a77b26b49c3950726fe498c4de9117270a0be4b1d91c5277a4bf477b8f310e16422c86384992816420a7a1c9b1136619244df958726861b6cad88e7124b61ccc35d86930d363e4c388937f2bca442c4bb8f432dcd3e4e93290ff1fce)))) (q (q (ReplayFast.packedGroup 6 0x51d49c290ff25fa442291dc9c50a4a271491d8f851d124a1497c89b50842576cb638735278a48acaba57d5967a39c4ba55285a4763a2421089c523c626fc4d996c7093e51c4942922b2ae94a16aed8735278951c623d847d22721084aed89b504aa12c4b4c966f28e226acbc89803250a05fcbea4e89938a48ec7c296932bb65b1c4d991e3137e3a3c7448e851d2229744ce89a7278a1d0c92090612c9626b44d580552e4e4b3c39a89b504aa5ae407696cf08fa127cb2c90e12d92486c8748f3d001a49cc9ec56cf936a09544e2833f212646c487495cea4832714b49833f2bb629749e28743133a3e148e19241136a095425896cf2a7a424c8d89249a34a573c0d59268aa7b11f4a9e954ca4775b1c4e289c724764924978952f136149268f189bf13665b1c4e3923b19a63a4c7478e911d0a4f7cb37979728065c444d589c507ea317498a94931c523554744924925665b74a27976722f20cfc17c912d270a5d8c63a92fd085e459494b85032a6e49b4bdb970317a2301c9668c6d23264c94985928b2a5a598439a927b24aa26949e291f51e3a372491595d3276256ac60986710cfa31a48938bdf227a26b459e891126425c3c87f961b2b2a347c9f89756a517478c4df89b32d8e48ec66989c518ba3a4c7478e911d0a4f7cb37979728065c44a9b83f505f25d8c8b297b7259a31b498a9193264a4c2c603842f24da2f44a498e290a065c0c4d5800f252e140427884ff067e45e40298e892492327498d961b1a3e4fc49458dc92c760ef476192552f8a3c74601908718265a04830919b20f20a3c0f8912aa10f32746698d551d263a3c7448e85231231a489e93092f0e3a9c68d90632eee319499e93372ed24fecafe8ef5271a34fc8438bdf282a08b40b390349d8726ac5a5961f23be3b0a945ce931d1e3a4474289b323c626fc9ef966f2f2e500cb888bd119a6271462e94931c52355480a8e89134a5ac49aa923921aa4a2c7c7873f135a2cf460986d32e1e08b48c4947720b62f7c634962d2a4a53b499b93092ed25e1cb9d8ea7245e570abb3c9c5067e424a959c9c507ea4accbb3931105f2489abb3c9c5095226ccb6391e3137e271c9ef966f1356014c0c38f232ece47cc9da8e6d2b6d5d9e79189b32d8e478c4df89c727be59bc4d58187138a12a40299061233639b4adbc2f9057d4ace4e2913923c626fc4d996c7138e48ec9ef83f5256639c44d69439045a26c439a86db224e19449e2974905f248acadb9388a567271c9ef91c327561c6439293c5271248ac8879574a6232714988822913594c464da9495193a44e48f189bf13665b1c4e3923b19a63a4c7478e911d0a4f7cb37979728065c444e28c5d262a524c7148d551d12492463a953727de301c966930b18da464c98d961b1a3e4fc49888e711ee626b459e945f2e1e08b482d89b117be42bc78e92672db2300cbe28c692f4244f46329309267a5e1c99b8ea71a365da4831922f2566266c4d297031b9257f49fd97932b2a54946948c132bd65836ae99546a56752bc9599574a62326d48749495193a44e48f189bf13665b1c4e3923b27be59bc4d589c5238647ccb4093e129ae4eac8d686e1262258349599767278d5836b6391e3137e5a0460989b327be59bc4d591f318ea48ec6698e931d1e3a44742979728065c444e283f518ba524c7148d551d12266c4d297031b9245e417c976322ca003cb0693cf051e49d4a9189b117be4954b4d947aa477271411589acad8f5b1c85a90e7138a0cfc91d89c72306149c4d6822d00aa493c4d5908b08fa453caa491e9246645a2845d23b138e27144d690e70a4e493c4d590b5067e460cb49908b00aa478c76b96dd26ea47b4a179168a47726cc84589a3138a26b4115822d13621b549ee87432e5e26d48f189bf27be2364ae38f85247644e4873852700aa0cfc85a83f524a20be4b6e9579135646d4b258f5d234e47149d486e11dce48048de5579a1ce42d44e285272c760e0c17c83f5135a015419f8e891d0a3a44abc9233051e45a473782bea11727148738527135a08b44d8833f216a3a247428e9107ea4944b1d82f92ec60e0c27f938522723ba48d5908aa8d745a4735946aa11755e44d5542f9cd63b0caa4c0dd2a913b0e147919aa25726d48b2912b1d864de4a1793e09ff344fcaa686831ff1524e71d8f851c715a5e8bc89c8adf336f41c38dbaa8bf45e4a2f89c8ae1f2c8c06f8b24a2f72cf46aa89bf22f65c3c824562597be53fabbecf8513895d9ea5790f526de1c84bb355c3ab862722bb3d2d71369478e4d991e300aa26b28f1d1e3084a5d9cb39977d042a26c44e29625043248acb7c979113925a5c89c94932116469c9469137135646b48b2828b011e5832845d1e3084a5d9cb39977d042a26c44e29625043248acb7c97911392524cb4b93c50dc21cd48f1977d042a26c4bb39673043248acb7c9791139244e44e283f52dba1094b129483136a4be44aa833f21164edc9c28361240213c48de577da3c61094bb39673235e2712b4bd76723c60bcc21296732456086410a89b12df25e444e491ab13560a2c04789c52c4a0fd494b93b51cda0afc1a389acadf35d9c85a96f8a3c75d9cb398a5d134627144e383671f52576c8f189b50e6a4f12920d5db14ba1cd49e25767aece2712a49d0612c9626ac94b94929d3b26cc12a94aaaecf) (q (ReplayFast.packedGroup 6 0x5fec4df8d5528ee59bc98b97972a4a5ceabfdd693138e5ac487387410e6a26d43a189b3084a5a2cb0191ad2ff659fabafc9ad2e1e2cf47498e8f1d0a3a44baf94491e9e5e5c6ab8d412a4a5cecae156cba476349c4e28c5d167a26b4b8790a92e2254dc884926717a2478c5ef8be918125d046369315271e43146349327264a26f4b848cd3261608a463a913d2642586c9fa8a051c525a4c4e389b3292651ac80a9355278e4f749528dc92bae53c491586cb182614dcbbb909118ca5e1c99e8ea72c7a418cbb4922f1a9e5b2c7358e6f1cce035406f80e91a1a345c6978d4b219a5bfc97496e5256236ec6de94b510d221ac812900f230e1b7c3388712a563345c6978d4b1b9226cc705979322ee4ffcaf690992d8a380c700945d087a57ac4889115137e46ac8cf51779b92382c9f497ad22ee5a3495889bf1aaa40fca3b933eadff272494491792dfd5b2e91d89c52e12334c62e8b3d2212499c4d6970f23c62f7c9c790a92e2254dc5e88be918124314634822918ea44f49528c1321225e1cbbb8c65267a58f4bb48d1d245e349cba08c6d262a4c9c992930b2642586c9fa8ea720c63484a3589b326aa14dc9ee922b278e53c4aeb8dc92d26271cbe48a051c52524c7498e8f1d0a3a44b6589c925125c0c8bc93ff2f265e54b8693731a1a39a48b490612d364b4480996bf1226529482597c52e424e34a4a95a92f2e462ab65d23b137a2714b848cd318ba2cf48849267135a5c3c8f18bdf271e42a4b88953717a22fa460490c518d208a463a913d254a304c84897872eee319499e963d2ed23474917974118da4c9c990961b1d4e51ac9aa853727ba1b2c91593c729e2575cb4989c72f92349c98a932526164fd45028e29292640547498e8f1d0a3a44974805122d2418406191ed2d364b448ab96f928ba5b2cbcb92b725824c34b9b933b2e8a462ab9bcd4f1b92382cb9d97951a96426486693ff27d25eb4b4692b1137e3554b9b56cba0c24b444e3969b1366158c32795a9005e00acae689b52c0624a4b6552e9936626ac8da92fb0ac6592c32792e9137e244448995f12b9a109417a910d125211c4a22850d2a31509e33895b0a197432ca139318a3c7271411689aca21327144d6822d13613d2611689b0a82f26ccb4997ff282e457a998d315266243146349327264a5ddc63293291e9151ae4e289ad28d6442491d89bd2e12478c4e489b3045a26c4bef967125e21b544d59673138e4f1402892cf0e861cd4b2c90e11de2003406a8ffd1e663cb49ec546ba212478c4e489b3247626f485a89ad21ce281411697df0a4e26ac028946b22d248cc88689bf26561d34b2c969321da59f2995d0e7216a478c4e48527135a28144d9923b137a08b4bef89ab00a251ac8b49233076a26c499597090daa442483d89a3138e453c2329384a8d726b450289b3247626f411697df265651ac4d886d523c627248738527216a4424b8480d52a92486c8c192af138e5964a21532b935a26cc91d89bd045a5f7c4d580511d263a3c7488e852f2e26c436a91e31392439c2938a052e1e42d488497092512349c8f496372b1e48cc8b48e6f01aa5524686932b20f6268c4e3847d08ca4e12995d70919a626b41148c7518ba08b44d8926717be5ccc59e90a92e222f445f48c092e8231b48c9938f218a31a489e93212c36347c69b90e70a4e281485a932b2c6e47a498a932526164fd482d97c513661b548bc8dc929261cd477889b5193a5e849848c652f0e4cf468d93371a665da46a797931a2e34bc6a590cd242e40ccb9e8e2927fd485e4da9495193a26c49338b3d20b65f145ef90e729e2575c4d690b526764e349868c132322192490b82f526962d34a8389bf0eca57cc9485109a47626f4b848cd323c64a244e489b318ba524c69390150942127c2528a211c5231d49ff91092d2626b459e89c72e1e08b44d88bdf2fbe59c436a92672e5e26ac85a90e729e24f740288dc90e7a45e474491e92656563c91991691cde55246869369052a26fc95c93df2b2e3d146094e89a47626f4b848cd3221228844d6822d13621b54b49972f193a31d462e95152e2254dc4da9495259a31b48c9931b2c362cf4933970f17be4e3c5e88be9181243146348e931d1e3a4474289b32fbe5e5c82d97c52f42319499493092f0e3a9c99e93372ed248bc6a78d1d1a4e4c549f7930b27ea478c4e4967121ce45e46e489ab00a24f7445a9493251238a49ff848d094a4574a35961f23224c3499d97952e76352c866973d206651f46868c131cde481432491692c6646daa35c9ab00a23b9c066946aa213478c4e4848b093e5c244d18a5d22124f143a18735249144264d191e31392127c4d39175138e123425184a5094226cc91d89bd216a26b411697df135601448f691692a920d8ca2ad45523613ff64da89c704aa2724924847b21d2573c2109718a493271c4da8255139249247ca4ef18e6a26d44e3921b08fa3bc28f1d469135948ee4e2923b1392478ca3489aca3c748ec4e489c523c63ff411589ac9ffb5e4491590951cfb266c73e89c6a3c727141fa89b32476272429b91e3137e42d44d690e7067e3ff4928963b00aa08ac116915d1e0226c4b95899b138e493c1b1914f135655249c291691dee47b2b95c9c507ea0be4bb189c90e825a4c79a89c7245655d4b95904f083a44e47bd89131252) (ReplayFast.packedGroup 6 0x54927fccbdf216e302462e89b328f64914b06cc132b2a58328fcc22b13894afe4e292bf13595e2e8ae8f40a57f08b44d85197938a465c7a489aca32f44244d289c70842576c4cf89c9138a439cb399197278a1d0c39a89b522e25d6c12a84b108f60e8c95f95cea32f44244d9923b135a51ac4d289c70842576c4cf89c9138a220443e887721ce59cc91595d3232e26fc17a83672f125de4238975b22ca26d4bc5913925f626ac028808f252e47e48e88ff9276d5e2e4e3842106ce5d6c4da89c52362501cad4978b1355465eae98c130da61b2c884874b136648ec4de89ad2e1e439c4e289a5138e576c669946b084221bc6de8e291c76267cb8189c9110221f443b8c5d262a59cc69390151d263a3c7428e912cde46d4bcb94032e22465c8308e711ee62cf4a1c8c7529525874a9b89b51936428c9f78c6d2616464c98d961b27ea3ddcbc08bdf210219e433d8ff72d0e4164ad9920726f13dde4d9923b0ce23ddc82c96b2ac3b267c4e489a5138e27148b88255205311ec8145081938e576c66994032e2242dc63a96d52f0e4e3cbbb8c65267a58f4bb4922f214631b48c9905b215e3c7460490c518d244f4990961b1d4e1084a9686db256e4b04986973121024be4b0e973a9fef48ec7bb922b0cf219ec7fb50818db6271c8988713258a597c1b38f989fef26cc91d89bd236a51acb43937b26b23fdc32f87652102404c0c3817f205e46a27bbc9bd235a1a14341908126b1465e4d989bd135a2714440887d21ce465c8e18f77136a08a4ad886850d0619c49ac91310ec64b127bbd5d3245645c496b913ea76b26ac04793b4aa3b26d4a39951d2e413c964e48529138e4be4792975a9dbb4ffc8bb5109a2122712a2cd0a92e222f445f48c092e824e3c8628c6f18d24c9cbbb8c6526524c84b0d8d1f1a6e418cb6a933d2f0e58f4a2c54a997922f1c933819513615b56854971117a24e3c5f48c0921224314b6a5109a21252a47718edd167a26b4b8790a92e2254dca35923b1a4e524c62e93151eee59646699355254a372460994b5214631b4114822d18ea26c45ef919324ce4e3c9928bd12eee4c2c5f48c6518124cf4862963d18d25da489e93212122586cbc393f5245e5e4cbaf8e292e05596ebe2938caebf59646698c5d167a26b4b8790a92e2254dc7bb92a51826428c636822918ea464c11689b124ce2f7c9c78bd117d230248628c69227a4c84b0d90912f0e3a9cbbb8c65267a58f4bb4922f1a9e48ec69391092952345c6978d4b219a4c54992930b27ea4f743658ee31dba4d54a5a946b0a6e48acb4989c7278e53c4aeb90b51b920cc4a4980dd1c1626f480a92e900a245a4830969b25a25174baf8e2922ed52a668782b31a195d7ebc990991c524ffab2cc22b13593dde4d6822b135a08b439a8c9d18ba4c5459e89ad2e1e42a4b889537136a52549668c6d263a334c9858c0722121d044e4848d0a4a1cf439f87432d26271c19880dd1dc63b7491d8d2713622f7c933938f218a31a4993931b2c364fd47bb915524360accb2c8d0f1a3e34dcbaf90b527c652a4b2d9384aebf372459e89ad2e1e4e3c6698c9d18ba48e4609977718ca4ca498497872d26271c62e89b3292626b41148e2918ea5d7a7bbc9b122121d044e4848d28d6149439a89b52d26271c4d989ad066203747718edd204e48ec4de90e72d623ddc91c9155243639cc73482b12cb24dc4876969120c25fec7b289132c4626fc96b91b52cf6461a739d693138e3ddcb5890e722121d044e4848d28d6149439a89b5136626b419880dd22aa0ea47398e6d2cb243b4b2d8f65270a5f648b597fb046a4fdc11993cea2132cf44d6970f21525c44a9b946b2476349c80a8e931d1e3a1474889c529265a4c4d98c5d138e4c54714910924ce2f448f18bdf271e2fa46049741218a31b46349327264a5c241148cd318ea4c2c89e93212c364fd4b6590b5212a4f1cb3090d524722724b81873f0e7a26d464e86d31826525498497772f0e3194753933d2c7a5da4917975f1b923ddc98b575f99a62cf491c8c13135a5c3c9c7977718ca4cf4b1e97691a3a26d4a4a928927fe27248bc946b2e0648ecbaf970d2f2a506ca52962127195b2e91d8d27138a317459e89ad2e1e42a4b8895372212499c5e891e317be2fa4604974118da4c549c790c518d24c9c99289bd2e12334c985822918ea44f4990961b27ea28147149693138e26cca49946b2f925b2c3a0873f0e7a1cd44e492892e0626d464e93ff292a4c24bc38ea722f251246e4975f0e9239bc60986492a0e197c33386f729764a349d6922d24de550c80486c09cdf418c4da9495167a26b4b87938f28d648ec693977718ca4cf4b1e97691a3a44d4bca8d0d271a54947378e6d1cd25f1484e93712096455c8f6575fa0c64a249ff946b2e0627246698b3d135a5c3c9c7923b1a4e26f47498e8f1d0a3a4486a92390da6304cbbb8c65267a58f4bb4922f1a3a44d4bca92372a4a5d7cbcb964b27c1512691d89c52e12334c62e8b3d135a5c3c85497112a6e44249338bd123c62f7c5f48c092e8231b49c790c518d24c9c1148c75227a4c84b0d96cb0e6a327498497871d4e26d4a4a94931c5251ac3a0970313921cf439f9693138e5f246939315264a4c2c9fa89b3202a3a4c7478e851d22439c86a92390da6304cbbb8c65267a58f4bb4922f262f))) (q (ReplayFast.packedGroup 6 0x48ec4de919d2f2227148cf89bf236a5ecc814c42104aa40a497c519fa6460bd41b3919eaf6726d495f9109136646744e295db2f22298c4b9923b2f6650e4b5a86db260a5302bd9c9b52212576c8ce9791257e26cc4bc97b3284e49eabd9c9ad045227128cec9ad136648ec95f946b233a0bd44df8d55251245e4b8793232efa38ecaed8cd30842465c6e48c5d262a349c80a8e931d1e3a1474894a92f665d6c4da8c9b2a5a1cd4ad49401278a5e5cb8895d324aa54dc5e88c132f8a3c748518c092b5631b4634931d264e4c2c98d961b27ea50fc7388f73167a4aecbbb8c6526524c24bc38e2927fe5db4bb49337267a411463a92c12b9208945ef543f98ba1084bbe975b136a54b4a0097112a6e576c39a93c52ba6304c8518c6d18121b2c4de936122f238ec6698d27238656c4b9a86871c5251dc5ef9703266250fc63a57b3935a26cc91d89bd257e467417a89bf236a0144991835906c60eac1d695491e7e5ecc94fd78117bd3cfe8309370af673a4c7478e911d0a44244d993232f665e5ca019711233a0eb41cf83ab22ba26b491d89bd257e51ac17a89bf26c235548bc977d1c76576c66991971b923174b398d27202a470c79f8c13253e44e471492f92e06271411489b5193631d4a9695b12e6a455492a86510d9651dc786529f88425ffc94f8f41136a520c258971ea33b2714a3591092ce64c8cbbe919d06ce26fc4d6835913665ecc95f94711d263a3c7488e852f2e45748cb8dc9247652a474e5471936626d497c849f28e13a7662e94032e2259cc21090fd17be42dc5e88be918125d0463691792efa38ecaed8cd3262a349ca9687352b5649549e28c692f8a48acae9932728e6594c2388f2718264c9463283ef1d3a4c2c994916519364c84bdb961b27ea38a48bd9702a33b271499184212efa5d6c4da919d245645528ced46b26461084884977d232e59cc4d694192ca611c427c84a723394556aed87352789467ea35932308424424bbe975b136a465cb3989ad28320e2c1c195db257e2714ad4873513564f1404791ed245652748cf5323935a44244e3899b1392271495f9197136659cca35923b137a0d0c991922b042a28748aa964b0c9e46ac8d3928721c6541c4aa9263270a3d7437b82f525d65a7a8aad1552fba31d28aad46b26460864669910918ba08545ef8e931d1e3a44742979728065c4485b923b137a26cc95f922b22aa271c4df95eb27be551c60990a318da4c54a548bd117d230248c48c69264e4c949858d552e1e38e4714899b25124ffc4e491792e06465c6e48d27227a4c84b0d93f52a12523c59e975728b24446aca9110aa1348ec693946b26460864669910918ba08545ef8e931d1e3a44742979728065c4485b89bd13664afc9159155138e26fcaf593df2a8e304c8518c6d262a52a45e88be9181246246349327264a4c2c89e93212c364fd46aa970f1c7238a44cd928927fe27248bc9703232e372459e8eb797be5d5ca2c95952c0a53a4aa15547937e551c3248f892f9545564d58051264608549159109138e27141a1899b13924afc8cb89b32ce648ec4de82f52406023c8aa8eb71aae57aca8497ef233e55249198e6d077a0b5c9da5509a212266c4e489c52ce651ac91d89bd235a05fc94b95072ec6518c81790fea2ab26ac0479109133627244e2834328d60bd48cb9673240626cc91d89bd122245548cf91ad02fe4a5ca8497a92ec5467e4d580512fde467caa48e6ca2ab0d0c91980f122193ade4d5808f2212271c4cd89c9138a0d0c17a91972ce6480c0288eb72fde55247369079246603c48864e6d801a39b48aa900c9d6f51ac17a9323042a2f7c7498e8f1d223a14bcb94032e2242dc4d5821919a648ac88489c7138a5c3c4cd89c922f238a471c9703257e465c6e48c5d262a59cc91d8d27137a46b40c3817f252e3adc0ed93ad2a0e5d8c5fc8c13167a451ca318c07259a462482d94df18da31a485794ed23262fa499094a9264a5e72991d109138e266c4e489c5257e465cb39946b264645749ef8955137e4bec21282f52ef226ac238941900a24a5cac29233001e467a991c9c72f025c3c884946b138a4afc8cb8dc92476349c4de9323045231d4a5491f919a63d7459e93b69ebb46ac4a989b32c965a6c3278563137e4d84b368f5d0ece575c3a797e727414ede62e93152b5232749f7930b17be5ccc4da9495259a31b48c9931b2c364fd44d989c72356244c327964b1c7238a44cd928927fe27248bc89c5084a5e24aaa92630cc64a1cae9874f0da6304c9f093b728b23d34af492371ed6461a991d109138e27141a1899b139251ac8cb967313560144991842505ea5de42389165252e003c8cf923301e24432991ce931d1e3a447429797221226cc4e392bf247626f44df95eb1aaa5e045ef94032e2242dc4e2970f1c7238a44cd928927fe27248bc946b2e06465c6e48c5d262a349cbee8c7529522f445f48c092e8231b48c99325167a4e3c82d90c52f8a31a489e9321263e4c8c4da8c9b2c1e4c24632903b267a4fd499b903926e608ac66953739d4e418c69389bd1ff25da49b99782a64731745ef94032e2242dc5e88be918125d04636931523264c949c790c518d244f4990931f20b65f144d9949523f25e846698c652c364cf49fa93232f0e3a9c7fc8c9d2a5a464498693352ed23474bca95fd2c1a) (q (ReplayFast.packedGroup 6 0x4074a45928d0dee4bacb4f9547137a44a6a8d8a1d2df95a7e17a84252d3d522e817848b068626dcb8790612c9626aca4591290d823e2493789bf278a600c17a84252f12514c39a97632d3e07840e4901109e203d4b7d9276a253592c4d5948b06861ae40da912920165bacaee97632afa13c427f843f0a0226f41da944b2a8e42d407a8e752f124efe0f093d0abc356047f78f8d138e197ca5d867b0cea41ec86a86f7251a4eb4937980f1fc21b04af0922cab0326b411589c4ab6326d4ad891290d8256049df557b9f1a271c4e2867b0a4e272429d97f29f1b19ec33a86811f1a40ac45988b11fc2271429b89bd135a0d1cabd89b7084244949d689b526463e1437b825513924f148be9151216a453a991c9b72d2626b41a39791264639f485a962f03c2434aabdd57b13893e367c6867b0cea19fc34090fb138a43fc4db89b31f0a535c97c89b52d5252b439a925b2789535e4e289b72e62535c37b93c4a9af26b487391e129ad43eeabd89c49f1b3fbc4e286810cf619d433f92631f1a55ec4d689c921f627127c6c9c51f0a55ec4db50fb936e5a4c99197912ce61d3485a95d729e20d0c9a389bf1f12535c9c292fd0cca43fcbae93430d8226d487d90091f1a459c8ae8f96a9af26fc7c489ad068642d4a6b9731301e4df4be589bd23b64942991c99f2d2555f6830964b135655f402e96deaa63416c82595312f2d4426b3689bea33b349c62e931519364fbc98589b52a5a5004b88960b214631b48c9931b2c364fd45e892551e3a3024ad58c69227a4c24bc38ea72f8a51cc632933d266e5da468e979526764c349608b3d256d5c3e4d6970f233a4424991977d1c764afc8cb946b247626f47498e8f1d0a3a44a5490a72b525e5cb7b8c9b2a924b8495d530fa1da5ba295dd28922f2349caed8cd3167a42a4b88953717a254b48258f1d18125d04ad58c6f18ba4c546349327264a4c2c98d961b27ea4aeca7895d71b9226cc4e28e2923c25c0c9ff918f137e355463a913d26125e1ca68930f23f6430c6098c650c924cf4ad893371ce23dccbcf52e193661b6c3a6897912e655a44e293af24b64e44ab391e12b6259ac8c786512aa1552691d8d272646576c66989ad2e1e467459e90a92e2254dca548bd1214e54b48258f1d18125d04ad58c6f2212317498a8c69264e4c9498596f719364c6cb0d93f51d263a3c7488e85257e56a4bcb92bb13560144be289b30db61d3485a977d1c7651ac21091971b9259cc70589c927d22714714834327fe552497086490c861944609945d2eee4264632932926125e1c690912126e26034a1c80df17be31d47fa870f267a25dc6de979aa24327141a191e920c244847b191b11f3258e48768fb723da409cb745549a8d64c8c4d6919d139227148f08d55137e5df471d93e91c524ffc1a1923b1a4e576c669970f167a42a4b88953729522f44853952d20963c7460497412b5631bc62e931518d24c9c992930b2dee326c98d961b27ea3a4c7478e911d0a4afcad49797257626ac02889b30db653c4aeb90b5232e3724705835906c655248b48f3f045208b406191b72a6631d45ef94b50c92194489e8c1328ba4c2484c978729a245eab7bc9ad22124afc85395a9135601444d986db233a1d3485a932308425df48cb9673247609544e28343223a4a04aa491691e7e44848f68f6324d65bdc813916727063e0c7db92c4a14f271499189b504aa525464e89ad2e1e467459e90a92e2242d4884977d1c76576c669946b08424afc8cb8dc918ba26ccb398e0b247626f47498e8f1d0a3a441a191e1223a4a044df8d552a9246d40288229045a45a479f8c7517be030c96894b5214e5dec89f90e3229e38a460986512f2e5d6c82d89c927d251eca2e949aa14f4c8ca35842122125df4b3989b504aa44744d689b3247626f495f919d23c226fc8da8343232e42d4940954900a245a406194b51e7e4b441168bdf045231d46aa9495193a5c3c59e90a92e221d3c71d95db19a6372462e8e0b1d263a3c7428e9125f2459c71489c927d2457486993ff20560fbc0c3916d28ba551c018909918265e5c853519da2124c8cbbe95db2ce651ac8ce89c92f2227149159015137e47444da82552e014746a3591092646576c8ce89c92f2248ac4e29015137e5de4bc4836705ea574c4d684212efa4afc4d996732b5226ac028958502fe4744b2a8f63280e46c280ad2bf22124c8caed919d13925e4436986cb2ba6298c210977d136659cc91d89bd202a5bbc4da96b5260a509cb3b86db1f324e7ca6091b92b621f5434286710d0657e4aab947ea84f26b411489c4a60b44244d6919d13925bbc91d92bf2bb65e444e28a6304525ecab5ad6ef2476442495f89ad233a2724aed9791138a298c89c82292f6726d44d986db2ffe4e7ca6056ef935a5c3c91d9109257e4c8ca358421233a2724bbe8e3b27d238a49ff8b3d21525c444d989bd236a576cbc895d318262714a44922b19a6465c6e48c5d262a59cc7058d27292a095482b911d2dde4874114822d18da35540d58c7517be556ca54953723265b549c78c07264a5e1c8629777261631a4632913d267a4c84b1e961b2ed24fd4753922f1a3a353c85f919f22a647348a2913928f2090484c8b4b25f6410c1218c9ca33f0eb48bf547fa38626f49ae9359240e1d8ca3f519da6465df4aed92bf1366) (ReplayFast.packedGroup 6 0x192460997770452319463a932926125e1c69093f11fd9511e4d9922b275a1b8437b90bb237a4dfca8381d7288e26f27f6c9ab135a46b4328864929d243fc609902d2eee319499e93372ed248bc7f695a526e241e49b18ea31cfe0054806829b202245949ea4feda6923fb47148d291a1e4fe286ac9b71e0a26cc91590d520f6468410a8bdf29125ac4a4094bd042208748bc94f12bae2cf44d68dc918ba4c54a49970f19a624441148e2918ea1d04a8a87350e7a499c9449711136a3274b9993ff17a252549f78be9259a301c9858c032db231b46349193227a4c6c984961b2f0e3a9c69093f120c6560c23183f508ce58dc1da89bd1a4e0e541c896492f2e405c91b91352ed24cdc99e8c652eee5e8460997c52a8e416c1b093c0ab07334c4db922b136641ec4d6948904521cd464e8c7518ba08545ef8f0524ce5ccc4da9495259a31b48c9931b2c364c549f7930b180e5454b888bd117d25b64634913d26125e1c69093f1180638a4a49874125124ffc39e913921aa46844d596b1290252f4108821d143a53c4aeb8b3d1f0a50cc9c2848d23da560cbfa934d2a36349caf6534d8e6a26d439e91391356084410a821d135a569ca4096b12e1e48ac2359637076a4d3cb249017036201fc9a689bf2d1a484c085801303ae4ecc16693d6a69b2364b3e87db121e4004a3695430abe4d34a7455eda27226cc9c28bdf24ce5ccc488891322f2372462e8cd32bda5e64b4f89bf1aaa551c6098eb729fe5d44a6e57f599a6317498a93ef261634849f89179135a3724a488c132eee319499e93372ed222d4af6969f2a365fd44df5583936a084410e89ad2b4e5204b8789bd24a20be4b1d805d217a47149a796491dce560c0858ea5237946861088215043a26b44d995a729025224b58970f2456592c8d591a70c9e438c37087410e6a58cc37b89b524c64dfca8389bd24a20be4b1d91a1269e59247739583021646f2b03c9ab23da581caff549f9f8626fc4d589ad274e5afc46a949f2a1e3dd4ad291ad26e241e4bf792c69e0b08544d85433a86652244e25433a8663c1478589b723d248acbc893c5139212f439a89b4a86750cc4e389b724563ffc1c189c913363cd27ffcfff291227127ffcfff2866271c76f89c52406254c4aa8f07076a4434b1d8f0305fa4462783c9b72866271c76f89a3133638e47149703138a27248ab94012e2208545ef90b71362317498a8fff1b92334c91590b52d1e4f1486d93990e6a123c22b89b5193a31d41de949527de499c78392cd180e4c2c5e88c6d17d2464cb6c8c03263631a4b0d913d26125e1c69093f11dea5da499b933d18ca5ddc609953b277d480e4db9433138e3b7c4d1899b1c7238a4b818211043a27144e4821517be26c44d98c5d1ffe37248ab94012e225be4669922b25f63c0c85a968f278a436c9cc8735091e115c21f89b5193a31d490183bd292a499c4df8d551e0e46f437093ad275626b459e86490ca239c460994fe9e0726dca1989c71dbe268c4cd8e391c525c0c108821d138a455ca009711042a2f7c85b89b1136631747ff8dc92df2334c91583b5221a0ee4b8f94bd2c76115c17789bf1aaa3c0c4de8d2723a634fcaf58c75167a499caa38bd118262fa48518c0918da4cc4be29255209653bcbcb4edf936e3ffca1989c71dca3b7c91594812b4e26b4bf995839392486cac1971e9fff50cc4e396b1136d50ce76f89b7245626cca198fff21ce5ac44e294832f224f144e4934522ba0d7478089bf0e6a5cfc9cc966f136a10bc4d58255222a50dc895534588422724bad873513693ffe4db8fff2d2627127ffc9b724563ffcbc88b3d135a42d41ac8dc928663174b7c915719a6266c4ce89c51c5238ec8d88e0b06864d1489c92510842087410a82110766563c8208d551a4e4a044d88bdf1da6115c9f48f09070a07840e1825525f638049ff8d3f18262fe464d97972d8642627ffd22b136e50cc7728edf1392486c7ff9483273226b41ac8ee51dbe486c22b94189fff3b9476f89c924360d644db89ad23d20d0c4e25433936e3c147859433278a26b47dc91e8a92327144db9239216a574c4d68fef24c65a4c1a189b3138e1924a4893ad234e4a3489c8913135641849e1926f301e4dfca8391171ffe4cb479f89bf11ce49f477996df13923f4c2939187270a17347975491a92226dc4d986492d26271c4d6923921ce0d0c85a92a50e86574c7f79263045a541c4de8fff1de6452c4df89c9136a3e2447393df2332149c76c95e722723f8437590bb24860784b7e5491936e26cc3249693138e26b491c90e7068642d4ae98fef24c626ac8d594912c9644e47f0822d2a0e26f477989c90a4e4e14a9391292487271c46d951124861b027c6c9b721ce43527f7c68117be499cb9995152e222f445f48c092e824fac59e89ad1fde3e344e3865f297619943318e391c52271433d867524c631746369581136e334cbf989c92bc226944d18dc92e0645e4bee8c7523264c94985957b20e63e6c88f93ad135626d464e86f70dfe5b64a4a931b278a2c94634961b2bae53c49f1926f24b644f49c486c1169a4c24804904b2f0e4d24be28d211a523ffc9f889bf1aaa51dc922557b935a2714ac089b71f1a271caf089a50686268c33d97f3139226ccabd8fef0cbe52ec33486750d02498c89c8fe1128a25549c290ff2b62))))) (q (q (q (ReplayFast.packedGroup 6 0x499cb9989b5292a4b346368c0727365004b888bd117d25b6463493272636586c6018e8d1d164c5498e930b13665c3cbbb8c6526524c24bc38d2127e25c8cbcb964b234e59b49dd97aeae47334c64e92672e6626d4a4a92cd18da301ca00971117a22fa4b6c8c69264e4c6cb0d9315263a4c2c601977718ca4ca498497871a424fc47539722afe3334c4db922b296242d49e28735193a317498a95a7134608545ef8f0524ce5ccc4da9495259a31b498e930b180e1cfc39e968f1336524c714970325124ffc108821d143a5ac44e4917929123724b878395072259241d2901727365004b888bd117d2300cb6c8c69264e4c6cb0d97f118265ddc632932926125e1c7538d2127e25c2c23b961322724becbcb9723a4aa5f14b1693372ed23474bca938d18ea5c8cbee8b3b20915c2e753906328025c445ef89b713663174b878cd324c60fd44de8d27250e5e5c92a962d266e5da4b85913526c248dabf8c735136a26cc10e970f042259240d88215143a522491581e103c6076c32497f121ae498c1fa928f270e26f4b5d85630dee26ac9d691b72a8641e4817801528c55fc64d9961309f244e4bf85133936e26cc39a8c9d0e7e1cf4669926307ea4a3c4de8d27135a159c89992372ed54e6e5a68b4b2a5a043c4da4f35802a41e2a58c9ad136e52244d996b12b4e268ca5e821517be266ca498e292e064a249ff8211043a27248bc8f051b923e1462e931528665c3c669922b29625f7463a92672e663cd4745939b072a5c741da963b137e115c4de8d272bd63d74aa38c13214631b48c99325261650149c292fd091a46748128f5f128a5c7c3a182691d625ba459195e9167a4fcca2c571fab4e26dc7c294891e0a266c4d19289292638a49ff89c929625f7479a89b32d620e54b1d821d2e1e0844745971d137e48aca5e8215137a57acaa38c13286637248bc970317be31d49cd83b508ae3d74a02938525fa3d7c4a2848d233a3b9c812848b143a5c7c75b89b525061cd436d92c52b8a3f4480d4eb799a626dc62e8bdf24ce5ccc4d989bd137e57acaa38c13214631b498a9193264a4c2c8da8d271aaa524cb81928927fe27248bc8dc9292a12ec6039115231245b46349011227a5b8c990961b27ea4f5c59e95451d6d3d7e4de89b32bd626dcb5889c9072a31d4a5e821517be45e46e48c5d19a6523c7af971f21da4e249f688cf292a43fc93d8c9d2efe5454b884f5f9366520c13489b51ebe56f28ced4c5233a4032a02c9c91dd25314860837b06fa5014a0490891e224674806848d27264f2c134908ea33b499c66980d32c2e4674134810720353cd64db95a71346266c4e496b1143a52c4bcc8f3504220874782948928665c3c4e592b505f2546c92895d908ee4e1489c8ee925f640344d5801300fe4a5cb5252b5936e569c4d1821517be3c14a44899b139252c4bee92672e6631d44d996b1143a5e64a5e94931c525c0c94493ff042208748bc8dc918ba4c54a198cd3245626f46938b3d2a2a5c445e88be918125d046369193264a4c2c95a82f5137e35547ae95eb2f2e551c609918918d244f4990961b27ea4f5caa28eb728b25d5ca479110a56b26dc62e95a7134608545ef8f052912266c4e494b12fba499cb9995152e222f445f48c092e8231b459e8d2704225ac450e9799043a5c3c4e58c751e6a524c714970322f237247c2943319a658dc1da95d908ee142c27c961322723ba497d94c52c3e40344d59797256a01fc94b801327665ff479182d72a260b348b28d57266206b48a18c131d520784ac39276a9633cd44db94892d62569c4d194bd04220874714899b13923c14a19970f24c6118c1fa9637076a57641ca83912c9252c411489b718ba2fe410a8bdf136648ac4de928704220874bcb94032e2242dc9668c6d180e349ca49970325124ffcb5889c922f2372498a8cd318ea499c8c98bd1264a2fa49858c03218a31a489e93212c364fd4b0a89bf1aaa5a7caf59547167a304c9eb954522be57a4a2c569f937a26dc4df8d551a4e334c62e8bdf28065c4485b92cd18da4c548c993252616301c9338bd117d2300c8628c69227a4c84b0d93f529265c0c94493ff139245e46e489b32d36551c6098b3d27ae551475b919d2a625ffc64e947aa7af500cb888bd117d2334cba8943b24aa5f14ba75615a4ce26dc4d9922b042a26f494389ab00fe2f7c108821d22f23724b87968d06c2544cb0a80132c3e4954be293d71826076c324903d20f14f5e6938cd318ba2fe4a019711216e4b34636931518ea464c992930b180e499c5e88be918064314634913d2642586c9fa919d2e9e042c6ab82cf27ad3cd64db95a7042a2874782948913665ac491590611e6a438c4d6969f24c60fd494389bcad3f268ca5e899b13924e14b4f951b1eba26f279ac9ab135a26dcad3899b13925224b589433018603348f692332292123422b8463270a4f2c9c9913921da289c9f655a7a456569c79a89c8ab4f26dc4d6922b20f6569ca408f0529125ac47c294332e1e334c10e8211297a46844d590d524423e1c4c4971f072a0e2c1c8964924665e5ca019711042a2f7c85b89ab00fe3e1491089891f0e5afca478a1d13665ac48bc89ad2b4e5204a448dc918ba4c54a49922b0e6a499ca4f89b5193a2f44a4a81b117d24b346038c032db231b4634931d264e4c2c98d961b288e) (q (ReplayFast.packedGroup 6 0x49441d9938f137a349c76984572eee38046329099267a58f4bb4922f1a3a46046a790bf23660954a4a95312f8a448c64e938d20864fec9cd92f4a24744e44d98f63224639c4b9451b3936626d48d986db123e199c38853b999a626dc91589b32fe22724bc889ad045231d462e8c131e0a271cb49899d042a2f7c4d892672e66428c63691932a2a5c445e88be918124624634913d2642586c98a932526164244bc38d2127e23a9c8f08d5527d2524c71493ff133e0d0c59e8e0b1b9242d45319433261e4e3c9dc9777270a3194931846307de0fd4229933d076626f46938e012c7a0d8c869928721325da40e18255245e34745fc89b51936353ca9690bf20854c3e4e38f5b2a8a53147d083632362459c98753b9a5fa334c4db922b13665fc44e49791135a08a463a8c1318ba3c144e39693133a08545ef95152e2226c49338bd117d25ccc604918918d244f48489787214631b48c993212c363a9c98a9325261634849f8906323c235544df8211133e0d0c59e8e291c163724a7895d7216a524c9c7977718ca4cf4b1e9769245e34746a790bf277226d464d952d24f6412c33186652f8a51dc6a491ef24d6070c5fc90b925824c3499d973b21ba380c795896f1f564a0a935c9b3136226d44d6822925fa49ec333971b138e5a4c4e48a6321b2128c4ce91e11aaa26fc9f494931c524ffc210899f0686382c6e494f12bae42d49c191532b1249ac7e490d328624a0c8158f1123764e44aa8966b2a154ee64e396931392267410a89b11366298c97e90d909464fa4a498e2927fe084410e84211c16267c6e4970f245609548b393832b12434ca1884b5205646ec22b950b27720ed48da943d030e06c403f923eafe3304cbf892c3091e122c24692fd136e3c144e396931366524ca19922b094a127ca4190b521ce575ca7889ad0e9a08b44d8926721b2492436d927b2b52559c38786670cd226ac8f69269193651541b18367201a531486389bf20ba4dd4b0b911700ba4aec4de946d2d7a22d4a308fdb2aee5a9a934c9c7286609542588f9527060d8c0e381d924d2589c80652499e0a127c97c89b4a90726dc91594832f224f1439a9248a58748ac4db92c32f224f14a4189b71e0a271c96790db21c23b6c76591dd270a0e74a6351dd936e3c144e38735136a095496789b32e1e4774a46954d2e6226ac83091ad135a3abc74c8eab01ea272c0d8807f27a239ec83c4eaf935a08b425489c7229e10848a251dd8952271c4da825513665c3c8ee90bb1d5e071c0d891451396084c74c914ea5873c144e389b7136650ccb87922b216a439c4d68343045a08a4714938508fa453c1d992c31d365a5437086db136a09542589719038e484c9cb8ec90216539ab4accd318ea26dc62e8bdf1362499ca8a971117a22fa4b998c09231231a489e90912f0e2cf44d689c708fa53149c7977718ca4cf4b1e97691a3a26cc89c92fb21ce42d4961961706865a5423d90a318da464c990961b262a4c949858d2127e23a9c8bc8dc92d26524cb9886512a525494bca8e832ad226d2741c9c704aa1084b8c55699366553492d913925f626ac3a689ad216a55a48d99703115a199c7418ff4afe35fc410a89b0afe3129c4db8f0524565fc4ad390e70746531c9e255a7afe2569c4db94891e0a271cb4994332c1213f48d8904725f2457482e5567938e4574ab396b723615826b0495a7033e26dc4d9948924c63c144e394332456119c1f4846307ea4be49249637137a0d8c94389ad2292585c826873527894136a628c9b2926499c95d5609afe20e441c583952b4e067c4db89b324c63c144e394332e1e48ac27d8ec9135a46c41b3839f06c626fc8a48421043a0fbc1fa92f92706272c4de81d703ba4a1c8da91ed00265f0c9d99609209a4212bf8d5a7136e522478289c72d265fc4ae0948321ce118c1da57f1933e118c1da55c1ab4e26dca448f05245657049e290e708c60ed2ae0c9c708a65702ad3cf05138e26dc91590b52d1e5e449e295a708a65702ad3d5a7245626dc85a97912d1e3c144e383a12fe226d412a8f95096206c423e849d2d915fc64db922b216a1cd49e255a7a45626dc85a9791278a5a3c74c8f05138e5c3c10884532c925702a58c9b72e1e512c4d64f059e0a26dca5895a71346084450e899b13925c3cbf89799289626b2bf8c9b72b4e52c4bf8922b2d1e266c22984a327953c16bf88cd3136e48ac4d994b1216a4f1439a8c9d18ba4c54ad389a3042a2f7c78292672e6626d4a4a92cd18da4c749858c070e7e1cf4b47899b292638a4b81928927fe084410e96b1139245e4a448dc91d163a3480b939b28025c445e88be918065b6463493272636586c8c8926307ea114c4de8d2727964a1c9fa848f2f2e31d492a913d2f8a4c24bd0978718ca3a9cb8590632266304a8c8ccd3136e48ac4d990b5278a1cd464e8c5d042a2f7c9339733136a52549668c6d180e4e6ca00971117a22fa4b6c8c69264e4c6cb0d8c0303623a347458211043a5ac44cd89c922f23724b918c1303c2078c0ed86492ab25e5c92a97c52f42319499493092f0e464483993ad20c21b8437b91592a0e39ecbda519199a6317498a9733259a31b498e930b1a424fc47539139225a31d499e93372ed23474bca933b261a26b459e919101da2c8aaacc9b323562554aac572399a626dc39a8c9d18ba) (ReplayFast.packedGroup 6 0x26b44e289b32ba608a4502822b045a5dcc4d887350db6561c32493c5251a44e4a78980f24de482c333934312a62444ac85343a272574c96d9342a41749ec9059386a68726fc9a191392eba3f6434d8f92a51f574c4d689c504564d6a7cfcfa11f3e26cc8af93aa9f4736ec6de945f12e221ac7d15497866a525a7f7c9c71f124f7c9bc537fa6fe3fbc94750cb97d23022a6ccfdd2b2a5e0cafe90b929b15226a4489c4a85350a4865541f97be57dabc9d22f2f26507cafe56a78db65a9caa853f5a91227128d2c9c704aa469281ed03d1361505ea0b93f5138a5ee44e48527286652bc7cd957527ba26f27cdcf9b13624fd44db89c5291e5ee44e48527286646ac4d589ad068652bcbee89b52472271c7e194fb25e21b544df90b521ce5c54886953526de48cc1c5980f293d4f769fa89b727ba1cf439f874319a65f7464e9239182626d4a4a9057138a31746368c7523264c6cb0d89ad167a3e6c5ef89b124ce5ccc603918918d2548498497872a2a5c445e88be918065ddc632933d266e5da49f5931d26164fc4a4797b91392149ca1991ab135652bc71c89c72aea52744df8d5527be5f6c87a93611f0e5afc87f9013269240b483391c721ce38a483f51c7a0b226fc9ef89c90a4e26cc8f993792aba39c47eb900f124a1df49ce91c708ea128c8705067ac064fdcadf53dda7ea2714bdc89c90a4e50cc4db8f9b136246ac4d594af2fba26d491c93dd0daa52744df8d5527ea334cbee8c9d2472304c4da949520ae26dc4e28c5d18da31d48c9931b2c3626b459e8f9b17be26c49339733180e4624634952126125e1ca8a971117a22fa4601977718ca4cf499b97692f7227242939433295e4f7436a957526aa4f1caeb86d30d964fac98e930b27e238e4714907eaf733e6c5ef89b127ea26dc4e289b3135a0d0ca5797dd247238e44e397b920ce26fc6aa93df1f865f6c87a96bf0a6e50ccaba89bd204a3e048af8f67291e1d0449090ff20264d2490f8f6d0e161df4b4385cd222e3cfa7b3c9c5045226b27c0d3f5138a48e47cd8bdf138e419c4df93df2d7e5f6cbdc8e392fba52bc4d88d551f8643d481289b5135a14dca199575137a26cc9b78f81275653a496b93491ece403c48e877d045226dcbf987410d063db4b43502599a6327460989b5292a415c4db8c5d18da52ccb998c07231231a4993931b2c3626b459e952126125e1c75393eb263a4c2c9f88537286655d44de93611a4e4f7c4d991ab13560d0c7cf90251ce25abc9b78f812756588c7e591ad29d24b5c9a486e11c5242d4aeb96032c0a4ea468d8d331a9e42fc9738c752a2a5fcc3a090ff123e5c44365870b17a22fa4601977718ca4cf499b97691a2e34bc6a596f9296a3b8c77280c3021a431c00f93daa96b581468d8d331a2e34bc6a58ea71a9e42fc6e48e0b296a5b5c9ff93e922ee2614aa956f99b92382ca8180d70b965be4b6b8edca5cf08a44d65067a7ea26cc7cd89b1235626aca5797dd136a48e4833943325ce5c54738936ea0cf14dc4e252e7a4724fd44e289b31f3626c48d589ab011e5ee44d694af2fba26d44e394332c065c540c3817f26de4b9c8af9433136e0d0cbf987410daa487c9aa94c3221a4594833886b2dc1505e4e2822913593e6e4e2822d1359588eb589622aa4344f49948c7518ca54849c79776a93b023c17a949d2c054a6688a9654a7eb26b411589c4a7e34fc49fa92991a3d5f764d697dd136e08ac4e257dd938a5f744d98f9b0db64494bff8735282e603c9e18fc7274e5afc4d88fe521fd3e6e11489acafbb26b4bee8f9b136627148fe89ad0686598489386db0e6a505c0ae86511f8e52f487f4f9b938a26b411689b0ac47588c96b936ea47326b491c822b138940f681e91171fde4dfaa5ec9c7297a5afa91cc9c7247226cc7cd88e30cb64e9cc0792d49f3726dc4e28f9b1356574c91c89b3135a46644df89c727c652bc29b82f52d7e481487e92deab2f565c8525433a8662712b41d6832061587e5a68b4b2736587c08489cb2d070bbc1c483b49dc33b841b19682a86750cc4db8cd32456317498a8f05138e5fc40f281e103922fe48f0938322a656248ae917d13925e444d68b3d223a599c87b8215298a26c45ef90a92e2242dc9668c0718da4ef463a926723264e3c99290c5261631a47a153bd845226b27a1c9b3136219244df89ad298a4fa4a499693139238a49ff899f06862cf44ce94f12bae42d45318c751e8644f44da8c9d26124c8425a97872c3634849f88f13277a577cbae86c09e2726c4b4989b320563c4c1f79547137a3ed492789aaa2fb26dcbf881e11e0a07948f09383138e26cc915917d1e961adc7e450bb845226b28f0d1391e0a271c4db91e1139242ec87684b127d942ee4db97f11e0a271c0f081e5228a08544d991390392078491589b10c92561cb9890bb2d1e52248a751e1936e5fc44d991391e0a271c23d969324565e444ce89ad042a47847a489bf0c925decc079323137a541caa38fef2e095fc64db8f05138e5a4c62e9315292650ccb878cd32456304cbf889c927d25e444cf899d14c642d44d68dc91c1638a459e8343043a085410891e127fe26c45ef89bf1aaa08a463a951524ce5c445e8973317d2428c6048c6d2312464c6349325227a4c2c84893212f0e586c7538d2127e2418c9dc913908fa453c97d94c523d2))) (q (ReplayFast.packedGroup 6 0x3f644d6921f2d26271ca0b89b312263dec71494931c1644b4b92972b137a52cc494892b21fe58048c3892121b21c2ca2e934920263f1484c939d27fe26149f454b3a25a52cc4df94852d42334ca0b8c5d262a51a45ef8741254a304cb388fd92d265c94a8a97112196465498592672e662f445f48c09231231a489e93212c364fc48489787135a487cb958d27137a271c4d9891327be41ec9e395d70d964724baa94f10a6e50cc6e497c11ef6524c705913924fa413c46790ff24ca26d4a4a8c032eee319499e93372ed258047d38fdf26f6573493196d321b13f7e87f89b31c5226fc2af8fdf2026408c86c92d10dba4bf492d910b270a446ca3193a313165b127efcd551d4e48bc6a790bf137e3f7c816945d2dae419c9ff90592f5a47bcbe35601ac0249fa8f7cd55137e157ca3b8d4923de427c6e696191b964af4bc68d451a5e345c68795e9246e1e343c5900f0f524e92932d0ff1366554436d913125fa247c962938529d21ccc931918726f64994b3454b3ace226fca4296a11fb226b43a0921f2d265c94b9589bd278e5d5483d86cb29e2575c95285372866271cbe093df282e26cc4898f7b1c52524ca348e0b2272327464d929b125a554487f904f25fa247c490938529d2404c962926307de0fa48c3937b204643a42af9463243a446cb6284bb04624e8c1cb91650a3944b64df94852d423f643a093c7135a4a94609907b0d96575c6698dc92d26271c9ef94171366244c7bd946917be355462e9315167a44b464e8c9b2a5a4a6c4969495280252cc82b97112eea31b48659321264a4c7cb0d93f10452334ca9694012e22432c990961b296626cc8e495510db656a448f892129d2404c96291870e664f5c7c590a0a25b59c44df94852d423f643a093c7135a487cbaa92a5182641ec36594f12bae334c6e49693138e4f7ca0b89b312263deca348bdf1aaa317498a9139167a4fbc985912d27ee08a4b95951524ce5c44b998bd121962fa498d8c092c3646249f88c69227a4c24bc391c92fc65da499b933d18ca5ddc601938f17f62fe4a94929d039e4894a2d51c9936636ec6de945f10da3e9c36f91c90ce257e42e1942aa25b26b41149417227259c47ec89bf2d2626cc7bd89c72f82521429b94330e8226b490f96a1254a4f1cbaa912d19a6317498a93ef2616304c83d86cb29e2575c6e493df122651a45ef8d55167a545493397112e662f448658be926363024b0d918927e231a489e93092f0e5cac91f90592392517cbf19769266e4cf4632977718064e3ca4a8f5b29ba4d0c4da51c99f4e19c48e4523f938e48fc0fb910f083a41a40d59562ae5714dca199693138e5f049ef89b31fb2505c89c972aaeab14dca199693138e5f049ef89b31fb2505c89c89ad236a08a44de972badfa5caa896c537138e4f7c0bf818713c641a488788cf243a44b4baa9563202640b4bac512d845226b2baad0d92ac64bf4baa9758a0d3271c834922d136a24a4bac902d07d2404c9c2912d28c95a8683e89aca90b26b483e90e7290951a6bdc89c4ace327144d6967128d22722b38cfd90daa27144d697b92ce226fcb50907d20f559c6b3889c5282e26b4b4989c713665fe47ec88b50daa14dcbdc8f7b2cfa23643ed90ed121e40047ba907d0946190c8df907aace32714a0b89ad2d26271c4d982292ff244e4b3897b92fbe26ac7ec88b50daa14dc85a97c91ef60d0ca7895d72b724e14a34907b25fa1d0cb50873d2c6626fcb3e88d90fb643b4487844320024e647ba946d21fe48cc1c190cf222e157c38689cd28564dc4ada9502aff3505c4e289b31ef65a4c4e397f9135a0d0cb3894f12bae42d473b9139137a494417c83f51fb25ee4be485372b721b549c283b528d241ec39a8ef7269e27243a196a10e7a26d484984ff137e11e446c841d21d23bac92589ab00ba42f48e28ee7243658c475293cca49726fc4d9964b234e193cb19924b2a22242c9064eeb9dd6477c90d8e9f279959c64d6907d2ce23f62bfcd7f90daa3f62bfcc9ad20fa3e32b50c9ad0686505c4d886d51cee44e4b50946920fa27247c697f9221a4d6c9c284ff25b14d6e4d6946913925a4c4e3834313621b54b5089b32ff2505c83e8f8d221a0e2c9ad89b52a6a1d0c7bd8e7724c6128cb1991a7135648cc9b588cb2f921154ae390e0a6d726ac4d6946d1eea4dac88b91ad2e2a4dc42309606aff314ec29397f89cef11a4a195417a82e5a4c4e250db9392148cb8782552fca580c0ff8085034a592486d83b5272609a476a8e76a7bb51ec84c4f9ba58a470aa57c2fd22ba3e2416988e52a3d42b64e3825521595ee611689ac9f2709540ff824327053f664d689c5045a26c2884c421084a44244e350cba16e428c636932718d2499c8c48bd1219558b6a0097112f6e5b8c92a962ca70f271c4cd9416a0330bec0429018ab23108412a84b11da24874a1b81ab23515586aed8cd2a8670a04a1954c3a2ca530a9a9c255085a4d4c17a85332ac1568e931928713555c96b9289ac9fe3268c7f85725845227127f8c99b1fe13b4620a8ed09f0b023cb498f85085a4b2c12a8fa908f6578cb9291c09f4b559498089ca9f433e847d295a2a68724d4b7457bf93622f7cb16537f93621924ae9937ea17342e48c48c69227a4c84848961b2f0e3a9c6a690bf2c5a5d349609769261a3474bdf528fa51e) (q (ReplayFast.packedGroup 6 0x26fcb38874f14ba26ccb39943327be271cb6d90532cca26b4b4994691356574cac886db2ce23f643a7875327564a9c114916ead2759c452e9139137e59cc3a78fd9136650cc9ef89c7084255d44de874b22ba459c8d890ed20a65b6c4da96650d961b4cb499161254e481c94686710d061a14b438fbb1f7a1c52b49c6db136551a6b388fd92ce646ac89c946922ba25548b395a9136951a6a348dc92d26349c4de967114ba3f644e294930e9e26ccb2591091c5246ac89c91a70c9e1b2c369875319a6574c6098c5d262a59cca19966f239e4f844df8f711e9a584482c96352ef22f7caaa914727de4c2ca0b89b5292a4b2cb0190571336244c636926713924a24a2f91932e665274a6193ff2636301c75d961b231242749f88c69280644f4b88930917a25e1c5f48ea72996418cbb48d1d2e1a44d48078f6b246d505ead48fd8a8d359c47ec91ab227245c4ad489b4ad2759c452e874f1366592c88489c52ce650ccaba5671ace2271cb4989c4a7eb271c85a90e727ea4d1ab38d67128d210947ec9417135a5c3c4d98f7b12262714b5894890a6e58d417a94331e4e56ec23684712cc242d4a4b83b52bae1cd4ad489ab203251d44e4842f08825a341ca92972466426c7d254758a1a51d4810965cabaf2714aeb93c718ea4312aebd4171366244c4e296712d6214dca3482f52cc242d4a4b89b52b1a3274be689ad253a53c4aeb8425286611b49318f7b1fb256ec9339529235e349c4de963517be52246e4925f1c7238a462e8b3d13564ba42b192872e064dfc36587511826334c98150c5a82e31744d98f7b2ce251a4b5882f5138a14dca1995bb2a5258d45ef8fd924ce5ccc9668c6d180e2cf44d689132cc242d4a4b929d271e43146349327193a4c6c4da958d20965f14bd08c6526524c2481d933d266e40e47538f47262a4c9498f93f1084a3c9c87497cd1b92497c71c8e2926ae41f4b2b5357811e26d421282f508da3c9c7058c1326ae5274b2a8cd3222a5da49c697a32d8952dea44853705ea0ed4a19842508e211b47939635085e5274b4692332137574c84d4f47a91242d429b82f5076a1094a19846d24c646bc4de84711e4e58d44d68749250e26ac3a089c9085e5274b4692332137591481e909aa78f08a44d65661acc259c44d989c50a6e50cca3484252c6a3f644d689b5278e1d044e4907d1e8e52744d5864f296d4f1eb389469084a0bd44d989c50a6e50cc23695bb1e4e26b43b093c72ba63e7412894aaacc326b483e9660ad6326b487396b1136a41f4b3056b1935a41f4b3896b128d20bd421289b3138a14dc23896352d16439c9aa8f47212a580c4e491ad252e59fabe0d6452e2951a6a3489c4ae433724b905469a8d22f7c4df96711fb2505c62e931522722cf44d694932d2638a44e397c1290a27242928229286631d4a8a92672e225ccc5e88be918125d046369193264a41ec3a1873f0e6a1cf44da8c9d292a5b6498d8c69263e44f4984903b27e248b46098f8d29964bf437d870720724e148d38b251d4e41f41fa83ef19a626f4693976926c248bc85f95252dc63de4880522dad26271ca0b89b3135a26fc9ef8f7b28d23f64ae988e72c8a3e24360922d20123dd497694909f1b26b4609907d2d26271ca0b9671290a272429289b3135a26fcbe0822918ea3174a348bdf1fb2499cb9995152e222f445f48c092e8231b48c9907b0e6a327498d89b52db231a489e93092076532c81c8ea7262a4c9498f93f1292a50cc714949325124ffcb8189131ef6355489c8b3d19a65da468e91791f1a3724a3d95fd28765374825939b294a5c3488196fd087e1104a584f8d93665a4c4e394851392505cb388525135a26fcbe0822920f61cf48bc8735193a31d462e946917be3f6493395152e222f445f49733181226d4b6c8c69227a4c24a65903919a65da4917974118da464c98d903b1d4e4c54992931f27e21cfca198e2929265c0c9ef89131ef644e459e90e71f1a59bc36989ab289e26f469390bf271a5f14b2d96e321423d448258b23164a3d6ca6e85cb2932597c7ab978e9ea326f43ec94331fb2505c89c89ad169a5294ac68f511ed220549318a5329aa4d047df83af26be565c9b4565b936a5254b2d9524a17f35546a790bf20c65c0c4e489bf2e76570c6a5942928de4532b2dcb23164a3d6c2e594a52cbe4954b2d973aa89f26ac4da949524ce27242928e2922060be41fa944f0886459481196e328ee4e34a9297c51eb6529492a54779aaa353c85f90632e0627244df973b2b86352c6a094772b2a57cc80992572692557a92bcd2924ae50a43c49688a54b334cb998bd117d23024ba08c6d23264c54992931b263e4c2481d93f128f64f5ca6e905aa0f726b483e9693138e505cb389485139214944d989ad137e5f041148c7518ba51a45ef8fd924ce5ccca8a971117a22fa4604974118da464c98a9325286638a4a49970327be244c7bd8d5522722cf46699355278e41ec952930b1b9242d4aeb94f10d96304c8bc96fd231231a489e93212122586cbc393f120fe5da4a65952d25361b6cad496a121fe1c4c7e392fd258a4e141f79529180657dcbbb8c9b18ca4cf4b1e8b2329ba172c49a93d722365b8c9d183972ec9532e4da8c9d292a532ab50c9c727be505c7bd929b2aa152164d69485045231d2a42c9bf290a5a843a0907b2ce2) (ReplayFast.packedGroup 6 0x5c44a9b90a318da4c54b128c7523264c949858fd924ce2f444d68e71232a107420892971aaa26fcbbe8e391fe226944cd89c922f252246e494690e9659cc89c86eb12225e04a948bdf180e2fa48c48c69227a4c84b0d93f1254a54b4bb896e324aa4f5cbe2910b2e9e565487f5771aee22712952d6710ea6334c62e95d3182626cc83395152e2254dc8518c6d262a589463a9193264a4c2c52e9195083a2444a948c07231231a489e93212c364fc47ec926717a226b44d296732f022f7c5f490912f0e2cf47b98e7108224a5c6aa89bf2efa38e47f88e2913364a249ff89c922f237244e2946928663274a6592a52ed25b8cbb6946305f24d02833d62518ea59c47ec9267232a107494b8d55137e5df471c8ff1134a266c4e491791b925d1c36586d30ea6334cae98c130e9e3174b4d952920ae31b48c989ad167a5454b889537180e4624634913d2642586c83397511f42327494f95f6a0cf419cb38875319a63174ae98c1314ba465420e8fd92d3654a482b8c6d262a589463a9193264a4c2ca8a97112a6e301c8c48c69227a4c84b0d93f124ce2f4459e89ad252e26fc3a791c31aaa5df471c8ff1134a266c4e491791b9238a44e294690d961b4cb3994332eae5ffc9b78c9d0d0e4c245ef978717d257dca658b4b22ae5da4ace954520fe416c1fa82f92dc64d02babd0672ce21d4c6698c5d2ba6304c52e9195083a3f64b4d952920ae31b498a962518ea464c992930b2a2a5c44a9b8c07231231a489e93212c364fc459e89ad25a2499c94b8d55137e5df471c8ff11c52266c94493ff134a27248bc8dc9138a51a44d996732866244cbc094dd17be416c82597572dc654b4aca9165193a440cbbf5067ace21d4c6698c5d2ba6304c8ca841d1fb25a6ca94905718da4c54b128c7523264c9498595152e2254dc603918918d244f4990961b27e2499c5e889ad252e26fc3a791c31aaa5df471c8ff1134a266c4e491791b921b4c4d997c51e3a419c489978117be51ecba78c9d1a823e6cb9a95f32261419ea8a97112ce2465420e8fd92d3654a4b128c75252e35544df977d1c723fc44d2899b139245e46e4875319a6574c6098c5d2ffe4dbc64e868717be51eabb8d4632ee158964e2822913594656b38875319a6317498a9195193a574c60989b5292a415c636931d261659cca1989c5134a2974aba92971aaa26fc714977d1c72266c94493ff139245e46e4974728d226ac7ec874f1366499cb12847507ee0fa45ef90672e6641648f98c072aba39c48c489ad167a545463482292e224c9ca908c7517a24c6c9848be92c365e1ca6593f12f3d5896b388a5d1fb2499c8ca89b5292a32744d99297137e59cca1989c5134a55d44de95eb13362724ab28d552efa38e47f891791b925d1ca3489ab0ea6334cae98c130e9e3174b8784370882419c82c807f23e602149bc89cb1ce204244d68b3d2a2a2d2c1149711297231d4b125195ace259cca1989c5134a2974aba8d27137a266c4e492971c525df471c928927fe45e44d98fd91b9251a44d5875319a6574c609874f18ba4c54a9689ad280208a4b888c7524ce54dc8518c6d232646549858b3d21fa326ca4a8c07231231a489e93212c364fc4b29843720ce41648f9918d1ce2457ca5c94dd2bd22f7ca2c5653a1fa326cb3896732866271452e89b313365d1c3a795d308ea5f6411c82310946438287ed6712ce650cc4e289a514ba55d44de8b3d133626cc7ec89ad045231d462e95d3182654b4a0097112a6e428c636919324ce4a5c4df95eb1aaa5df471c8ff1139245e46e486cb0da61d4c669931b2c3643f423a83f707de2f7ca9495f6a1fb59c44d28a5d21fa0bec3a98cd3138a59cc4cd89b31fb250ccaba89bd135a08a463a8c5d262a574c609952d28025c44a9b90a318da464c8ca930b2636586c9f88b3d0db6499c94b89bf2bd6349c4e495651aaa5df471c8ff11c524a249ff91791b921b2c369874b2e1e110493c8bdf2bee2fec5fc978303723fd4b0289cb01b62c8ca2c50fdace226944e2967314ba266c4d98fd9286655d44de89ad045231d4a9694012e224a5c4df95eb1aaa5df471c8ff1139245e46e494690ea6334cae98c1318ba43f4b29847117be0fbc8b295292dc64954a3d5297ace229744d29489133627244e294691356574cb3994332e1e1094bc482f52aca11c44d68441252e4c04a2590192e2d5d1ea3489ab2ce22974ae9967328664574ba38425011e4d444da9603030e05fc17a93532b0a4f7c4e35351ace25d1c212946913561d2cae989b32ce650cc36d935112aa449cbff97152ba14d464e289c72ce251a44d5974714ba10948ae95d32ce650cc17a935108e23c9c8b791b11e72501c94c516face22974b399433084a129c9a85747938a59c452e89bf27be271c2108fd92e8e38ec6e490531aaa4574a3489ab0d961b4c705875319a6574c6098c5d2ce650cc714916f136a3274a4a82552b22459c88e91cd243a4fa4be6958d03564ffc253947908ea426479e8bc720ae31b4a0097112c16301c8c48c69264e4c6cb0d89ad167a08a41168c75283d45beb3889bf27be271c210915d28d226acae99673286645bc12a96f1228945be4df93df22de2724b38874f13665b6c82996652d2659cca198a5d138e1084aba89bd1fb25ffc9539283224a5aa4490896f0ce21a14b6094e8a2df)))) (q (q (ReplayFast.packedGroup 6 0x3eb4bff5021a2f2272421096712efa36f46dd89b32ce640847d1825522393e4eb38899d2d2d517e7388f7328bd5abe21089bd2ce25df46de89b32ce650cc94b93f50e9a26fc8bc89c9138a25dcb578f931f46414c85590bb1f6e5a9ab57d13908fa5abcbe65297abb6428439a93c4a14326b485094032e2259c452e9297138e108471d946913563f64369875319a6574c609874b18ba4c544d9967328665d1c4e489c52aea08a4ac88e2918ea26d464d92672a6e1b6c9f7952d17a2428c985925518da3c74be29193181256ac98d8c692c3644f49f893092f0e3484753978117be51cc632933d256e2c8c59285c92e42220443e935d2e6245d498752b7ace21d4c6698a5d2ba64a5cb3989c728d226acba389c928662714ac88c9b045231d462e8c132142500cb889537214631b48c9931b2c363f649338bd1136a54b492a8f1d181256ac634913d26125e1c75397c52f022f7ca398c65267a4cdcbb4922f1a9e4c549f7930b27e2418c71d8e292e061084aba8d27137a2cf495b92c1261a4cecb9d8d4b219a50a4819947d2c0a5d4cbdb9783205646a29aec9b52ce226cc36d8fd90e96194432186710d061a14388913126ba4d647f990132d524b147d98f9eae8f27141149671133e372471489c5214226cc52e8fd929124a5c4e384211c765d1ca3489ab1c161d4c66995d318261d3c62e967328665c3c63a926725fe417ca4a902904aa3e149f4911d243a5f644df8d55045a4ffc0d881ab08da2f7c8cf82ef05f6459c90891cd28964bd489c824328f2587c7a08c9d2faa426282fd2ff2ce259cca198a5d252e271c21089c52aea5d1c7ec874b0e9e574c4d989b50db64e7c82f89bf2f6659dca60913927c252b48d89059235a58047e486b103f9417eb3889c5133e2974a449297138e1084a3489ab2ba659cca19970f2f120bd4bbc8367208e417c0a7815b1db6272c8b79301236205fc91152fface2271452e9297138e1084a3489ab2ba659cca1992ff289a5e2417a977907d25a0ca1a817f2ca94bfeb389297138e1084a3489ab2ba659cca198255034a4872a26c9bf2ce259cca198a5d252e271c21089c52aea5d1c7ec874b0e9e574c4d989b52f6659dc36d9139273e51348d894c127ee3f249f081a925fd4286b388a5d252e271c2108e3b2e8e51a44d58fd90d961b4c705875319a6574c609874f18ba59cca1996e321424f9c00b91e713924fa44cf89c51c523724aba93ff1daa26d464d89ad1e5236ec82f89bf1aaa529c74a8e01299e42641fb83ef07d2518c5ef94352ea648749fb81fd20b24de459e92672411529eb389673252e271c8f389c9138a26b4a44899f1e525c3ca3490a113564f9c00b94a705de512c820978127d238ec714919f27fd529e794967114ba59cca199297138e10848f389c9138a26b44cf9469214226ac9f380172dc65224b87846d08e20ed4b4183ef294e512a82fc2f520bd3ca6b389297138e479c4e489c5135a267ca3490a113564f9c00b96e329125c3c76d8f2905ea411cb41944a9e533b6cb388a5d2e8e59cca199297138e10844e289ad28d242844d593e7002e5b8cb0b94890e9e574c7949683074a3a54a6783ef07d250d490e93f703fa4164011801f26ee4a8479f84a71df258e48064e95ad063a547439671252e271c21094691356574cb3994332e1e10ec22884331d9e5f4c88a81fd08f6008c8b65683ace2297494b89c7084259cca19846d08e210cca314edbace2297494b89c7084259cca1982ef1db611c2794d6712ce650cc94b89c723ce27244e289ad133e51a485089ab27ce005cb0b94892e1e512c80c89cb1e525a0c759900d23da0d8c8ad802126e13b56b3896732866297494b89c70842479c4e489c5133e51a485089ab27ce005cb71961713665224ba3874f2ba65c3c12a911d243a5f640d2955b08ea3b5417d89ad289645fc9409683201945feb388a5d2ce650cc94b89c70842479c4e489c513665d1c3a795d304aa5f6423a94692dc626ac90e955b1daa06949f48e3b1c524ffc4cf90a127ce005ca44970f045a512c8bf9040a3cf2714a3496e32ce22974b39943323ce3c44a6189bf252e51a4b0b91e72ce22974b399433138e50347668421085e11c417d84ad2ba626acac895752aca3f643a59517227211f490d95930a3a5fdcbd95517ace259cca198a5d252e271c210842f08e212b47ec95752ba651a44d59591136a26b43a5874f2a2e08a41cf967727253b364e396712ce61274246951722ea3b328f3d4692dc6585cb388a5d29124a5c4e38421135659cca1991a928c611ec0c3938522ea45b424691e6a52f5d1ca3489ab2ce229747ec89b32ce650ccb87899b2efa27144e49297137e46548878411083a4a94a47938921da5894b7190a127ce4594a31901126825dbc00b9103205a122c17d89bd272657acb24901304ce5f444da5625ace226cc4d68a5d232a107494b89bf133627244e28fd92ce650ccb129165220649e44de90672bd654a2b12c9ad138a5edc1169067ace21d4c6698c5d2ba6304c4d990672a2a5c44a9b90a318da4c54b128c7523264c949858c07231231a489e93212c364fc47ec926717a22cf473892971aaa26fcbbe8e391fe226944cd89c922f237245ef8be927ae4244a6e978720b6549475397c52f7e5d34bd252a5ace21d4c6698c5d2ba6304c4d990672a2a) (q (ReplayFast.packedGroup 6 0x26d485090b529e24f0c937980f296e4dfc81e89bf11ce129c3608ed927125b7c7e990071eaa47ac4a1942128461acc7ac91a314a63dba96dd67113665224bc5964b135626b44da90a12ce650cc96d89c71346266cbc089c51392600c85a980f2dfa52dc4de89bf2bd6551ac01d67113664b6c4e29673138e266cbc589ad13465e049bf9117139226d4a1991f90c925224b2589ab1ce24184850970f278a600caba9565137a541c37b8669275a40744aa89112a8e5de4a6194b7011e05fc79a944ab0074284b3889c7133627244da9803136626acb399433221e1094208841d03e607b40ea81f5137e5dc4879936320f24f7c7f78ec70d824bcc93b9159201643b4a669389051e5eea96dc9b52142576cbbe8255138a4b6cbc893c513921d0c8d28f9503aa573a96dc9b52ce25df44e282552ce64b6c4d994892f164284a1990b52786496cc0794931392267473e89bd0842551c81592e4a92726d4bbe92f8af1759c4bc589ad292627144ce89a3136a42d47dc89c7139212c412a9671136659cca198fd908424be4a1b913f2ef6438c8d689ab246a122c86d5493938a59c44d98fd929125e2c3aa8cd3167a26b485a89b5292a32746e4945f18ba59cca1994931c5243e460990a913365a6c7f889c9251208a48d793ff18ea26fc6aa926725a25454b88953717a2301c8c48c69227a4c24bc38ed121c626ac80c961f17be51ecbbf925122060be4774843f08824f04a98561f845a26b2768d6710eaa334c85a8dc92ce650ccbdc96fd17be5dfa854d6712f161d546698c5d262a32744da949521f2304c82b8c6d263a4c2c714949313663f64a448e0b167a26b485a8dc928be59cca19970f138e4fd412a8421137e355488e9575250253144de8d27215246d4b8895911da2487480c9539278e27249f481a50356587c5ef8c7527fe518c82590b72196499c9688475215e5f1478e96d526364e34a6597872c365da475393f11a3a5b5cb83979520563e4a87cd671291226b485a90a12ce643e4bdc93e3138e4fd497c916704aa10844e4915d215a3c4c86953e3ace226ccb399433135a43e4bdc937f1fb242d4850899b27c65a6c4e496fd137a158caa394b713555e2e4da96712ce650ccbc889c92f16268c4e28fd92912590ca5f91f723965a04aac89bf13561094bbc95e32985472eb3889a329122714bbe90a12f222724c0196732866472c4df93df2cda56fc4d551f7ace25e2c4d194892ce6590ca5f89c52efa42844da97911392600ca1991f722724c4ca2891af2c0626fc887841d27be470c8449389077a43b4be751f7936a0944b38978b13465224b399643297e2714bc889c9286647dc60991af137e35549fb9603083a59c4bc589a3082259b47ec94892ce65e444e289c91b9250cc933977120465b8ca0196fd220610fc22089ad2c1759c44d18fd921424f14bbe8e392f2238a4b81945f2e1e5e04a25815b17be5c8aa01d67118ba26d4a4a94032e22582c603918918d22f44669978b13463f64b4d977d1c725e44714928927fe27144e48c9d2f1244f498497872efe2f7cbc089acaf1331d411489aca35f4284b3889b32ce650cc21291af2f1258d4a4e95a3137947de850967104a24f144d18fd9138a59cca1991f703e62554aba93e1137a3ae44d65643ace25e2c4d18fd9138a5e444e489b5214226ccb3994332e1e0e541c89643084a46bcbc4963505ea5de44de926308e2530c943844113565324a4e95e323ee09444aa89ad278a3ae49f05643af2227241c596712f16268c7ec969b13665224bbe8e391c525c0c94493ff138a42844da98031b9259cca19970f137e3554b4093df2cda470c60993e113564164b2195bf04a228649fb8cd3278a07f47be910f08221074b16976f20465b8cb28913921124eac37091bd021e48047778eed26c64ecc760901d2c920bec74b83b2aca359c462e89b5292a3f6493394032e22582c603918918d22f44a4489c92ce6594422697bcaca359c464e89b528065c444e289c92ce650cc881965118ea44f498497872efe2f7cbc089acac5b59c44d18fd924ce317498a8c9d136a525482b8c6d263a0944669930b27be52244e2977d28be59cca1990ed09e613e411b938922062d2c89c957f28025dc45ef97112dc65ccc865962d17a24954603931b266e4624b0d976918d24fc4a7693092f0e1cf4bf155bf938a2724b389673286656fcbd38f0f1e2a46a4bb79771221e43b47e7578b936a5e2c4e35089936a26cc89c8ee921124eac9c484890dc243b4a0891bd0222430275cd671136659cca1997811d72591496b4eb9a1423ae4946578baf222724b38967328665df412a842125f25c6489c978aaf234284aed9790aa7308b44d6577f98ba4c5464e89b5292a415c636931d2616464c98d961b27e226f4a2f977f17d25654a6595389f2759c4bbe8e29138a38ec12a96732e06434c8b3545fa14259c44d996732866517c7c99697138e576c7ec9297227e4dbca4491791392298cbc889c5204242d49fa97b91cfa245c7d889bf137a46d49649547136a0954bf29167030e434a94bd1ad2d2e271c4d986510c9e19244d597e5252e26d2bf2d697138e1084b388dbd1b7659cca19970f04aa580cbf2921d010a0694a1e5697ace2266cb4b529788424a5c7c996712ce650ccaba89c4a52f59c44d9945f252e5abc3a689c52042) (ReplayFast.packedGroup 6 0x411c7ec91392ce2491c8309587182626cc8928651167a1b6c7cf91ab13565cb44d6873518ea5224a9694012e223724a2f90a118ba59cca1995612bb65df49a393c51c7626fc6aa89c508fa11eca5c95911c524a74a948bdf193646cc7e69702a0c326b411489c4ae5b26b485092470e6a4baa823c9c5208e26c411689aca08f59c44e289a3138e411c23e91392bb6491c85089b32ce650cca4491ab13561cd436d8f632e5a44949e29061135a42d4c0793c324b649bc8c197c3222e51b4b548fa904aa26fc95488cd121a1ccc8039228a08f576c92390a1208e42d439a93c4a08f2714823920f1361411e4e2920f2ce252244d189c7208e59c4b3989a3138e52244d6916706c63b842329454a2cf59c44d19167193659cc8ba90a1248e1cd44d994892b5226ac8c78c752a5a5004b888bdf24ce2f445f4964b0db64a546098b3d135a52b4bff8fe91b9253149c7904b2eee5f14851946d2aa2445c97e80c3270a11948a450a39aaa26fcb3889a32ac23174a9694012e2242dc60495ab18d244f49849787214631bc98a90cb264a4c6c98f961b27e226749448e3b1c524ffca2f8fdd29b25654bc190b8a22f26cc88b867326e23fecaf2564bace226cca4489a322ea42844e395db2ee62714b3990612c9626b44d582290e6a1b6c91e93c52ace46c4a78925b24de0d9c1b196a9279226fca36911726e23fecaf28ff50cbe43fcb8d94611fcd459eb3889a325f1491eb3889b5248e459cbc589a325f15e2e8b392472ce2317498a8c9d136a5254bc58fd925b6304c82b8c6d263a26cca4489ad1ee639c46e4945f2ce650cc97c899b2efa47e4bc089c51c5208a49448e3919a62f7c8d793ff18ea4c2c4df8d5524ce54548c997332e224c6c6038bd12c3646245f493f118d2532c89e976926125e1cbb696fd220642d421f84412c15459e923978b1fb24b6c60996711366522459e89ad1ce226d4a4a8c9d1b92517c8508c5d2ce627249f48a6313362674bc889c51c524bac4e38e3b1c16496c9e193f527fe55848b38421169a2f7c9de89bf1aaa0d8ca008c75253a4b94b88904b20565bb49ee5247af163f6496d8c132ce226cca44964b13562cf44d68e71136a525464e8dc928be3174b3994332e1e44e4923925113924fa44cd899d2f224e1c4e28e291c76382c92d93c327ea558412a847d08f64ffc80c842125262d345ef89bf1aaa4a040d281b10356556cbe1947905de453c63a909913960ee4933974b071a4392928d2472ce2317498a8c9d136a5254bc58fd925b6304c82b8c6d263a26cca44964b167a26b473890611b92517c850967324a2268c4ce8fa9138a38a44e38e3b251226fc6aa94b908fa4ffcab0825523062f7cac6929d278e4c2ca00904b18ea5c4485797bf24ce3c74a9b9193266e5f1460496d526365da49c697872c365cec753922f1a3a4fc46a590631a9e590486690b91f5e56548af946d204e445c8069371229e3a847518ea52e3245640e681d120f1494689c978b1fb24b6cb3889b32c9626ac4da9673286649444cd93872b222712928c9b52f1659c44d9964b13563f6496d967328664944bbe95911389494694492472ce2317498a8c9d136a5254bc58fd925b6304c82b8c6d263a26ccb2589ad1ee639c48308dc928be59cc4e38e39138a3fc48fc8e29297246bc1148cd327fe2f7c4df8d5518ea4c2c933951523265cccb88931b180e2f44b0d918917d24fc463494cb227a5da498497872eda49447748ef51e354a4eb389673286609549495247a2725e2c7ec92db182659c44d9964b135626b44da9495193a372462e967328665c3c85a815d2f22334c4e49289248e271c71c89c5134638a48d793ff137e355411493df18ea499ca8a948f2e2254dc5e88c07231231a489e93092f0e56fc9fb968f2aea5594b0189bd00fe57aca25977f2baa0fdc5ef568fa2722714b3890b52f2226cc4d689c7134638e47f889c902b6053c85092eb02ba5a3cb2589ab20c2517cb87910f082210740f7938921da5dbc9cc843f0882272cb91801517be566483c5399a16a5e4485096712d1e59cca19939921c20e9424e846eab7f59c44d9978b1ce2592c4d68fd925b6491c4e389b5134642d4bc889c9227227148d789bf27be056c0a790a12d1e52244d5967328665c3cadf905900fe278c9bc924d2fb2443c20e81d1271243b4bb793d11d7a533480e8ee92c92272c17783bcafb342d4bc889c92ce226ccb3994332e1e5f64ab295d52895491eb389673136a0954bbe90b52f222724a1989ab21425a3c4d989c50842491c79252db93665e2c73894890c924b6c89c93ad0dc240f48e090b5208e5e2cb3889b31ce2192496d9139275a1b8481e91c1301e49bc8509673286626fc8de899d138a4f0c73e8421137a541c25395a12a8e5d74a8f51bda07a10844e489b32f1639c432492db22724eb4370903d238242d44da82552efa5224b8c89c52786453a8e0c9b504aa59c4bbe95db214259ccbc893c513921d0c25891c1237a49dc4df81d51f125c64b4c937906c6533281ed6711366192496d9139275a5224bc5964b135626b48509673138e27144d191f9291e40f49e286f71fde26fcb1a82f520d64dfa7f7d387138e42849ef88e71f123fbc3608ed927123d4c7eb90091f22536c8f5503dace244e4a4793871392271c4d189c513661924b2589ab135a))) (q (ReplayFast.packedGroup 5 0x304cb7e9781137a2f7c970951ca1db43fcb8796712ce65df487691b106c638a48238e3b12e65c0cab092f9193631d4923952d28025c44a9b8fd924ce2f444d991750e6a4284aed93c5135a4c3c59e904b1e3a3024ba095ab18de464c98d961b18ba31a489e93092f0e3a9c690931527de4c2c9f897c527ea35544df94f1216a5dccad494891b92517ca1996fd2f0226f469392bb17be585c9c7951d2292534460994af1ff143fe7ec92471366271c87f86511222449287fd2472ce226cc36d89c721fe38a471c899b25124ffc8238fd92a5a5004b88926717a254dc39a8c752e1e52246e4945f2142317498a9673286657ec64d93ef2ffe251494196e92262199cab7978318264b34603918918da31a48c9913d26364c2498f903b27e241f4a5689ad0cee4bac5ef96fd17d226f46938c032bd25ddc68f8c651a6e4cf48319337207244d4bb492ed19a541f6850925b135a41f49e257fface226cc36d89c721fe1cd4bff97492ba24b4c9c450ff9366244c7cf55fbace226cc4e289c7208e3f6492395a913561cd4b879489214259cca1995fb12a625144aa90ff205e1bb44d692eb2f0247e4b7e94b724165dcc9e289bd137e53c493797eaa05f40bc63a967118ba491ca9694012e2254dca4a92cd18da464c98a9325180e26cc4e290471fb2499c5e895a90db65c3ca448dc92ce650cca569295235a304c8d79189137e35546349595227a4c8498f927b0cee2f7c5f4909120764fc47f8977128c610748b6846d25ae565cbb04ff1a8025c445e88be92ce2271c71c8ff128be3174b7181ab24aa5f14ba78cd304a21d54a70527bace252b48d689b3138a271c4cd86db0e6a59cca19927b22624bf496293850e664ea491290f2a1ff59c44e38955128a26cc4e2899b0db61cd47ec9489214259cca1990ff2aa244c497e92c52afe4e14399920b244a1adc8d686ed235e4ea44df90f3a5ae43cc2269070abf731d4b388c5d248e54b4a0097112a6e52549668c6d23264c5499289b3138a271c71c8ff11336411c7ec95a91356499c5e886db0e6a5c3ca448dc928be4284b3994332bf65ffcac389ad167a5d2460991af25d65e04be491f9271226fc6aa96fd17be334c9e2910f2fa25b344de8d2717d25dd4985925b266643fcb02932121221ccc97e910b27e640ec0da938527ae48741f796e304624402b87d6711366411c7ec9489248e4284b3994332e1e44e4afd91ab13565cb44d6901920c21cd436d97ff224a561c7cf91ad0ca24d1c4e389c529f25d249c4910f2aca55d44de92d32f82580c4df807f2fa25b3487f93491fea569479f80db094e57544e552d3a5a64ebcab6910aa68f) (q (ReplayFast.packedGroup 4 0x27244e395db08424f14a4489ad0e6a26d48b8975b076208b48a75315ace2317498a89b32ce650cc6e492472a5a5004b88970f13924fa4531899b133a5e444e28e7d1c52271c71d89ad137a349c9ff956108423f6459e91b5193646ccbdc8bdf216e4ef463a92670db64fbc5e8939f26162fa460495ab2e8231bc6349193227a4c6c984961b2f0e4fc49fa9769266e4cf463294732f8a412c98794dd23aa3edc7cf53f5ace226744cd96732f224fd46aa89bf1c16517c4d996d7251a39c47b9925b2f264a0c84c896f1c055b5eb38899d133659ccbc893f51aaa26fc7ec8e0b28be26cc32186512dad4ef69de89c4a36746d4b38970f13925e447ec89c5135a298c11491b2a36b59c44d9970f139226744cd96732f224fd44df8fd92866491c85089c51cfa26f48da89ad0686271c2108755216a38ec7148dc928be095488e95392502531485d86db251e50dc9c196992e62552c7b1528f84aa59c4b398243251e4a4ab87d70f138a08a44d6570fae1e59c44d990471fb25224923952d28025c446e490a118ba4c54b39943318ea499c39a86db2a6e2f4487f95612bb65df4bb993c51c7645d497c90b5135a53c464d930f167a4fbc825930b1e3a5f1460495ab2e8231bc6349193227a4c6c984961b2f0e4fc46908ea71c5243b4941925b252a) (ReplayFast.packedGroup 0 0x9ad25da26dc8509671262a439c4cf89a5138a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000000000118000000100000000020002000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000000118000000100000000020002000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000000000118000000100000000020002000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 97, 113, 152, 183, 184, 188, 248] 0x100000000000000118000000100000000020002000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
