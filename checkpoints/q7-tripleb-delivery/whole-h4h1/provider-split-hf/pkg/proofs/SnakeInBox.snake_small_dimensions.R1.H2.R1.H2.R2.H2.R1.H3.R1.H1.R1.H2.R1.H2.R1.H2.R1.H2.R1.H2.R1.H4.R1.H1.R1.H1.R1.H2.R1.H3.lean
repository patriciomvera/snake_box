import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xb0d5a2b2)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11be3026e)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x129822)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14785e)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xd0d9a244)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13866927e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x176ee65ca)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11e80c)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13c8c8)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf7de825a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x161ebc576)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x12681c)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x144681286)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1348b8)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x2b9)) (leaf 0xd219c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb8d6a236)) (leaf 0x11018f)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a844)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12b8a6)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x15aeae292)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd7da8248)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13de744e6)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x109e0c416)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1558fa)) (leaf 0xde1ac1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x120810)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13365f27c)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xfe5f525e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14e8ec)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe35bf37c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14968b514)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x114e22442)) (leaf 0x19a32c6288d)) (.fork (leaf 0x13224444809) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xb4d62234)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11fe38270)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12a8a4)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1566a5290)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd45a1246)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13ae6e4da)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x106e06262)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1538f6)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x11f80e)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe214427811) (leaf 0x12f65727a)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xfb5ef3dc)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x165ec4298)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0xe05b9370)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x146685508)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x111e1c268)) (leaf 0x1d232462889)) (.fork (leaf 0x2022043e841) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 1 3 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xbdd742e6)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13b846)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf3de0258)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x15e6b5568)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdbdb024a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14167b4f4)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10ce12266)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x15787e)) (leaf 0xbe15c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x121892)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13f8ce)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x130830)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1706d929e)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe65c5250)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14d69328a)) (leaf 0x3dc3f8780ef1cc3385706e))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x117e2826c)) (leaf 0x1da3344684d)) (.fork (leaf 0x19623445883) (leaf 0x1da394668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 49 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 26 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 44 7 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb2d5e2ba)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11de34270)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xea5cd252)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x153ea028e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xd259d338)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x105603262)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1528f4)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xc357f2fc)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d653278)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x12e82c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x14c8e8)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdf5b736c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x145683504)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x110e1a268)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x63e)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(finish h)⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xbbd702de)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xde14427847) (leaf 0x125643484)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xf1ddc256)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x15d6b3294)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd9dac248)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x142854)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10ae0e41a)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x15687c)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xcad8e240)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13466127c)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xff5f73ec)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14f86e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe45c1380)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14be9028a)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x1368bc)) (leaf 0x1da3446688d)) (.fork (leaf 0x19226444809) (leaf 0x17a2ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 3 3 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 49 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb6d66234)) (leaf 0x31c3385709e12023c4300e)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x121e3c272)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xee5d5254)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x149862)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd5da4346)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x108e0a264)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1548f8)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xc758723e)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13165b27a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xfcdf225c)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x168eca29a)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xe25bd24e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x148689510)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x113e2026a)) (leaf 0x1d6334658c3)) (.fork (leaf 0x14622c41803) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 1 7 (by decide))⟩,(low h 71 [72, 67, 79, 87, 103, 7] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 17 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 48 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 6 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 36 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 21 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 52 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xbfd782ee)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12964b276)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf5de4258)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14b8e6)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xdcdb224a)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14267d4f8)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10de14266)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x18ff1862e)) (leaf 0xbe16c2784b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xced96242)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13766727e)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1025fd3f8)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x1736df2a0)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe75c7250)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x14f69728c)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1378be)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x19626c45883) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 4 4 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 19 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 8 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 15 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xb1d5c2b6)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x138840)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xe95cb252)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x152e9e28e)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd1d9c244)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x140850)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x103e003fe)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1776e75cc)) (leaf 0xee15c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xc2d7e23c)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12c651278)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xf8dea25a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1626bd578)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xdedb624c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x144e82502)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x110619268)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x2bd)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 16 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xb9d6c236)) (leaf 0x11318f)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124e42274)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xf0dda256)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14a864)) (leaf 0x1f63ac5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd8daa248)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13ee76282)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10a60d418)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1857032aa)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xc9d8c240)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133e6027c)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfedf63ea)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x16c6d129c)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe3dc037e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x149e8c516)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x115623444)) (leaf 0x19a32c4684d)) (.fork (leaf 0x19224444809) (leaf 0x1f63ac5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [117, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 25 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xb5d64234)) (leaf 0x10e18d)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xed5d3254)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1576a7290)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd55a3246)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x132834)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x17e6f52a6)) (leaf 0xda19416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xc658523e)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13065927a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfbdf03de)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x14d86a)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xe0dba372)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1448d8)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x13583a)) (leaf 0x1d234464889)) (.fork (leaf 0x20220438841) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x11d88a)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x128649276)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf4de2258)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x15eeb656a)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xdc5b124a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x141e7c4f6)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10d613266)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x18bf102ae)) (leaf 0xa213c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xcdd94242)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x136e6627e)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x101dfc260)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1508f0)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe6dc6250)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x14685c)) (leaf 0x1161ef))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x118e2a26c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15623c45883) (leaf 0x1ee39c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 8 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 45 0 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11a804)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11ee36270)) (leaf 0x3a43c86d0d61a834c49052))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xeb5cf252)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x148860)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x123816)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13a66d4d8)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x105e04406)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x17aeee2a4)) (leaf 0xbe16c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xc4581300)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13d84a)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfadee25c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1656c3298)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdfdb836e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x145e84506)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11161b268)) (leaf 0x1a232462889)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 31 5 (by decide))⟩,(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 5 6 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 13 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xbcd722e2)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x126645274)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12c828)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x15deb4566)) (leaf 0x2023fc7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x12589a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x140e7a284)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1338b6)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1887092ac)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xcbd9031e)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x134e6227c)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xffdf83ee)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x16f6d729e)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1288a0)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14ce9228a)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11762726c)) (leaf 0x1da3346288d)) (.fork (leaf 0x11e23445883) (leaf 0x1f63cc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 3 5 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 49 5 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 7 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb7d68236)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x122e3e272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xeedd63aa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x159eac292)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x124818)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10960b414)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x181efc2a8)) (leaf 0xee19c1b827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xc7d8830e)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xea1742a815) (leaf 0x13e8cc)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x12f82e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1696cb594)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xe2dbe37a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x148e8a512)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x11462126a)) (leaf 0x1d63346584b)) (.fork (leaf 0x14624c41803) (leaf 0x17a2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 2 2 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 17 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 48 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 25 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xc0d7a2f2)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12a64d276)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12d8aa)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1616bb574)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xdd5b324a)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x142e7e4fa)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x10e615428)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x2b5)) (leaf 0x1b235c2c857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x122814)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1518f2)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xe7dc8250)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x15069928c)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x11ae2e26e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x13a2444688b) (leaf 0x1da3ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(start h 2 (by decide))⟩,(cycle h [43, 44, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 15 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 30 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb155b2b4)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11c63126e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1298a2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1478de)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd159b244)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1386694d0)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x103e00260)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1776e72a2)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11e88c)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12be50278)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xf85e925a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1626bd296)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x12689c)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x144e82286)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10fe18268)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x2bb)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb956b236)) (leaf 0x11218f)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a8c4)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf05d9256)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x15b6af292)) (leaf 0x1f63cc758bb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd85a9248)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13e675282)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10a60d264)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x184f022aa)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x120890)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13365f4bc)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xfedf625e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x16bed029c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe3dc024e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x149e8c288)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11562326a)) (leaf 0x1ba3346584d)) (.fork (leaf 0x15224444809) (leaf 0x1de3ac578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 25 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xb5563234)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x139842)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xecdd2254)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x156ea6290)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xd4da2246)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13b66f280)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x107607262)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x17def42a6)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11f88e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12fe5827a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfbdf025c)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x165ec4586)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xe0dba24c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x144858)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x111e1c436)) (leaf 0x1b234464889)) (.fork (leaf 0x2022043c841) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 1 4 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 21 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 51 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11d80a)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13b8c6)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xf45e1258)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x15eeb6294)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xdbdb035e)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x141e7c284)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x10ce12422)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1578fe)) (leaf 0xde19c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xcd593242)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13666527e)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1308b0)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x150870)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe65c5388)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14d693524)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11862926c)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x13623c45883) (leaf 0x1ea3946a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 8 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 44 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb355f2bc)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11e635270)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xeadce252)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1546a128e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xd2d9e33a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13a66d280)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x105e04262)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17a6ed2a4)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xc3d802fe)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12de54278)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12e8ac)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x164ec2298)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdfdb824c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x145e84286)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x110e1a432)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xbc5712e0)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x125e44274)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xf25dd256)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x15deb4294)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12581a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1428d4)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x133836)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1568fc)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xcb58f240)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1346614c0)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xffdf825e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14f8ee)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x128820)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14c69128a)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x116e2626c)) (leaf 0x1da374668c5)) (.fork (leaf 0x1922a444809) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 3 4 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 49 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11b806)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12263d272)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xee5d53a8)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1498e2)) (leaf 0x2023e47b8e9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xd65a5348)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x141852)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x10960b264)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1816fb2a8)) (leaf 0xde19c17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xc758730c)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xb215422815) (leaf 0x13e84c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xfcdf23e2)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1696cb29a)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xe2dbe24e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x148e8a288)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x113e2043e)) (leaf 0x1d63346588b)) (.fork (leaf 0x18622c41803) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 21 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc05792f0)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x129e4c276)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12d82a)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1616bb296)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xdcdb2362)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x142e7e284)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x10de14426)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x2b3)) (leaf 0xf61ac2d84b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xcf597242)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1376674cc)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x102dfe260)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x173ee02a0)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xe75c738c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x14fe9828c)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x11a62d26e)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1d239c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 4 5 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(start h 1 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 15 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 30 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb255d2b8)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xb613425843) (leaf 0x1388c0)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xe9dcc252)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15369f28e)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xd1d9c336)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1408d0)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x131832)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x152874)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xc357f23c)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12ce52278)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xf95eb25a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x14c868)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xdf5b724c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x145683286)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x110619430)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x102a03) (leaf 0x2bf)) (leaf 0xf61cc35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 16 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 9 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 5 4 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(start h 7 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xba56d236)) (leaf 0x11518f)) (.fork (.fork (leaf 0xa213c25847) (leaf 0x125643274)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf15db256)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14a8e4)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd95ab248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13f677282)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ae0e264)) (leaf 0x19631461883)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x185703604)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xca58d240)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x133e604be)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xff5f725e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x16ced229c)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe45c124e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1458da)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13683c)) (leaf 0x1da374688cd)) (.fork (leaf 0x15226444809) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 6 1 4 (by decide))⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 49 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xb6565234)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x12163b272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xeddd4254)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x157ea8290)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xd5da4246)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1328b4)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x154878)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xc6d8623e)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x130e5a27a)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xfc5f13e0)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1686c929a)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12789e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x148689288)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x11361f26a)) (leaf 0x1d236464889)) (.fork (leaf 0x12622c41803) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 21 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 52 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xbf57723a)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128e4a276)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf55e3258)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14b866)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xdc5b1360)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14267d284)) (leaf 0x1f63b4758cb))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10d613424)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x18c7112ae)) (leaf 0xba16c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xce595242)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x136e664ca)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x172ede2a0)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe6dc638a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1468dc)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x13783e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19623c45883) (leaf 0x1da3ac668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 4 3 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 8 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xb4561234)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f637270)) (leaf 0x1111d3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12a824)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1488e0)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x123896)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13ae6e280)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x106605262)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x153876)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xc4d82302)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13d8ca)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfb5ef25c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1656c3584)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe05b924c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x146685286)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11161b434)) (leaf 0x1b232462889)) (.fork (leaf 0x2022043f841) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 1 2 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 40 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 5 7 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xbd5732e4)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x126e46274)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12c8a8)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x15e6b5294)) (leaf 0x2023fc778bf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xdb5af24a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14167b284)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10c611266)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x188f0a2ac)) (leaf 0xea1942a845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x121812)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x134e624c2)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1005f93f0)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x16fed829e)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe5dc4250)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14ce92522)) (leaf 0x1de3ac5786f))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x11762744c)) (leaf 0x1da3746684d)) (.fork (leaf 0x13623445883) (leaf 0x1ba354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 3 6 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 49 6 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [117, 87, 55] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb8569236)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12b826)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x15a6ad292)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x124898)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x109e0c264)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x102175) (leaf 0x15587a)) (leaf 0x620bc1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xc8589310)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x132e5e27c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12f8ae)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14e86c)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe35bf24e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14968b288)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x114e2226a)) (leaf 0x1ba334658c5)) (.fork (leaf 0x18628c41803) (leaf 0x1da394568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc157b2f4)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13c848)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf75e725a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x161ebc296)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xdd5b3364)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1438d6)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x134838)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x2b7)) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x122894)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x137e684ce)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1035ff260)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x176ee62a2)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe7dc838e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x150e9a28c)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x11b62f26e)) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744688b) (leaf 0x1de3ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(start h 3 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 15 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18bc6634d7588ee1cea6b9c743075602140c64d7185d21d3c17182f50e9a1c246b34d6f81da03bc6624d6d8e860eb4044818c9ad71c3437f83869ad30eb41bf4d678b821a943404d658c0e182c6614d6385761cea657c74b0c2e32bc30d4d618482091c6624d5f97722f2268acd15143d357668a8a1c9ab7345450d4d599a2a28626abcd15142d33a667489389aab33a449b4d5399d224d26a8cce91265353e674893099eb33d44954d4d99ea24a26a5ccf5124d352667a89249a8f33d44914ce799ce24326a2cce71215350e67389089a83339c4834d3f99ce241269ecd0911f934ee67988a69a7333cc4524d3799e6228a69accf3114134ce67f888499f333e443a4d3199f221ca67dccfb10cd33be67d88649a07215c6818cef109134be68188449a5b1ce420e4d2b8e72106a694c7390831349e39a84129a4b1cdc0f64d2383b217243a64d2181160b5406f4d1f896e147268ec51f0956140a68dc74d0b7e1a943414d19946228cc68bc1eb0e9134565098ccf1429344e48784b3122134460ab873e9a1f1bac39f80590e9134363a3821b17ea088a631c73d0a061f442804ceb90fa21fc672c44d0e81339e4808ccd120533d648f892119e333c425d84bd0e8604b43a74cf18e7e04a40958743097e1d3a676c90f0f2e2442674c92d19aa24ba67bc4650e89341e47688eb11821e444614d0b81a6235a684cd0911ce235c67e8d091a0233cc4738d0b112e229c45c8d0919e633fc4738d0b11d2233c46888c1118622d44528d07112933f6455878f1159342e46b888d0f06223a684cd091a1633cc4548d01113633f44458cf910f633dc6748ced19e233d46738ce5178e2f144054ce599ca2062673cce7104d33d667a883099e333c441f4ced99da213a674cce910bd33de67b886c9a1733cc6808cff19f233ec45e88bf115622b4453889711322234443887510ce342c6778ceb108e2124421883718c620d2685c85701ae2142684ccf31a0233fc46988d51182230c68288b9114e2264683c88510fa1dfc43f4d0591862304455878b1159340e6818833199220d2681cceb106d33ce44e8cd3113d340667f8cfd111133fe67f8d0119e633bc675885910b6214c4238849108620dc63088349a0333ec4344cff99f221da67eccfd19f633dc4354cfd99f221e267dc86119a2218a67cc86f199621c267bcce919e62172674cced19d22132676ccf119da20f2678ccf519e220ba67accf519ee2f145e1880899ef339440b4cf599ce2092679cce919de212a674cced19d220ea676ccf119da20b2678ccf119e62f0c5e0880699e7339440a4cf199ce208a677cce919d620e2674cced19d220aa676cced19de2f045df880499df33944094ced99ce2082675cce9105233ac6768bbd17762002676cce5101d33ae673881c99d333a46758bbf177a200a675cce5102133a640f8ce78e6e206a672c7331019338e00487cf0015338600487cd0015337e00487cb0015337600487c90015336e00487bf0015336600487ab0015335e002876d000d3356002876b000d334e0028769000d33460028767000d333e00087650005333600087630005332e000876100053326000875f0005331e39c87350eb1331639b87330ead330e39a87390ea9330639987370ea532fe397800a997b1cb40054cbb8e36002a65cc6f7001532de2eb8006996b17540034cb38ba6001a658c5d1000d32be2e78006995b17340034cab8b5e000a654c5ad0005329e2d58002994b16a40014ca38b4e000a650c5a30015327e2d0800a993b13540034c9b89a6001a64cc4d1000d325e2678006992b13340034c938996001a648c4c9000d323e2638006991b13140034c8b894a000a644c4a30005321e22b8006990b11540034c8388a6001a640c43d000531fe21d800298fb10dc0034c7b886a001a63cc433000d31de218800698eb10bc0034c73885a001a638c42b000d31be214800698db0fe40014c6b87ee000a634c3f50005319e1f9800298cb0fc40014c6387de000a630c3ed0005317e00383eb0009317600383e90009316e00383e70009316600383e50009315e00383e30009315600383e10009314e00183df0001314600183dd0001313e00183db0001313600183d90001312e00183d70001312600483d50015311e00483d30015311600483d10015310e00483cf001531061e48008987f0edc0044c3d86ea002261dc373001130e616d8008986f07f40024c3583f60012619c1f9000930c60fb8004985f07d40024c2d83e60012615c1f1000930a60e08000984f06fc0004c25837a0022611c1bb0011308609c8004983f04dc0024c1d826a001260dc133000930660988004982f04bc0024c15821e0002609c10d000130460858000981f027c0024c0d813a0012605c09b0009302604c8004980f025c0024c05812a0012601c09300093006048800497ff023c0024bfd80de00025fdc06d00012fe6034800497ef019c0024bf580ca00125f9c06300092fc6030800497df017c0024bed80ba00125f5c02d00012fa6015800097cf00a40004be5804e00025f1c02500012f860028023000d2f7e0028021000d2f76002801f000d2f6e002801d000d2f66002801b000d2f5e0028019000d2f56000801700052f4e000801500052f46000801300052f3e000801100052f36000800f00052f2e000800d0005) (q (ReplayFast.packedGroup 6 0x394e7298ced19d233d46a2891d19ce34ec69c8d0919fe340467988fd11d623fc4558d051a1622b445588ed11d621f443f80b108d61cea685c8851132342c45588eb019e2232685c8a7112a229445d88cf1a16238a69ccd39116a34f468388ca9a7734f46838d3b119e239468488fe99db39144a34e5392b62564729894919da252a729cd45123235346aa8cfb9c8a25126a2cd4519f633e44728e531a76234267dc8fb19f2237c46b88f911da1e4c4754cf99ca623344658d051cab34dc4584e539a6e34e445b4d379a6e394c72a8cf919f639446814e5599d6220a729ce41112539464288bf510a5393e5028cd9140d393651f8cd7148139263a48a4d042a293a6e1cb011b862c0a725ce4b1c921d345b086e316bd392e3a38e4b1c921d345af86e516c1392e39e8b5f06be2d82724cb5f1b8a2d826d5cdab171238345c34dab8e9a36ac5c48e1b170d36ae6d587509a672ea46708baa9c8f2ec46718bb29a7734e445d8d3b1c82340444b4d399a72391c6758d329c8f390444a4ceb90fa1d0443f8ceb1b121cea722c93b0e8a13dc49e4e43831a1d0a720c88d011a223a71fc8eb11da128424d8cc69c7b0ffc2374c178e7e055c60b815a9c77334c6624e39880a141271bcccf040e072c0e14de98e760af41598de91afd38d65a3833b169138ce36986c09c63116c22e8cc29c5f1b443604e2d968e0cb45a44e2b8e9a1a0c3f986849c5318543a54e278abe1d02647c73f1ba2323c28c4e258e8606540c68083198a06740cb875a9c47020c6624e21937e27042b687409c3f2b4c56a8dd70c821d2a70ec6bd0fc61b1270dc3971c1a1d3270cc3850ea1385e3a48d61198a013c6cc4c2d84de30b41394e1583d20c42709c6650cce330a708c4ff0e79383e27187449c1b1c2c3a04e0b8916331a61ac747044634343a68309060630d460e8cc49c1330ac6624e0785760af4702c4750e75380e092818c9c030c8c1928cc49bff0bcc1788cc09bfb17fc3028cc69bf71d2c30d87f30c3937e630b874a9b730e54171838a9bdf19fc3a64df18db21b4c36e874d03aa086a644c49d093e1d726dec6a70d461a843528cc7092e12643ae4d9d968e1aa45a44c7f8c7a190c6634c3d99a2060461e806a9bbb1b442ec86bc9b8b0d7436d87469ba3145c39f4d8183d21d226edc743023e067c0c74bf580b61d225f1c9bf034a27025f4c44108dd372e39f87491b960d9c6d8823302ae30ac60b8cc497cf2f9c5f48be317ca3324018803717e62fd401a80330e761cf46ed8d811ba2368c3a883c50e7a1d1c3a883c30db21cec3a2858108be13846c685771b8a360c6ee874f0dda1afc2ec874918fe0b2c6ce4dd19b021d446ed803300621cec01a8bf517d22f8c6648dd11b7a0f143a883c30e8e1cf426c86d90e8a16042cb8d8d0aee32242308cc30bb21afc3758df10e9d36f65f88be317ca36f40714df18e920b446cc4d8180661cf4018873b1b0237c46f74df7971e0ed45c84df18e8a16046f84def9bde00cc01a8bf517d22f8c6fb873d0e8e1b6439f87491b3208dc3a783710cd236e43a24df78e7e37bc5fa8be917c6372a6d5cb87171236ac380874a9b032f945f18bf11bde039c6e880e30f022fd45f48cc90e92365c6cc823703d61bbc6c04df58c6a18cc6634df38bb219d435e4df18e8a135c22f85931b4937be16587489bdb1e640ae4ddb97ca2fa46ed82a09bd719b43358cc29bd3111c3a54de7846e1d226f2c9771315378e30f874a98ff31fc6448cc29bc30b7c6e04ddf867e1d6a6eec73f196e1e6c6c14ddb85961d226eccb7319ba2dd26ebcad305062b526eacb4716921abc3588cc699171e040714d818e861d3c25c87131b021a526e6caa71575374e5868cdb161d37265c98dc89ba336f4019803500621cec5fa8be917c633246e88dd31b9a1d1439e87470db21cfc39284e11b1a1d2411b83710d7e1b0c2ec8c8b18fe330a6e6cdd3006600d46e88dcd0ea236f40188bf5006e2fa45f18be51992367639f87470e761d24154823706e219546ce4dd39b7a2fa45f282a09ba337343a883c317d236f45f282a09b9f0b8c1c04dcd8e7e36f4019873d006a1d1c5fa8be917c61d246cc8dcb046e0dc43a786690db236e43a24dcb8e920d9c11b4da99b522e726e4cda9173536ce6d9874a9b8f1a8c350875c9b8b166c3a24dc385ae1d226e0c395071136fe34d874e9b7b0b2c3a44c958e7a160464a4dbb83b636ea64ac4e1192936ee2e3874c992b1cf427f8c9509f936e627087230d8536de1ca83829b6b12b46634db384ca1ebc1334db18e7e0d9c6c14daf8a4214943ae4dad968e0c9c5a44dab970e0e6c5c44da9972e337c5cc4da78aa2153c6614da58fda15da6d1c4d90e8a16042c9845f0e4a15da6cec73d0db2367c1e285d90e8a36746d0c4e10d8532066408cc29b3f0f1435f84e10e89367639e873b0b0236342378c8b08c2330a65bc1610e7d36062a68d80990f321c65b8cc69b3726fc0cd89c0995f32bc3a54d998e92365c3d982369b2f08ec3a44d9599be0ee26c9c2d10e91363639e858109c236326c8c3830ea1363e2db85f49b1b1cf420586d909f9362e10281ff1981362603c844f0e95361e09383109b0b0a0413e8cc49b07056c39f4d818ce219cc6614d7f88e61cea6bec2e91af70eac1bf4d778c5635da6bcc2bb054532be657861b1aef) (ReplayFast.packedGroup 6 0x357e5d18d5e9b532e546d44dab970a36aa7bbcb831b553a565c08e949eeb2dfc74a4dd996ba37626e1cb5b1bb139465ac8e509a5f2d5c6974cef95fe33ba698cafd1a61374e57d8dd31b862c1a6e9cdd316253dce5608f71955a3dbe54e8f6d951239e65398d199c92297a6a0ca2f1a8135265168d489a9728ac6a54e4d944e354a724cd571c9239345128d19146939367268a429c9339245284d1593ea34526aec9f31ab9356e4f88d5a9c9f27b46ac4d579ed6355c72789eb1cf227ea727ce4f14113dae4eb8f6993863d9e4d78f6593323d8e4c48f6192ea34fe4b08d479c8a25326a7c8f11c8139167258e451a9e351c48988ef1a7d3916722893e9c972364699c8af118934d64218d349c8f210469a4d5f9abe391c6998bae9c8f391c5db4d5f9abe392c6998bac9c97391c5da4dd99bb22dc47258b669bb337645bd4e519ca22dbc7258b649ca337645bc4d2f9a5e2db47258b629a5f37645bb4cef99de370c5854cef9ba62c5a698cd311b862c22698cdd3162933ae6758dc3160933ae6e98b109a8335046758d19147933ae7268a4a9a83392452c4d499a92350468c8a3a9a8339345244d499c92295a6a5cd4b1a92346451c4d499c9a291a6a5ce4914a9354e6a98d4b1a3228da6a5ce4d1489354e7248a529a2b34546a98e791405354e7278a109abb35746a98e791401354e7278a0e9ab7356c6a98e7913fd354e7278a0c9ab335646a98e7913f9354e7278a0a9aa335446a98d43122e352a6a8ce45128539067208d511a92350448a4e419c8a250269acd351c8233ac6988cef1a5e39427afc4b50e813d762068e930e753d6e57b82bd15e9382666787470446343470481c29eb32fc43a380ef17ee03fc39d821d057a11ca6c9c5dd1b260a8273acad315aa387c73a4e87856e3a1a737c74f075239ba71cc73d0a4638e27abcccb014202140384db79b6e1d426c0c6eb0e9e1bbc6c0831a9b7b332c044807099131a843518c891b793d5666781cb05c2070a7a9cccb00ea01c25f4c73b08c22fa26cfc3c31b3d347668e873c9ea31d0c186830f03193d3e682859c9afb35f43a84f4d8e7611c43ec8d749e970e0c3a84c8b9916039a6d2cda50e893d2628c873e9e8f0dfc3a84f4587121d427a1c3110e9d3d0666c85a49e7f146c39f4f3d8a3a1cfa79dc5050e793ce6130874a9e6f333c2d84f358d021d32799c6970e9d3cc634f874e9e5f1a643a74f2d99be1c72795c6950e9d3ca634e874e99c333841e54f2781921cea792c46f0e753c8e236873a9e4311c439d4f1f99a6116278ec61d0e953c6e30c874a9e3333c439c84c09e2f333c0e14f158c361d2a789ccd10871336e66d865a9e2317f43a34f0f8bf61d1a786c3030e99333666681109e17098c3a54f0984d21d2a783ccdb05b93c16133874a9e07332c0384f01819a1cea77fc0cb0e753bf610d87469df733240174ef982ba1cfa77bc2190e8d3bd6184874c9de70c043a64ef1860a1d32777c3070e993bb6189874e9dd70c6c3a74ee986321d3a773c3170e9d337666e83769dcb056439f4ee382aa1cf2770c14f0e793b7e668806a9dbb052c39e4edb82a21cf276cc1530e793b5e0c887429dab064c3a14ed3831e1d0a768c1950e853b3e11a87489d9b088c3a34ecb84421d1a764c21d0e8d3b1e341874c9d8b1a143a64ec38a021cf2760c5030e793afe27e873c9d7b1a1c3a64ebb8bea1d1a75ccce10e553ade2fc87469d6b08f43a44eb384661d22671cce30e613abe33e874c9d630e043a84cfd8aee1d1272acce3079933e6194832f0eb53a4e02380450e8e104439e4d439a863a4c47a88ed11d633e474988f51a0e23ac47688f70922235c46d88c71caa22ac67b88ac99f303d439d4e939d2633e446b8cfd1d623a4c7578e55119222bc69a8e4119d634c46778e511a5e21043b988429d633a4c39d88c3118e3abc72a4cfd9182231c67e8e549d5f22ac05288ac9beb2b4c6fa8ad49d5b053439e4eab8e9e0ec43a781271a753aa605780ad19813a9e39d857d089635fa752c73f028604846884ea38e7e046c0b28cb69d4306c402980de9d3f25c429389729d3b1cfc28f8d1e9d3718e431f875c9d331bac74bc6c30fee1aea728ce5110a933e667c88de9b5736ac5c64e959b562e2a749ccf911c133ae67588809c8339044484e918dce1b0a747c743011606c47214e8d8e96170c32686169d1717dc3a34e8596d22dac742836d0e9d3a261b483610eb53a1e3a582bb05821d1c2e1861e9d0b2da43768b6a9d072a141248a869d0326fc2b089c09cff2b4c3188ad49cfb14cc0c18cc71cf7335c6624e7993f234144fb4e77939a273c4df89c1136a1ea44d64e758c761d72739c2a10f120aaa738c21f0e8d39be0f4831a9cdb049c18c4e6b8e8e088c3b8821e9cd31d0c0ca8e430632300c7004e6782be1cfa732c12502461d0c2c7873e9cc70a9c3db82a09c2f1d2410082d11c2d398631686290eb9397e3048d7b9af61d4272ec73b019a1dc40644e5b8e9a07541ca83029cb30abc16482aa9caf0d9c09f834a9a07176c20185f49a7b13742728cc29a171c9c20a4d058e8a06e42cb873e99e71d1c63a8c7d0be5340614c86310e9533fe11c87489a1313cc27a8cc29a730c543a74d3b86d63852673ccc907f533d627784e7198530a660a8c29198133a613f827b0eb533b65428255150d))) (q (ReplayFast.packedGroup 6 0x379469f8e9f12bd427612182450eb5426e6b081e31d6942667418a7914b6299284bc2b7055142565478a911d06296c6ab505f9d0a2d0482f8fa31bb23944849cda91eea37248465091855640441068feca06b0f143a887230e89394e35483370e9d422e36886c4a06f16ec6f74f7d9a6a3df481b895d1a26422c729503799f6394a689d0511291391e58c8fe1163534d64878d35121e24447238d130e81391e08b873c9a6b1d347af89109d0b3a143a45025a04a34d47ae8e46a04b1cf48128d3520ba1cec2078e46a04b1d1c72380491a6940ce819874b204a40dc3a34f5b95ee2bd48478f5b206a1d1a847d0710e7542365d38d5ea11735447bd50899d3e252a843c74b0892190c7144d3b9a761d3a6f0c75107523782842ca7114f1420e35a86b3198d414e8298fe5198932d647680f511d53f5e3a68747198e3f5c2df8cb51e21420639d848b080e400c83fc7d71e4141f6246848f0eb9400e801873aa0f71d2c691844b1bf141e63ec8de299cb33942258db2a0ef1b8c83acdc50e9932b60e690729d173a2c6568ebaa0e7079c78b5071a0e219541628746a0e319443a54c7998fa31e4791502780fa409a837c49509261d72836c21120d70b2c739501b95462ae4565901aa0d3092c66250678e7a147c2558d1d0faa3cea832c07b204d418e28f8cc6a0c32d047d1901720bf2d345a78dad166e2cea720c97102ea25ca6cac3991b29341e5598ac715b535166a28d071c8141767238e931a69416e547905994ca29e282bc9710a6a25ca82acb470d6a2d22829c74b00ee0a046d9505192e205b44b9504f95a60a4c56a504d8e7a33147db803d1dc1412e80f8e109dd30ec40f4826f0f7a09e269cc74f1a721ecc77450498e7a12ac29a8ec0a08f2cac59d4ec38116037a80ed01d1d8541164b8853312e5410e4cb899e98ff2b4c63f8ad4a0831b6435e503f9bc6320c6fc503d84260834660503b92e214b44b95039809a3b9281bca211b76288a81acaf51f662bda819ca211a46288a80ac321202940c62e18688a0373e547d88f9715da3e64698901aa05f12bc3538eaea05b110c661502b82e63372814cacb15bd409e0398f02a04b28847f58a22a047015c7e350219d7e31dc760501f8d9a1b5c3ae501d8fba384280dcf9d1642405c5978b3f169940661688e729a03340466250179f4a39446d48f751aaa37246a15015863e1d6a806d00d0e9d404e36c84d90dd61afa808c2a70f720a8a807c99f1369403618f83631dd1402e6f78c971d7940266bd874ea00f1d1c36885c3200b3aec63c8f10a007101c2458e04a0031d34368865d1bd13ffe1a78e569ffb1d2c2e187091bf13fee3a3840b0dc23aea7fcc73b0c96102c7fbc73b0896160c7924ff59d1e3fcc6788f2a9fe71d0c1d881271d1d38363868e0d0e953fc639d8489088a35fa6f4c74d1fa23f5a746c74b0e123a326b1cd63057612246f44fef9e8e0eb43a14fed814e02a46604feb9a46075c3a54fe99dae1e6476a4fe7814e02a47dc4ee38d961b12770c73d1dc21e547714fe58e96074c13e8f0899cf10046734fe389be136c6614fe18cee1d44177866f0e9d3f7e76487ad1d953f760418ed69fb71d3438485c31e693f6639d8447091235fa7ebc74d1d7a3b142df8fd5895e331a658cec5196237ba7e9c65f0cc2330a7e8c6a50d4e331a7e7cce50e7537b639f8ded1b053f360d681b30eb53f2e3a58fbd1f6e01dc6d94fc983923c5a7e3c039015204f477d4de19bc21d427e2c751075a3d1c7e1c189030e33027e0c74700763ed27dfc1cd1e2d3ef60b281691b093eee0908ccc9f730bb41758cc09d5b3b743cf8eac9f6f05940b48cc49f6b1d1c0ea835b1df93836706839b0e993ece163864d0e95329e6558ca71e55348e69185c50e8d3ec656f8ae11bae2b1c5548ab29f5f1d3c1d881251e853eb65948b3c99d72c7457c8cea9f572b5c5744e499c922b227b1caaf15913dae5578ac29ab32a2c54f4d5794c229d2726ca6114f5393e7278e4c9aa727144ec4f69933626c268cc99b136d34fe69f898a9c8b39144b44e79929e25a27b6ce4512c53dbe4a789629ee73dc47b98ad89ee339247b88ac49c9339247b78ab09c9339247b68aa09c93392473c8a8c9c93392468c8a769c9339247b48d531aae28a2724ce4914c53da67b48d591ed627ba7b4cf671ed2276a7b3cf651ece271a7b2cf611eca26ca7b0cf611ec626727b0cd3f1ec2263269fcd471a7e25e26a3ce451a8e2592722cd4f1c8a254273ec52d02f639f27d4c659084d3e9e37984249eef1c643074dab8e32130a699c7290841392e393853c9a6f0f1c1cf4d459a8a34da720cd4511b6390472588f29a9f35146a78d3311b9370e6e18daa9bb337647bb4fa59b863dda7d1cb4516a53e865a18b529f3f2d145a84f9d96862d427cdcb2316693e665918b329f2f2bc46774f9595a22b927c9cacf15c93e465688ae29f1f2b3c5714f8d954e2af27c5ca81152d3e265418a989f0f35045364d1593c634527c2c9e51a293e0e4de89d09f0326f44e94f7f9326269a729ce5313093df672989829a6f236c6a74d459a8a34dc4594d45915e23226afcba11abd350e5cf8d5e9a9b2e845d24d55973e2e927bdcf7b12d933ee7bd896a9ca73dec729896e9aa335444a94f7b9ef633ec6aa8d4d1a86351448d4f7b9aa2255a7bccd5112a9) (q (ReplayFast.packedGroup 6 0x460e8aa83450d8546061b58d86a2ff37141af874d0da61cf28bec08b059a09ba7bdc9e91b96279a7cdcf9b1ef645ec4b34f7b9ef625fa8bdc97112e6257c3d2895ca1d32d1c8748b48a2ab45543a44ce788c6339a8bcc74d0962170c757ceaf0ff637ba8bbc74903c209dc6198d96a2eb092c3a44d878e9e0eac6c34f358e9a3cd43f88ec4a2e7151c3a0517188ce11a4661516f8e9201641688eb29ddb05ac0b3875a9a771d3c69d836b03d21f04776516d95962cfc56f9149220145ae1658f80a2d33c5485b9167857a1d1a8b2c2d1207a0a827c0c2011f0133d639f8cf51ba1458e8638f6b95b62b7473f8abf1ed542ce39e84052165458639e851f095a3b028afcd0f1a2142ce63990b2a2bb0ae43ad4f8185660aaa796c7031e593e0e7c18f81137e27044dc89ad0f5226aa6d2cda519fa0f143a84d4b83ca0b2c13750c5950a2a1c74186030e8d39a6734874e9f2f3e5c8624cef99de43127ccccef1f31356e6ad8d4a99f733ec4bf4f9b9ef62602862d0c51f3535068628b309a9335248198d4114dd456e6a48a6aa2b335245344d3195de34c28abcdd70e9631fc298852f1ce945568aa874f0dd60dc439f515586da1d226e5cdcb0e8216240d5873a9b971cf42c28740a1e743cc6e5514797a6451a656c20d19594536325914ca2a70b2c10082a89fdf15143a885470a7e3fba6e0c6690ea219743378dc10e99340e68187469cdb1d3c1d58e6c9acf359c3a6510b9c1a0e72888c2eb222138b65a38b491c5a442a874c34321d142de85b874aa15f42bc39f4fdf9fbe1d1a70dc3c51c361be470c4e799ef239e28a8c07f01c93a2e36c8e8aa29f0d5c1a9875aa29b112c2e187090c41452e2e18746a2932bb46984c8f8e7e1bac64751479f7241ca7dfcfbf198145162058f5d1df9450e39e83ff1ed945063228cdaa27f01540734eb98e0e3ae289ec2e505ce330288cd1190e81446e88d874ca2770b441564cf7815633dc39d4ffb8b863fea89cc0e50eee039a89bcf971f3144d66ce874ea25344a4892875aa267351c8648de520a22572898c0e50ef203a26e9cadb218f431c5758dd29fd33fa43a150638a46418a897c54b0a92330a64dcc9b198d44b647680f911d542963a68b2516562d047d18fa51b5242346e48f75214a3942895cdad1baa1d3a892ca85224a2a1a894ca87150a093c3a45127849e094c3ad512584a61d227d5cfab19d5448e3a28cfd1a0a1fac76a512189e619b435d511f81ea126c39d4e0d9c1a1d0288ec74f064a047c69c4eff9dfe1cea88dc4b10da637ba88cc7e71c4d445e10a8748a22b405408181071c01444e6198cc49b3726d44e450a18e7a102c85050618e76230c8304be397c6366c3ad5111839207fc8394cf981e203cc67c8d6e9cef273c73b89ab136936e61d68db8a21f3f44794510d8e9233fc3d88de6a2170ccc3ad4ddf968e2d2471a8ddea21326fc85f89c0a20f05f40c0875a9ebf3d7c259873ca1d30c9c1a0874f198a1abc874510595be2d34881caed167e34c4880d0c5165d43fe0928d38a1fb111c66350fb866a1aa43a750f981be1e1c0704d2384e61ec41384feb9fd6348c3a350f78e963c243be8f0a985f30bc1268cc4a1eb022c13950f38e921cfc02883671bce2fe46d850f1809e322a7e7c57d08963c926c4cd891f9d43be6688cc4a1db33441468cc4a1d7048c7a150e999a2331a873cc911e7d43962e58f36a1c71d0c76887811dad437e682858f21bd43863688fd6a1bf1d0c0458e42a1bb06c468850db8e7a3d7c76d50d981160382640c0e31802037a7afc1171ebe1d32636cc6d19523202659cf11200a32ca86bc7470b861b447889007196732cc66350d581da020407250d3a0e20aaa868c97112e605ec0c18cc4a0370b54045826e9c1712247054e4781e203cc3ad4d3f986e33127b6c73d09621b4c75f4f5381123d4a6e7c751072a373a830ccb51a9d3a1632386530eb941e63a590791e35405e80b8e8520c1405e3a68e8516823e8c8529016a0bb34d44ae873b20ba230c7b6873f1bca422469f4f5b9d0a3d6c7238a95154a2a3c80d4d519a6a257c39f873d129641446a8896712f5433e74290169b873a146e14f979eb63e5a675ce471eb633aa697ce851a5d374e7ad8dd29ef334d47bc4e4fa066393a6a5d0331a9535268198d489f0f40cc7c34cfb9a6a33ea866cd351aa139168128d351c893dee69a8f7a9ecb34d48128f649ee340948198d351ee1432e8128d351ed93d9e8128d351ece2762864cd35204a34fa6a3cd35204a351a6a7cd35204a353a6a2cd35204a35127b0cd35204a3d844db4f7f9efa3dfa724cd35206640947244fa59d0a3e926ecce851bb139467428e509f37391c7cd4f999c8e3e62698cf5b1a6133be7ad8af319dd431e7238b1ea18b391c5904dbb88c2118c6614d239a4636ec3a54ccd824a3332861c1271da1430673b8995133d42c636486cf0eb938e639e8e39080a148c85850bf8ad615a466350bd83d209ba85dc53f0e8142e63278eb89dff3bfc3b78f26a16f3c6c3f78f14a16b028c07250b38e7a3cec858c7df1c2142be77287a1196d36ce3a58d851b6542b6143828f0eb536266c48740a157081c1058cc0a1531d2c15b8db2a14f23b424888ea9a0f1d2c5558dd71a0d42965a68b4f1b3a2ce459d50a38e7a0ffc850c5831d7d427e8128d351a8e) (ReplayFast.packedGroup 6 0x18043ae4e95a0ee1afa697cd2f1d2a3722931ca6714f147f68fe8ed6a4c32a3c90c8ab2a12b425490c525f8b8646ca92ec74903c209046cb50cf92e225cc8688cd321cd441688290cea4a744045be92529c4709dc13981e11c45496e82d8df69ab727746ad52599bca26844da525783ca09ba92ac7470082091c7385253967e49465a68e5121253b367668746a49f079478b508b8cba422a926c041048e3b2a82dd05b24313b3676687751d9542ae173913d2156325a925c34106863312729cb471ca62d22924c4b11d8948fe2e186d1247d320e641874c9f77061c7dd4c838e124002699cd33082d43e604590f89d0f1c1c382875c9d1b0aec36887091d1a3a1c22191b9190545c68b892478b261fa467e52458e9a490e2e186d10e1237ba920ce8314b548fe25786889ab3355c6ac504b8b6e43927d5c74705763bf28ded1bd0ea131f64df8c7d138131ee63d8f229ee315143a24f7b9ef63dc455f8e7f1f5536be39e8daf209548f6202848b1e9948ee05b8efca4731cf426c86d322c148de2b2875ca46b06647f45233a35a1d12918c73d0a3e12ac79d522f9c163d32916c5c31c5148ae387875ca2331d0438484b1223148a639e8523080a3842913c25f241d48961238edea437257490d873ea44731d46bf505b94e21d243a38a5d1d06416a90dd0cb24353ff62258ffca44331f4662521fa09e331490ecad3051a2b5290dcde5211247b284aca710e92299c53c909499c7195c67150ed95a62b5482790ed18fd3dce3a685c123b934d62dd8df8a1cf14b42998cc6993332648735025937e2722819c2cd1d853bee6698cc6991b47cc6468d7e97cf2f9c77d4ceb95a60a2456a513398e23c8a8e6c6ab0d5a1d727bacf751b9142361c683910eb537de6fb908ca33337dc8cc51eda3da47348994f7b953647348f68f7b19d640cc8128d351ee62ba2852cdf72149405e6fb9016a0bf37dc82f4f5b953637dc7ad505da39a47b482e509fa3da473484f50cf9bee433a6acca9b1ab13e3654d8f8c9b9b2a6c6e64e45a39a39127b2d1cd23da3d927b8ca9b23da47347bd8f70a19747348654f67a39a47b47b350c9a39a47b48644d47a39a351a6a2d1cd1a8937968f68de49ec347b48e68f609eff47b47bf4f7da3da3df44c989a89c932a6c8f691cd1ef639226d4cdf71b5137266fb8dc8a4332a6c5515217a3da264290ad1ed131d484e54d8aa4a3b348443a391d91d994846325840f1e493ff63258ffca4071d1c2be8ea724063d3277dc04b1df5483e3a88f450f4e3ac2906c45f1c1611e2905c2d105414826151878d0555476683891d8a40f1d3c25b86a71e51481603f80e0a4073d74646d0711df9325e01d919699231d3c6488e27192e32347945151835e03dc8a85201a3860b340c391ff9d520a82841c2cd054132466488c9d1b7d424e6fb8dd92125394e7298cd32105399673290dea3fb33c46e851fba0ee1af277bc7b51ded30de61b8c21198947e66068bf7222547de1698e54a3eb10246634df79bee47d43a78b8f0e2e2e426fbcdf70e8547d65c783b3172139de4dd8e76a3e735fc3e98d749e1f33dc16882a098fb15840d1874299e71d1c6798c7d0fee3c3a8f8c4f102821cfa7ddc1131f7547be3a585bd238947b68b98986a1831d0c4d689b9218147ae3a883951d61470e3a883ad2361373e3a883c31b9d47068e091c30e8d47063a58e7305561cec15e91c0a3c347843a251b18ea246c47a34fb39f661d1a8d0cadb234147a615d91d097cb075489e8be51df9479e8808b3ea3cb1d4417191e38ea20eb46db51e1a1be33f28efc4eb1d3147763a686a51d79476e6a98e4e9deb1d340ea8ef49ebb3d74024873c9deb0e5477a51d980923c928ebc2750f0a09da7eec3ad1fb947564df819f1381366e0d189951382267c6cd51d385521eec15351d185a2028c15451cf875a3a3a830d0710555353e8e68d4f20c147364558cf71159472e4d089b5193545ce8b98744a3930eb41c251c7a2b229f28e2c74b0c9647028e1c74b055639cc326873b2383112c71451bf8b2a1d728dec39505c6373c3d38f44a377028c15351b98bb2176c66151b7998246d6044826ea3671d343688ebca3631f0c70c51af84ae09da8d6c5410a86330a6a7cd4f1a8a429c46b51ab8dd6197436050eb8e9e3ee40f490eaa353177c2f08f249e5336fc3fa8f28a2bb0ac48ae51a783d20ec480d51a58a8a1d128d1cd5b13922772609cc131c8546868638b2aa33f341c863519d82263c328bfcf3918123c226adcf7b1ab5393e7bd8e4e9abb3dec6ae4f859ef63e1268acf7b1a2941de83b917f0e8d466e0ef8f16a3332cdc3a78d41167e405c7d18b2b219e2c9c6ce8b4ca32f02bc0298efaa32b0e3c1c98eeca327049c18e519184ee3014137508d95662b347ca91371f3a3e946d4908d1b923dd47288b4d167e44048a4918f95be3ec48c6ce7f157d410e4e68e771d02410a8c5c3c50e463d12641cc830c2618446594e53a1f6394c6624dc59b8a19e47f08f0ca17f42fc3a04f3d8e7e12dc2948f3ca31325c429b89729937272c4ca8f68a043408464d8ec0a0d31d3c79587fb1e6543a65a38b490d6243a2676ca85150e33b48344f5f9ebe1d0287ed0fd0e95461e60d8eea983b307477a50fda1fa32ba898c07f226137f65428dfd150d46163a4836b00b23aca8c0d1810e9d)))) (q (q (ReplayFast.packedGroup 6 0x3aa407551f7875e47da9a8c5450ea14c7e902931ea3270ec40f49192a69f05bc662534d80a2379a9a5d29715694d2675482a8a68f3fb41545345832e42729a1cfed05760ab2995c14526554d06678850d1a214cfe6899282a67b01640d890f8a67704740b150198422406299cc74d095a1a9c7635337874a47da99ac7091a854cce3a183ab024e390a861c7430756430a72bc3511cad43ae3a783a921d544c60769130a6631d3c08e83251a7143e616a90f8a58f4b1c5a3532f80a2091c886532d80b20eb493d808b1a963aa28ffc2d123fd4cae0a18cc0a6530f14391875099eb176c67a5327a27a1d3267acd0919e94c9683b835b256a49ba991cfe10d7534b66998d2ca6431cec203848b1e414be639d846325f14c7e07f8cc4a09b2f6482651c58ff24712826cbd717b6413298eca9324254c6e8ed8e810e814c663a882df0752364298bc5f10d8937166e286ba9d771d0c3a2853f0e81452e8a58ebaa62b08349275191950a37f41148cd523214c4e15d9208a62333b46698dfca3232a14676822d232143f615d91529abf357c87e52958e9229c474192949c5f46e4717530f9aee14c47305073841a41ca6afc5bd20f1417682e8f689b5336a46af530d8102039a985c44b0e754c2670686ff241d4c1e29f874299674bf47e852ab80864aaa81fd03f1966378a982c6df0d423af2981c5791afd4c063878f2ca5ff456c53e52a1a54237f27abc1891ead44ee754913aa577111c95d52fd888e18bc31050f5875a43d26a1ccc31fa612a46f7526b8e860eb40c3926a9aab35546a14d499d523522812c53f0e8946d61d691b4a08b411481252fb8a5214ac3ae52f98e76192c2008fcea5ef1f1475852f5840244ea979c5410e814bc66a28f6ea5df2a4c90b52ed85664822975c0851e054ba61d48f46a2c73d8c8b152e7959a2b7a750cea91d414216842927ca5cb25c40bf8972a5c706246b952e1a2a2405264dc1a72029366e3a18ea9024a438a6b9c743036235ca822c9ad0e8641146cd8c9a9f1b316c62a90fca4ff49fc4b850e792e2439c4b94d4d85960a826a4c2d11cc543ae5e88bcd21d53e167c28d489a2b34546a44f879a2a3e1a6d4cda91a9935566d48d54a427484c7c652dfa4262ae290bd213156d33ee67d92169f373e6c90b4d5d93c2357290ac97d24294b761d9874f0e2e0ed43a14be597ca1d1a718ce310e7546868d08750a2e345c43a2520b99ee482a957d2af0e894b6e29f8744a47b48f439d5247a48e1d128e7d1cf0e854846908873a9fbb3f743a151c9a3921d4296cc28107620b2c04181e904f1451e5e79146a58b161c9624cf38a7e1d127ddc2e71f7533861de8ce09ffb3ff43a551f3a3e61cea794cf290e9d31d663a8cf2a30741dc8c14cad85c232b2695cbf51a5534a65fa8d28986f303c61b4e4f9ac2035c6cc52b9a572393a968d06b04264b4295ecdeb25793bc6778874ca5af391c85a52d599a2492a878c0ef21e13cf639f858b1e794b4e2a091b8a5a3083461452cf856e40428e6d1cd16914b3639d864b1f9e10048d64f1783ba3c5a64bc20b192d4b2e09e813b19813d9e7b38e4ea59308048f44c97827a325a8ecd1d90e75492e9258b46a58f1aac5a452c58c9e3ae2902c0f924094b0e7218c031da1472e15e82a8a3b34764738529fa53e472a960c5b51e393f3e7e7873aa57f1d3436885c31bdd3e9e7d3859ea46f26fc4e08e21246d4af68dc904b19854ade32586d5256d45366bb914ca57718bc78e4de59bca346295cc9951ecd4ade2c38eb8a56b19743a64edba51a4a0276cced90ede3b6a6a8cd5124294ace1658ee8a4332a4490c528d8da213cc27a91b925194ac6100906aa55f117c92352ad8c8a3a9a94fd29f13914aae15d8224a5530acc1544e319c1638c47024d9b9bca335c6cd90d0a54f23b407f88eaa4e30b5493852a5a07a41aa670c35907220afc0d48ce0a5470b9c89e903d1f8d3c660b48ede9927324c78c4cf59bd63a5a633ccc318ce33d2950ccd519d94a7e74089ac9c772d1c5a48dd506860d0471d51ab8da246aa910c9bf1382067c9104fbb82763eea7eacfd51c554a760d880de98531d448e18fc5031230a26a9ce4f17c6354a822c9ad1392326c8229108a4a3393c6a98fa3937e270488481a3033e39ea82fcb3f20be3e8c5958b271b3a494294dc9bf1382068c0cf8d60a3770b348dd52999a822cfa779ccf7059a398a696cbf51a59468689e91eaa1db37dc5598fb1168e2d24563914906861ac488090ed2342417a778cef10f863bca94bca5d0e8e1d245388e831ab141168228de4a447488c792529594f249f2949d11720d61d22948cfb71dc14a3e7068f4aa51b384c937528b95a62b5414482910eb54a260829114a50f335466252859d52420a889c9df1ab9441e14591069f571d1c0218faa97f32fe4889528392f64852940c6bf0ffa1aea93fce7d12e549f65479218a4f706c469052799ede379293bd11720d549d66018c0f1a4549ce0539026a20f0a143ad521f95a62b5490f82910512441a938c08704dd49be36087e50d8949b6368865d21161f94360526b82423a3a925d24b169149a61668ea91cc544165498f8f242644dc55b8f9d15964412933cde513413496616826f1a2e34926e2cdc50d7d499614e8efc9b9337947b44ed79b0a388a60dcc1b1dad43165428a87218a) (q (ReplayFast.packedGroup 6 0xb34954514d9aca45329c0c2b727014fa67a98cc0a30b1d2416a81e923094f9e59b868f16714f968f891550fc63f4a9f1c751072a0b7c999511d8e9e0eac16f911ca137426c66252b5a0ee4dc4363834d2569395e6f78e570e794f866008fe8a7bf327c79d53dda4fa2acc9c753db9bae2b6a97bc75125ee38629ecc1e905aa09e27f1c73d1fc63afa9ebc3b1236d4e0639d8d6f2702331269ec43f23e53ade3a38eb71e2146fe6ba91f31e7b3d743a351ed859a4e7a76cc73d022a059476c521b9a9e486a84fd09f23da1cf274ec4d71d3a3cf48df4fdb8e9a1d0438484af1c4e32747ed4cfb99f625c47cd90cd129625243d189729ec31cfc39e816d0a75349e3a38f5d1a4d40fe15d903e9d1b3a343a55203a4061cea9a1c20126854c7e248931e9abf1d2c3258d5ea233446439e4d439a861d32646cc8d0e7530863a78743023e438c6108d38a19343247b050a398ae428a91fc709247d4c0e981873a98a7314c69e53a998964ea2918d2310e793f4e7e9873ea3270dac8c95021a0421d229eac5450e89395e1018e56a64b0d44992532fa65e1d22982d3050e9940be817874ca5774aec3a552e9a5d21d429e9c53f0e894f4629f87449f1b31747c6504b8c0e412a9e7d1550de13336176818719994e969d287449eab07fc7aa50238426408a839c2eb20e534066808ad2a79b1d1c1598fc0a7972f6c5eb90d0a7932f845ee90d0a78f1d3c7208e6ca78b136471953c39a0a16447214ef98e7e08c411781e11f6e3be2981c48d26053b8e3738ee2a78336148eb53bf8cc63872609d1df0e9d3ad675a8bef1d654ee63a3804127713ab6756873c982b305460953bda2e64b7437d8f46a77746b43a253b9848e3f7a93cd1550d85486e90d9278a76f35846cb53b59b4e1d426cbc7491b2e1dec75a53b38da636d27d3c5450e893b9e3a78eeb0f3a3b9a7ffc2e31ffd325639e86d9081632527a7cf4f1f4e34a2850c55b0ab247ca69ec73d1a7a1b6485053b1856a0abc7764c05981e30147694d0195aa413c68053af827e1cf29d6c74904224eb2944c0511b05445688a9289020238029d6c36722dd428625390a0a7570b4402c8c809d6f1f4c75b4c63998a3edc0ba8c62a753176c6848ce6a74f46b43a2534985a24d229d2c7e919f94dc69b886bea6834d049d1c79f1dc94e862be8f211afe101c2228fd0a73f33dc154539d856e47429cdc6d30da21cf40218746a6e71d241b5805926e646125fcd17f17f23c2271cc73d0b02135c71c51618e7a135c8b053998a8a1d029cbc0751ead4e5616a80e09eab079c7aa5393a6521d129c8c74f1f72078c8c0504189c241029c7cacd1f2a44dc7ce8fa51b523dd47288b4d167e44048a48dd715bd4e361d6826ea0eb1b9483a538b9e9a35d47908d89211e3ce270ec6d11c394e262768744a4f3257439f873d12923a7c93c5187a30e3d0a87fc74f075643fa918c5832461361e3a78d8719894e1e2a287449ec33d846ad5385836244c29c1cd891e712fc65f88bed01c1476673591d8a70301dc77f519da33a1d32986c0ed26194dfe08d8e24a6fb45fc61a537b99da065c89453798b1616547305333a6661d42658c73f06ce01646585377875a406a9bac74922aa343c75993738f6a3b3a9b8c7ff0d794dbe0e48d8b249d4db66068c0104e5410e4cf90c11376410a9b5ccf10972390a9b4c52702de1cfa715d1170541459e3269166a53f0ec413c525fa4be1d327b0cd4f1ef2259c94189a11ec24a7c3a04d71969a424e7289092a0cf1cf426b9066a6571b4c35e50f99b1201d485b52fd8c964bf281fc64d056e40fa816c4a92059428e62c840724193d9e4d68f66a39b47345a3529d810a4a7276cced90e794d3e46b8cb52195424e6ec90931eea4ca46aa4e419fc20b7c95f508f8582423a868c97112e6434439e8e9f0e7e39049a74e8f8e86046c7474c2d811630b27e9c16900a237b26b9c2111e1d4d7e5eb8bd917b6385a6f7c2111bdd4d5e9ab874ca6670eac6c84def9bde1d442a287409b0f38040f18eea9d831cec325840b1e4548be2058e109bdf1d0429f87430a8a45cc6f783c3238535268389208a57b359495e4c1d983a3c328bccde718563aca9a0cd05268137be3a08def0a8a1d426f7c4e11bde1d343a0870905d21d3c8bc874705e60bc43e38d489bdf1d343698def245e01643a68741096215ec8b9853f0a861d0c0d88ec10e860d9c32e874f1b0e430c093933303c64d7a760cec11ae63f4c85190f90e7535ce3a181b100b20d9c3a78e6d1b0e430c093933303ce078c6018c211ae64caa9afcc0326bd4cae9958cc502ea058a6f7c74d0da61d343a08709096237bc2e187470b760f0c72b91ad21464b2439d522f8e8215143a8874d0e821c2425883c3245e3f8417482f105e635c43a791790e8e4d0c39d86d31c5548be7f787409c57117c3a68709096237bc71585bb245e0ffc8d6536780ae33029b2c2bb1fda454a810c24120414d8e6e68f8ea6870b2c9a1536183c6090411f535f827e4d767db8162a6b715ec2588ec09c571d3425686a71c554cde0d99336a043078475a4cb183623a9288cc74d0e8244642588709089238ac65890209ff71d1c3258ffb0e8d4d6668b916ea6af1c248bc535588be230a6dac74d1fa23b147b98db4a45f1cec2c0922ea2f31d343709178a6a70b2c02c808b0362) (ReplayFast.packedGroup 6 0x38543a7546f842251ba702ce050e7d35a66b48750a66f0dbc99b4d8f9b1e1d1a8afc6eb22bd5076a0e873aa49f07fc927507fa0fe1ceaa2cd4590ea1338e3908ce2a097176482553a9989e4ea2628cc5118a542fe62b90bea91f150c2a091b89e4f138436c937099e7418c25585069a2b13ac9575355a6aa235a9ffc73d0af64ffa945c95f19f6354494589d51a2a444c6798f26a8bb3e0ca2e547da2263452a2ed45d1a293c9e4d290c0a84335147bc4d3b824e34ea8c4cc7d27964624a10528b9efa26947c153af9bde4eba90fd21f02ee05e49454bef97de331298dd1a70e9d3d967b2931a9f671cec72e8fb31e4d4a76168929ca26731bc89954638e963edc0e9946328fa0a6c7844d0f9a1e455439f8ee50f3e457a9a0c73f1a0a33c49a0548d9f7640f2a45c20125514df63a687470e9607549be4e55836e0b6472a5489a37241027b3d0410e8d4c6e98d8f66a53b016494e5487a22e4e743a454858d9a3a42729c3c320d9415e8ef874698370ef415a82a69cf744b49538e7b1c7d30de8b3864b23761cea7b5cf631ed53bc615b91ba97b72f845ed527b80b249ea5ecc74d17b204547788c371835519616590971ea640f26b7c743011606c474794531ade519466253a39fc219a477b50398e7e05d481c54838e7e0dac0939483036201649d150398e7e06c481c522d8e1248b2683cabf1a0d3c8e3a68709206d38561d48e14a7b72aac3a58f6327b531d63a3840718ea3c8a87dcb4716921acc87d897112e64f2c82b8e530e7a14cc5fbd0510e7d36e61e18db8a21f443c3a752fd9aca4bf29d6c749275a016493d81e51d512fbe5f78bf719153cce5ea8bcd17a21d446ff8f329aaf19948d68740a43348645388d56a9071cfc02c836b21b946063a781e72301520637e92f6a8ff16e46615017964a2cac8529329202d51f614b82951dd9381602c8db0a0ff41fc7024fe38e7a313c62586e108063f8aa3dc2cd01c942fe62f90bea8f32b4c31d8ad4a8ef445c9765475a7463442a39c7450afa1d02a38ca710e923e247c5924122b12f6e5ed81e127e551be88b82011c3a1d1aa36c751078635a417882f306924a12a35c185215951a68808d70985745543758d0f1bda3acc39f8de718563edaa33d17f28ce0de476a5467981e301c7824e038e860eac7015465809a03aaa31d16f1856379aa30c74903ca083c759545f8e7e257474f9446a8bb410c8894f1f892a3c7aa2dd08f2021516670c87c71b21515e7e18d7aa8ab47548848cd11dad486e90d8f68a86350c476bc3ad1dad514e3a1808328723b52a07d4310e7d47763a68f7323ba1d2c2df940ea8a34e347e1544f86b6138439e544d8e9e078c1918ee69f133e245388a7ca4af495c660538d85aa022c0f2938c9edf353c7b751ef8c6e47baa25c3bd07821d6a86ec73f024e4372882d1591f1629f46e69104a8931d342df86a51d7941168228d5aa50f44b495392871c7d511e4b392829d7b3af43a64d69878635a2a22d03d273950de3a48bdf17c250daa21c1e10e9147f67f491fca66f0f0499b54418e4650fe33491de9d5f3abc3a650378e9a197c81b543d8ea20f0c8d8543b830a149c39e52d7835e4b5a799c75107863f0c6b44f2f8e9e3cbc3ff8f329d171d1c2058e8aa1d71d3c1b590ea993b1d342578c9d0ace158c8588ec4a21726e44e6522f8db248ba9cdc6d1273534de69b910aa873300c6078272a80b0844a025057a312415a810c2cb204150de16593b6a86b112c23c522582d24892a19ce0b2839434e10890d29e633f848aa830b1e613a1674293209b431b4c6d051b38e9a19747e88cc70b7e46ca7e4c1e51f9150c608d81651ccd3bde6b48750a7374e6c83b8ef70e8d50762be941c9d7f3afc39e54298e461d4277bcef7285150be3a883ab1e8d50b60e28f16a40f481c3a751fb9fc20d1c8fd534d8e9235841b5934d2135501688b8201280950ae1d38e5586de39529fbc24127ed50a683b939b1df9509e5fa91550a2a344275ecebd0fc23b1aa12c4b10a0d2ff67218ed118063eda602c73f1cce30147db4bf9a32a2fe27aecf5d2715338e38a85990dd2338a8afd15522bd2f963a5874703aa1f0c5f28bfd1e71481e3759206a8470b2c76b53b78e9208049db5421a3aa39ec884541f89d61bac35d4d8f8c96363aa0ec44523e5506e2228cc6a83341dc1a686c2a82f10fc79254158e8e0b0c0218fb4a8270d341b3834a991b46fc64654118e8e0b0c91d52898e7e05a4944540fa2d61d1aa06c1cd2629434e16590d29d7f102c75f540b838e3c5aa04c5410e81501e16582aaa337071c8cd4e698e86049c7345405a4da1d1a67cccf906560cc47234e7d92e625c44df89c118fa15ac73e5403a2aa4432a00cf5f1cb54386870874ca0a71d2c1ca9052a7ff12c47f153fd8e8604848e753fba03a476a9fcc741136a33cc4d6501d98fa40726b8cb3f1f3e35c29fbc1cf1d954fd639f8fbd1ccd4fce6c282789a43164c682858f1a421d0a9f8d13d1982493e0e5924ea61739ac98591d8a7df46b43a253eda5ba1c448d84ec18e763fe42c1844b0fb63b0280ece8122121d0c66891d51989446e3a6865d223547d639e91f5203934062248f1ea09719ac8254e678e7e399c3bd8cb69df714fc3a24ed39802302c7695057a0ae3bec868501d8e7a1364831901c9beb37d46688d00a7d7))) (q (q (ReplayFast.packedGroup 6 0x1b442be8f211a7a4e846308ebd0a8251faa0ecb270e9a51a4555874b214e15f4460941d25724b1c84a8ab315ce4e3aa46d29d291932e639e8c5108161b648dc8cb91c212f663688e130d7932e69b886bf197e32e25f7d1551a1e45e46f3811b17dd4cc69988d8697f70b44a45514ba39616ec8a54c338e8e0acc3a68f0928d645fc0ea835b26fa4f347668d0d06fa0dec89e8c3317f62f646624d49932a267a989d3131a91482e9058d48a9bb26b44da94dd1ab950563a382b303aa0e54a0a8f5d1f694f3e0908d0e997332e49e7517f83aa0e548bf4c3d8e960b0c03a946aa8034bfc84c4f3b98e631bc8268f3b20ee50028c4d1a323123a02a6dc9ad29b61d0aa60ca65298135266a48f24a1570b947dd8487215635e6754929ca96b52d46bc504d98e631bc7084e93a4ce3a4a924d2671bc931c663892489d9f121c46b4bf99b06085c1218bf8a0430aa48e5944385763a9a60bc043237d4a26368874924da45549448c17198a510c8108ece9f97536459b50538e960adc3a583951fca1cf48298fcb209a00f46c180c1018a069c61e8ce9215151a62a192bca31f29c45339095299629e496f8acb1f2a463ca344e4d8e8e080452e8b270e9a2b9c7d581cb03aa4d9455488c11d4e4ae4322864f1c9a48648e68df69a771d3c1d88d3a9f573eac901542785960adc949942721215366093836b28e946a68d494d8a84f0484a13926c9b1b1cf42588d8ca81b0b94a0651858e9246143a754e1859a1d0c9358ea91d85537e81e906a9d0b0bb4a2b52b78e3e4ada7a2c3a905be3d128c2d18521d640f2696cc611a5944ae9ea8750a9835264a6054db932a403ca6d54358c9650d2963cb4716924b1c89586ad1d094fae75493eaa9bb26546e454db9d0246248d14ebf8e7a12c475f4d2798e231bca1a511fa23e5072696cc6f1a5945d682d8adf1a0e45248ba4d339a5634cc69354d999123af2924cc6f1ae9342e669874d18de3184093874f1fa219748008d2b083e342c69384fb24913c263a581d5072a3c2298bc5e5262d34b66968d269f67341c7d953738e9207a416a9372a9af04fc6d8546b8e9607541ca8f38a61308043a453278e124c9c98453e1a54e3e8a775c74f07523ee4775514b8c0e37e2a27c34d20ea513c35e521788c616041ff84789c7b31346278e3ca1bb257439f949b219643725f7cc8117dd46f61e191bc9beb37d45955099a5de426490b4e93936a3a02a34d137229251a27d9cd311f3251a2785ce7f157e2b1a9fcc9d50e7e1cf48288d5124ce4fe474050f79e1243dc785873b1b1241c42be8f249e0334142c78ed49b0b361413c4e5d8e7639747808fb31d26452a605cc0b27c14b964b8897325ca51ac86854d589e61af269ec57d1a79427624881090e753b7e0b480511dbd462e39187510752462aa4bca65292d50d62be9434a9472fd4a51541385c6504aa5ec7431ac252f484e50678e7a15ec83354d38a8a1d129bec7470e9a1d2c1ca82b326f950cea19873aa9a3423c1598df8a7b7299c7264f6b9ed64f6a9fbd3f70e8d533e7b48dc9225a49faa40ce0d29014d861b5805905a24d829c4c14727121cfa6fecdfd0e8e3a0c3a44ced99da1d22a66c74904224612a65d4bf242553263a38cc51ac23adaa63cd4f28be252a75bc2bb1d6d531674f92f11b91530e04593d8a9372574a4d54c1a42e52fe5388a7897db0b448784bf397e62fb47724d9599d20e8c6ca4c07980e3fa2a5ec0830746068476a4d95833a0cf46ca4e718e8e09040e88e70a9770eb4139513f815e44fa86ed267211239e275fc73d0dc23afa707c4d71c1e43728bdcd051b4948560e88ecc9ecf445c1008f669e7b103c79e4d4f9a9e4a0c90a917b1edd52e63a284eb248d52de14f9456a8eb51d439f54b584021d22740c9950e82468c6ad8e81135a3722719d1b11e8e1d347f08e32a967383437e8e18a9634ca41e18da0a95f1a9c7e88d7708925292788c3a1074e427275bc03f1fbd449e8938eb6a2eb431c82f4df5a18e37d456d5021a04245d478850a5a506344c6a2505f9a82417c85252a98596080495454ad8362022c05180eaa1b306c486c50218e92080481054aba2aa0d9c36154a982d20594a1150318dc240c2a53cfb7050a0a2c77654a58e961c2478d54a380b23742938c3a903d249c285ec3a921794c3e31692fb261d380e0c38e02a7ff1cf437093fe9c7b36ec2c08e3ca6b74d6c39e54a1a22651c2a4fd493218152763a284e9248d4ffe20193fe9deb3bd460e8d3e9a7734ec3a74d459a8a4a0c90a917b25e1526ea108967242a517c4a592f0a8bb47143a54bf79cf2499c4a58e9f17ee25228e2c5c30e1247147fe4f7f9efe5172a3ecd1929263e0c860947ca86350c439f50e1a1c21d1a734ce690e9d3916a108e44a42f2a5490b52df952a4b7a909ca9524253e2654992dea2b7456c7c45499a2b629fa8acd1591f11525e8ac8a7e9abb272c6ae4d5b9396356a67dccfb1345525667d89a49efb33ec7be4f9b9f36268aa49cf9b134934667cd8f7ca13f427c68c4f69a13e3da273cd09f1341353e6a78e789ef3353c7bc4d459a8a39e29d0d3a10e753a7674e873e9d1b0adc7464cf398b633ca84dd09b0e9131d663a873aa8af515c3a8536f97a64dbaa09c2032825524629f8744a7e3362c9f84c53a35a1d12687c6eb1a1d48b6916874a9c2b) (ReplayFast.packedGroup 6 0x51c45388a5d238e4c747c4874f1b3a08048288b3716aa15145be8751135a1d0c8b98bf5056650549fb8b25271e2ad494b92b91182408c1d692a9014e2ff466781c9235a4e6c635937097fb1d0c66092cb02422ff465b4f178e9e367453889d51d9e5084289895f12ce429429f949f222629748e387490e8e3a0c7c4947d28e24c741008b3716aa15145be87510ae215bc2b9857d0e962aac5598f1708f650545928ae7271d3c5e29f87430a8a1d445be87490e8e3a0ca108967214a527c889947d28e229c452e91c7263a3e243a78d9d0e962aac5598f1705a2325c8d08ccf235a31ac35d81e526e93c5e59b8b551f762c94573938e9c9b29c44ea8ecf2842144c4af8967214a14fca4f911314ba471c3a487471d0615cc4a592f10e8626b4a35905127f2416c7c48a6528fa51c498e8b370e9e2d542a28b7d0ea215c48b98d050afa2fd43a68fc106b63eec71b85990b1a429c23d8e4ca4ab51ac3a4874f0a8a1d4429f87430ae215bc2b985410a2634142be8bf5290a495478b8da126561b4c2588709197e31ac8d68d650b9616ec79186891c6e1a342c68485090642e43134f1788961d1c10085450ea214fc3a185710ade15cc2a091730a2634142be8bf50e9a0d6c7dd8f170e8e1d341ad82010a8a1d4429f87430ae234142be8bf5056650547da81d5072a11ec0a48ef5215630d278bce370b32163423d8fab182e3fac0e590b91d0e35946648c6b18c2330435d8f4d1c0e029c8aa8fdf20ca3c5ca3a52558e921d1c289853f040215143a185710ade15cc8b98d0517ea1d2c1598fc11b424cac8aa8c6b28ea46b40908ccf26913c5e08d8d60a17318a431690b89c6f3eec3a3835b040215f464b91a105ca072c71b8f171dea49549858229198a046ca3a51a19d524a746604fc18e8e1d2c159875104021d0c3a68c331e120d6ca0a8fc123422f949ef546b93aa3b3ca10851312be259c852853f293e444ca3e947114e21d2459b874f16aa15145be87510ade15cc2a1873d12924bc4a358fe10cba37ac3ff874d164e31ac35f90770db21b5c3a38a5d1d0608048e3937d263a112c73f8ca115524bbc7c8925b0b32163423d921715ce191489b91cd1f3a424c5a68b3f2202452456f8acd1e9e2aca92dc7490e8e14fc2a287511a0a2fd492794e0a8d71cf42b985430a82522439e874f0ade15cc2a0857d28d61d2c92d90b322864cac36984b10e1246b46b28ca3295d496e3a487471d06275476794210a26257c4b390a50a7e527c889947d28e229c452e91c7263a51ac55492ef0e9639fc7c8844b0e7a15cc7b3894925e22cdc3a78b550a8a2df42b8856f164e496c6358c6126e21aec36b8cbf1c76163423d921715ce191489b91cd1f3a424c5a68b3f2202452456f8acd1e9e2aca92dc74d0e921d1c7418a7113aa3b3ca10851312be259c852853f293e444c52e91c728d62aa4977874b28fa51c498e873d0e9e15bc2b994851ece25249788b550a8a2df43a185710a8245cc2be8bf5235a35942e5925b0b32163423d84850906450457391c30596408414e904d0dae39847438feb2476480a92dd1ad199e14fc2a287511a0a2fd4a704ca18a8a1d3429f874322e6478aa57d4af0d113d3ea6d905a9c771d242be82d11c763d3c65092c91e9938ee225857d1a4e31c405191ca9d0f1d2c22590799e3a41e43228e86a09b2c9c3a687470e7a1d2459b874f209a52ac9978e3b29b6496a85cce611d0e407c85c546b8e8e1cf43a7856f0ae652143a48f670a8a1d4429f85130afa2fd4159946b2166450c7b68da126561b4c69591ad1e7a32fc6518ca9194a4d6c20f93f7193e392c7a7847b090a120ca3f933903aa45fc8a09144a2ff1d1c7ef917f1ac151ae3a3873d0e9e15bc2b994850e923d9c2a287510ae214fc2be874d03aa51ac8f58cc918d6318435d944f197e3cec23d8f4d28224aa279dc74d0e921d0c2898f3b05ca0b9c6bc913ca3d71d1c3a681d50e9215c42b785730a822fd48d68d650b9647ac2cc858d08f6121424191412406504495451eb999e15143a8874d072a1d1c0ea82b30e9214fc3a185710ade15cc8b985131a0a15f45fa82d123d60ef46f88ccf0e921d443a18bf520ee50648c1904d197e379c7a7934919b20b9c7884df19dea30d41739348a8d71d1c3a681d5056615143a887490e7a15cc7b3874f0a7e1d0c2b8856f0afa51ac6c48df11556275439e851312be3b3c4a492f10a7e1d0c4d6942112ce42942a287510e8e1d346a489b52312416c55982b328d636243a48e8314e2527c8898a5d238e4bbc0ea947d28e24c742b98f6716fa15c42b7857d258e11ec72d8efd01863232963cccf0ea234145fa94e09be346b46648c6b26e2513c6f8937d17ca030c89e93df19194ce6a3f84b126723af429c8fd119a6318aa3fccd502de14e28a0c74920ee460c9628e610c4e1c3c886875d0492450277ac2d12756481405192029e233c446c853df88f64a7272dcb270e9a2cdc3a78b5520ee460c8268ae7271e4cbc71d51eb8ea247ac173913a9e773cec72d8f4f1ebe4f7a955c74b03aa0acca35917f04024c5c2f78d891ac24aac7924f098e9a1d2c1ca835b03aa0acc784917f040230746b08ef5008208929d0c5f11f9d3f1e5fa8fc72422465a69ed27d25bd4cd63a685c32669350e3a686d12096150c2e18709286a31846a14f218cba)) (q (ReplayFast.packedGroup 6 0x375c8f1940d2952373484c8a5b1f1e3f845658a651d2e2b7c53c91551f324f74a3a8d83023604f49658ced011249f41398f391a0e0a0c2f48d3119b644048e68d709f131d3c2b785730e8e3e2432e9309216615143a88d9d0a7e3b3c289895f2842259c85289d528fa527c8898a5d22b22cdc3a183ad157e2d545be857122e634142be8bf50e9229c474182cb2406471ca2991770b321634853847b263a3c5c2258da1182e2b9c8108f950e8e1d3c4ea85450ea214fc8b9895f17ea3f044a592f1288650527cacaa925de2b2c7ca92c50e861d4499b83ad23620ef414e8ec8a58b2c9489b8f9d21262d3459f910122922b7ca3c8e1f21624b147488e749b431c2429f87430a8a1d443a493370cba4c241d691730afa1cf48a186d3096236848d694ab206e500c997937f23613c5e29f90b31a0a45cc2a287510e860eb43a482cb28a61d3c2b785730e8e3e2432e930917ea45dc767851312be1d2c7e0873d12964bc478b9443a7f2416a7e0c7430e924cdc32e9309075a1b4c6d094ab28064cbc8b5937f848609146b083bd26fd3e268598f890a8a1d443a691730a7e1d0c1d691b107820ef43a385711a0a15f45fa87491f820804165920308964974a29847b182e3b2483894429d931d1c1ad874327723b246628d49848609149bf4f89a16615143a8851312be3b3c4a492f10e7a2c9c29f942112ce42944ea947d293e444c52e91590e8e2cdc3a78743075a2afc5aa8b7d135a15bc2b991731a0a2fd43a48a711d06080416591c724ba514c98e90d124ce26d48c4905b1f122b2c7ca8fb11f3235243a58aa915662b1c9a58d4915521d2c52e89d51d9e5084289895f12ce429429f949f222629c48e387470e923a0c4a492f10e7a1d0c4d690b31a0a45cc2a28751075a0b2ca298bf5040249748689267136a462482d8f8928fa456498e8b270e9a2cdc3a78b5516fa15bc2b985430afa31ac8d68deb15ce333c6548ca3290a37dc82694e121d21b5c2cc858d1d363a1a9a5d3710d9a1b5c90185990b1a39d456d8d3120be2b9c86352038e864ff49964d49964e29744ea8ecf2842144c4af8967214a14fca4f911314e2471c3a387491d062524978873d0e8626b48598d0522e615143a883ad0596514c5fa820124ba434493389b52312416c7c4947d22b24c7455f8acb1f2a3ec47cc874d16aa2df42b8856f0ae615f4a0694e1214e11ec6a4874d0a8a1d4429f874322e6478c1738fe10e8e075452e89d52842259c852949f222629c48e387491d062524978873d135a499c4da918920b63e24a3e9159263a2df49b288c124064ae49a58e5a9a93375c57387470e923a0c59b874f157e2aac6a492ef136a2b2c8c49174a16742cc3a685450ea245cc29f874324aa0eac16f8f4b07220e342b88bf51a0a144c2a085430ae615bc861812725863db43a58cff0c96349c8dc844b0afa1d2460f94d90e7a32e464a840b1d161bd49068fa91a5142ce5fa8d050a2645cc2a285410ade14fc3a192550ea2430c1d5812725863db43a5844b0afa1d241b594d91dca1cf485991430da646b46b290490b7635dca524cff8e8e2fd4682851322e6151429f874324aa1d4486183ab024e4b0c3a682df1e960e341c88c1f8e920dac1008ee5183e308c9a68d61059e0b2467f90150eb6453c0f1902b19893db62be93e30e9a1d24a6c8d8d0e8e0acc093836b29b20804772873d1eda307c36984b11e7a4fdc63153838e9617bc15981d527063c9292ac74f0ae2150c2a08d0517ea1d2492a8fab257a412c9668c61286a11ec16880a31c0d3eae29f92550ae615bc3a785410a8646e49b887430a8a1b443a691730e963eac4ea8ecf2842144c4af8967214a14fca4f911314e249542b9856f0e9e15042a191b926e21b644a592f10e8651ac9fc92ff0e922aac84c947d28e237342a287510e961b443a68fbb164e1b545aa8b7d0ae234145fa8cbf1ce2163423d8c3d14b6299453c93dd1c6e50844b390a50a7e527c8898a7125fe1d24555909928fa51c46e685450ea21d2c3a1874d1f76414459b874f16aa2df44d6854122e646b4a0e8ccf1fda5192738c7511f761d24738903d015a5232738c74905a245543a88fbb0e9e45bc5f781e51d513eae74b8fe123c5381e07a80e29c6f33246308f38a7bb2cdc3a786470bce2b9c8e68a8727b93ce62a287510e960e5429f874322e615f483f8479056e362479c81cd19823fb46de4c3d8e9a17bc2f88f0920fe30f49515255a8d61d243a785450ea214fc3a185710a8645cc2898d050afa2fd43a3820124aa19746f587ff0e9a3f046648c6b18c24c947dd8e37089611ec60b8f4d1c0e3eac7388fdf039633049a38fed045a4194a3a811b299149563a487471d06275476794210a26257c4b390a50a7e527c889947d28e229c452e91c7263a0804a359051166e1d3c5aa854516fa1d444d687430ae215bc2b98d050afa49544a592f127f2416c7c48e4d1b3a3c5c2258e7f1f2234b4853847b182e2b9ca0a8aa915662b3456f914919de417c7ce90c721263dac5a69297167e4ae488082cb11822c9481090231f764e3a696d46b24aa252c289857312be3b3c978853f27f2416c7268f170e921d1c10085450ea215c42b78d0517ea34b471d8cbf0d7631ac8d68ccf29c14e3e05393f0a82b2b9c3a487471d0650844af8967214a14fca4f911328fa) (ReplayFast.packedGroup 6 0x4a9485093290a824c4c2a191b90a8a14fc3a183ad0e9645cc6db8fe12082252c866874f23be3544a4990c11fe61cf4637905112be3b8c5aa8b7d14e21d246eb8aab166e15f45fa8b27077a0f046d289d5251631a4684911328e237349d8926f20ee1b549558a5b1bda4a8c3a4836505961cf46378743075a1d2c6db8fe10e9e41c42f590e50e923f843a18dab1eee3cc43068f371a2e4dda872c4231a5633448728ed728623b640d68c7119d23392951d2a311824c847b78e9329823e448c88ce30e9e172c3a483650a8a14fc3a183ad0e9645cc6db8fe1072a1504989857d17ea34ac2118dab1e623fac2d985ed21ee506c13d827f04d633547e68e4320a633c49c58dbf1e5632ec83e4ded87821d24165874b072a1d0c1d68ded1fa63f926f4c74d0da2197493694490d7a1ba46848ccf0b723af43538c911c1637a49359018992332443a152a385ca0b9c7f692a2a1cb172c87286251fe93cc67f0874f0b9643943128f311926329a9d8c3c10e920b2c3a583950e860eb48aa93e51bda3f96a548fe505364ec48bc8eb31f6e09b49934fe582ca3f946d98fb717fe301a951cf532545464686694932182444c8e38abf155623047f88f6f1baa464474992ef14ca2b2c53c8adf24fa3eca952c5450a7e1d0c1d6874b22e636dc17282e70e923aa493d50a18a824c4c2a191b90a7e1d0c1d6854522e61d243a5874f1fe62fd48e491b11b8238341c783930e9a3634368926d19d64dbc8aa86e921de42849528ded1f7a05ac0b392b1259e509c1659337056e02d40598fcd1e0a3c1c7f59126a54b04ec96780a7254943be3a183ad267a022c16a81b11d1e03845ed911f181643bc8d9541b8afa506c90654a9875a52a46f64eeda79e40f2a46c74905a206c4a4652ab8e7a1d2c1ca93831db24aaaa15c07f01d55236a468beea0c348645595019a72e5112852c96721493c0e042825d1e0535ce9898d8d027e084472c83671ae614fc3a1854522e61d3c5fa901905a206c49ac920905424184a1582b5015a02bc7908eed1bfe481485793bd185641a26f4c57d23e61574850c65d0da251249b78e0b0afa50cc79090a123e637a432986471e6a1554639903299d7142c28a85411c5d4e0e2f89382a0bf3174a1950af97ea33c428790ae98df05049d2536f98ae316c6f4525d8a8a1d42989d3130a864972989c5450ea1497629f925c9d8706c4761525d8e861d247318bf50e8e1d2410082cb24ba1d0c1d6857d1fe64c4c2a083c316aa0f041de932926de1d2c2258aa922e636942a28c690a1613846848b7d0e7a31bc667814120be1d1c3a48ccf04021d2c2258d6519d61d1c3a4874308963eec9b28f2520e234ca675c74d0e1216eca688d32a0bf2afc901905f15a62b548278ceb243e0a446f683651f9a3014a078121198a35849b280411dbe12446ba4c9183625382993c1a11fd1398e67b845f24f5417e3a387491d0629c44ea8ae714ba2cdc3a7850b09c2257c39e894b1aa24a2c82890cd293e3e2c8898dcd238e3e3c9778acb15be4524677905f218e2b6c5638ab320b63a4c7b792c911813a4e4d68e92a6274b6c3a38ef30e8e4c4c3a183ad22e645f49fe9269184e3fba75bc7470402091c75b5313a6261d0a882d49f28fa444c88253138e8e1d24100874f26de1d2c2be844b17ea4b240d8920926260b44638907118c2398c6bf8deb015a02bc2a091ad08fa48149938d650b9632bc66a8d611bce4554648536f8a864b6c9b750339e82371a9b7c74317ea4dbc67b845f036240ca9b7d36f0a8a1d42776d1951dda0e8470c536f8e8e0acc7f9857d0e9208048b58da51a12333c699d26b26914ece3a6865d276531be6378d32a967322483f52dda5ba52ca5eacbd505ca4dbaa6ed26729b93fce8b9853f0a8a1d0c7f991f70ea20ba41e18d7aa3ef3fcc2a287510a7e1d0c8b985131a0a2fd43a491f7275e43cc7f9874923ee37bc39e93af1d9e112c6828bf50a2614fc3a183671d4a1d3c2a287510ae215f41088fc71ffe1d348e2922708f6350a913c75104220f0c8d0920905e2489a879c3ad04220b2ca2990f29fff08441e18ffea3ef3fcc3a483671d9e15143a8853f0e8615bc8b985131a0a15f45fa874b075a47dc6dc94590e9a3afca6b91950786084472c4cbd997a48aa767c7471fe615143a8853f0e8615c48b985131a0a15f45fa874906ce080c7528ecf1c4a37bc9d787090e7a503c6d88d1102ce0eb488691f71ac252f40418c0b07764e54a098e5708f60bc468593431e9938963a38ff30e92080c1b385450ea214fc3a191731a0a2fd43a583ad221a4cbca2c8241048609141c7839323ee38943ad811b198a020c91a51f7877e47da767c7471fe61d242a287510a7e45cc3a682e31d9e0f0c72b4ecf8e9a1d44171874323c61d2a7f9c53f22e63fcc4ea8ecf2842144c4af8967214a14fca4f911328fa1d0c7c485730ade1d3c2a0854323724dc436c873d20a2252c97889ad24ce26d4740915b0a8a1d44368874d1f7615c485983ad22e634145fa874914e24bfc165920328a616642c6847b090a30f432594351d4e318479e9023235a333c7f691b7198236f40f08d6d018e02ec08d82a9198a089c76f4c3d8a7e45cc2a287510a82150c8dc8743075a1d24165945314e21d3c9b886d90e7a1b443a68fbb164e1b5459b8abf16aa2df43a58aab187a))))) (q (q (q (ReplayFast.packedGroup 6 0x19748ef928b13aa252c866853f1aa2527c88994710da21c24a24925f0d52490c7af895f1b3a2c9439e87492422408c98985450ea24a2416581e9199a464c17593d6a5132cdc8c7919b0e9a19748ef92430952170c3a482cb26261cf43258543237201640d89288a31f252c866949f222629c439e8749135a15143a882cb15ce4c4c1d6905116fa2d5455f88c31ede3a4c97f918f132a230c7b78dc923b630b480e519b8e7a1d2490890230a7e4c4c2a2875123364a4467b82cb075a51446b752918a8a1d443a4873d262648448cd90231f764e3c52d899527d214fc4d689d515ce53844a590cd16fa2d54a5c928b1aa2527c4cf9113136a4564948814118de34142cc91730a82150c8dc93710da21b543658b2727f229c45548dcd075a2994a608a791d1e3f2a948c73d0e9215143a892112626466c1d692910da245cc2a0854323723b6c9b893e51db23312948c53f252248429fcc95f13aa252c9fc91a31ede270491b901d1186155c8f74fcb99da331493e80511f9643b276cced905fe0bdc7a5519b9f76408c1d681e1233608348db538fa71e43f2948cb270e7a1d242a2875126264fa455489d512964334a7094b91aa2527c889928b2522456c6e68b7d16aa29c497f9099036229c467093e9266e0b2c57383ad281e33b4a5392751cce296c0938a65166e29e493e90eca523257c4a5917327f23dbc461938d25214846a70873d0e7615f422f844b23e6484423f8c6ea423538439d845f0c9615f47ec844b2006320c8f992110a8a1d4498983ad0e7a375432e87090da2170c7e8923f0d12382c66b8fb721b60bfc17b91731e95375698981b1164e538439d845f0afa112c8f98491242234543a493130e7a503c6ea943717f937564ea894b219a14fc4608d4f293e444ca70873b1a2a4a2c39e905112be3dbc749915b08be192c2be8fd90896400c6ea874925421514573931316fa2d5452d8a652932532ca3c913714e252fe5738abf14f249f4a5f8acb1f6245248808f9f21262d3459f901ba0362cdaa53c169294d46de1659023236d466e16583ad03c2466c17291b6a873020ca1c8fe8a94f529c71154e18a8a1d44989874900b206c49c692db29c14bee3328ddca8f32afc7c98f8f1596375c55494c0a97f52fc96f5085a54242129c0cbdf17ba2f5c39d80a32701387e70f947925f537be47684a111d54c4e29f8742a2af170c9444f458ea20ef41c88f449d43022c1668ea0a1db2afc5658f93226e2aa4876874aa5f74bec8ab4d2381060a046914fd385960dac0f48fd2a6cf0b2c1068231236d4fa6811940d1f763f0c9f44bfd9ac23b7c662519b859607848cd91b6a4eb408c16590fd24ea029ca2993b703c20794662805117f949d61658fc3030e079493a93b6a86f0784a1b4eb383d20dac75991b526cd425e67b9096a0370ec40f4901aa8c30b2c84b5185a3e612440755257894241fa737c74f05be39ba93ac743010649d492b81891fd142fe4e090bf137d2f865f08bdf19d9405e62a8c571bf9466662e8c5f1bf9431e2a28750a67f4cfc6a74d0796fa1d2c68390c71a8246646f09016a4e31d243a7927123094d466e4912d21954fa67f693e89e8f3f843318f469aaf1cf42bd8fe31aad42de221860b216d4d76961935ca75b15a42558e26a1a7434c29f8742a1a7434c22f8cf717ea3b0a869d0d30a7e1d0a869d0d3275a4d44a3087491fe6434c994857d0e9e4c4c6f7873d18de398c95b864b1a4e112c5fa91731b4a4b6c2a08c690a16150c8d68d2b1bd64af48dc8ccf083e480c7718e4b25221d34641870924da316c24492bf22aa1ba47b0855329523d0474d922ca8c34d443a793131cc6192c75392f90e9245cc96d85410a864af423e9202a75b0f0c92e5291875a0b2c39e90231f763fb48db8cc103c236f483280c501864a426f7c4e11b49434e731874921a637bc39e83672626192c693874f17ea4eb4a308e631bde1cf4989864b1a4e1d3c82585450ea23ffc3a68c83235a471462d8c5d18c2506c6b954618596408ca3091730a8a35a43a891c31e6637fc3a68c831fda02247a985c30e12421ca5d53ad9cc6434c989864b1a4e1d3c2be93ad1fb2320c850925ca75b4eb42a28f32a1a7434c7f98e630e924b3499e874f26264f044a590cd256e2d54538864b1a4e2cdc2be83ad22e649dc9d189d525b615142a189ad16fa470c70c874d164a320c70685c31b3a33ac9368c5b18ba122495f925f260a354437491092836350c2a986a3292651f48608c61157e26548898d2b133e51c420f89b515ce4ac472591a314b63d8453292ff1e8229e4a6590c51eb54b363a793131cc6192c693857d259a3f6464190a10a8a1d42966d3131cc61d3c3a492cd22e614fc2a292030ea1434e2a28750a1430eb48b9854523614f067fc93570a8a4b42966d04b25993f4e7e993c09cc7398c2a28750a8672d1c5a494331ba937966f28e809d870b3476154338d5e1ac4a194e638e9214fc3a18e6321420f0c3a58fef1fc24c4c3a490a121a61d3c2a291730a7e1d0c8f283ad28b21d347068bf50da251249b790ef1c1641b47905389a71204fc75f50a18a7e1d0c2a185410e921d2c989874f1fe62fd48dc90a1265237a485093290a824c4c2a191b90a7e1d0c1d6854522e61d2c3a78ff317ea36dc7f0904123be1cf463792a50da249b49d886bca54b) (q (ReplayFast.packedGroup 6 0x4686106821323414ff61e08e55874e395292bc73b080e495a8c2cd892309473e7be8f83132a33eaa66c08b01de013405182cd01d53f568698ce6a4e315149384f738e9a1c247b98fd11fa949c693894cd059a49c43a883c322e614fc7f791cf27fa1d0c17882e30f324eec04583ad21ea3aa476a8d2528b2474c61f81ef04ae310469b53bb878608449c691fea62717047144eb3a346432c9538def1f4549c693885450ea21d24759931327760b2c270857b0dd614fc3a1932d1ce6164c1e28da50a8245c467b866b21fa415a739ce7325a250143a653bba7761cec9898eb309c21d242a287510dd60b2c29f8743265a0eb468a917308be368c70d91b10e421c7c71993a322361d3488b86b7194612c41558c531d8a41c463294b2a6274c4c9dd52718a8a49c43a853bb8a8a49c43a853138e924c4c9dd933f0a8a1d443a48eb309c21b64a4783c525a24d5c778874aa67f4b243a35345a68a3582a47d48f26e150e62a191b8a7774c4c4ea895f1d6615ec3a485450ea21cec165853f265a117c9dd83c5287215143a883c50e924cb44608f7912ce4cfca4f911328fa26b41658ae7075a3acc5aa8abf0db23b0482f874b1556375c691916b1b824a8452d899522b2267c6e689b51f1e37842588a71238e4bbc5658adf229233bc683908514ca468ca2a8d1b271a49ac8ff8213185137866eb8751078a23047bc8b7d157e1d345938de125aa2cdc5389104a8731d1c100916b05561d2c6b1923d28721b4c32e87091b6a45cc8e154398e9a45cc8e153bb8a8a1d443a4931312be14fc16583ad1d6613849dd8747040245cca1c93370da61974a559437265e3a3c66253379d66138439d85450ea21d2429f932d08be4e9468283ad059645cca1c89d511823de44b3933f28fa527c88993bb14ba45643a3820123ba3a0c99b8ae716fa2d543a68b271a921d3429f87491d664eec3a382010a8a1d44159940d1a6535263a58aa91b9a29c4a1b8d49238e43440f492ef166e43b482d8e931ede25247478fd8a65b49ac99653bb89c21b649b885d90bb64eea989c53f0e853ace759874b26261cf43a485450ea2466c99e8c3309d60b2c81193e90e9a425c88b8201041a1d1c8d5874f21d64f5a84bc2b7212e0aac1e294b898671d24989919b0a8a1d441d6873d18661d3c75590eb03d20bac8db53d783d24f5a619c749233630cc9648746986730cc3a68a710da21974a248d9d164a35444ea85450ea23acc3a58dd715564c4c4a590cd0e922df45aa8abf25b6527ca3e911328e237347c78ae7059644dca2a901b28022b2c56f914922023e7c8498b4d167e469c59b501b935a35448d189b5132a267a619d19b26261d242a287511d661d2c9f4873ca3374c4c3a4919b234e1d3a8cdc73b0a8a1d44759874b26260eb43a4919b186613ac68a86eb22e60f142a0854322d6470c6e087471c5e1d32619c9d5129643344608d4f25b6527c889947d0a8a1d44759874b1bae2aac98983ad0e7a41443a48b7d16aa2afc4af8f6f1d26456c6e68f8f18663acc3a58dd7157e2aac4ea894b219a23046a7919b25b6527c889947d0e7a41444af8f6f1d26456c6e68f8f26261d242a28b7d16aa2b9c80d93130e9215143a88eb30e960eb4691905f25422b9c39d845f0afa1cf45be8b55072a503496a9099028204f49658fc31996470c9f183c521a615049d491b917b24dc45388b2727064bfc89b8a5b14ca52fa84cc74b281a3eec57383ad1a46375c5558b55157e29c497f909915962b7c8a48cef233e0b7c8c983251fa5467e59b8f9d21262d3459f919f210a299452d92a901a64d4a8cfd19f1a81406e3a68b251b3a44dc53892ff21322b2c56f914922023e7c849901b169930ce3a38a5d29822b2c56f8ae7255245ac10082b3229230cc6778d9d28660d6c5ea8be5279a3f0c6db5433964a45248808f9f21262d3459f91a7166d406e80d8b3ea0bf1cec22f8c5b20bd4b5639d845f25aa50ca8cdc5450ea24c4c3a4938d00b24b6c6484eb38a8a1d44989874905963acc2a287510e920b2c989919b075a020c6a5936d25b650e40c393529d671d3c75590eb03d20bac8da903d1d65466e3a4919b0e8e4b249584d4984020b2ca1b8d97276e091c6a4538fa0463eec9c752b1a3361cec96d85450ea24c4c958917329c2117c3a48747040215143a882cb26260eb4a1b938d1d1e3aa49a98cc5213a40828eec2b9077a0aaa958c18727f93f663a3835b0e76112c22f857d1ac247640e88cc500824ee476f9167213a3a9a8cdd19b0e9215143a882cb26260eb40418d4b26da4b6ca1c818726a5466e4ea87490a8a1d448cd83c51fb24ac452d894b219a34643f2931325a21d3493b91ab1aa2524c7c18f870da21c2432e91dd20d6501492f93e712be3674592873d20a2463c98985450e924b443a685c30da21c2432e900b0ea241ac39e9023041a3f0c93b92b1059653842be844b0c96428c8708ef902764b2c7f69091018e36f277cc5c30e1215143a887490596538498983ad0e7a3be4090879926ce455a77ccef904de475c06e93f5210d463e4618f6f24ce39dc88991590a7e463a7ecd19b0a8a1d441e294e126261cec2be845f0896192c7ec9003190645cc8e1519ba3361d242a2875105964c4c1d692db22e650e28cdc73d23361d3432e86d1248605046ee93710bb64e9a921d19b0e9a) (ReplayFast.packedGroup 6 0x3f43ad54a39a0a528a844c95d0e7e230439e894b1ede422270fc73f18fe387c68f50899b9242247b4547388be164ca398da4a99f2f848cc90cea2fb1d0c1d68d0522fa022c8418c27182a3aa26afcd771abd4a9e9538f649ed3230439d8dc920763da4a678c5d1c7d3b866e490891ed135065968d40a0ab2d346ce9054a57f1b4c26c86c29f9b44047d08d9d167134ee71f8f68a26b36b489a54c79ef2531a729d49521814cf68f38b552679464e7248dd2a13f427c8d152538e9e1d346d68b271672494c55f8e7f1f224b9c8c94d139a26353a99dcb551ca137d65929046a0ab2ce43a78b4d169e2d1c5a4905516760cdc6fa5193a26e4524593874d0e9e2ce46d6919297db028c5f64fb79f6e4cec6624d139a26511a8a9cf751b51494e7c98ac7226e33cc9295017958e405c9304e459a8a344c72252539f3a4524929533d9f4a2d3499e8d54a3274404929533d9ca23dd27cfcfa1220236b459b4ea196563a826f1d1671bc535066a08b40a20344047cf4ea1a2022d02679cacd15c13e4e5658f929f072b2c5704d199a323e0a7becf7d1f053e965be8fa49bb32df46ec4f7596fa3dd281ad08f206a0a9a6abc6911aad52de2a0874497d72faca5b530f8c524c3a62fcc5f19e52f3e5e78ea0a75b4eb43a050b7a16e1d2aa6dd4db0e815366a6c873ea7ff312c9ff536184024d8271ece3d0e75380e7018742a50714fc3a2509f9cf2427a7e4c1ff1f915006a0087489cf3353c73c5491a92215143a8522fa45e1cf2a48d4910e9a49c4941933d0a8a464c1e283bd07821d241d682cb22a6394c941933d1a76464c1e283c30e920b2c4ea8fcd166e15145be94910e9a4afc29f873d12963b844d68fbb271e4fa481190cd293e296c554947d222626548ac899f1b9a26d462a931518aa52443a68e5325064cf469d9193078a0f0c3a492bf0e7a4fa455492710a86412c29f8ee113aa252c866947d271e296ca4f911322b23734684902314e2471c7dd905116aa3f3459b854516fa2b9c5939117041a0a7c81e8fd51f86419446190e925424bbc6fb927d14f229947498eab1edd4c5698a8bd3014e06246de934701724d4a98aca5b14e2471c16583ad13aa0f0c5aa83c1077a0f14573874d227a330498a81e52816365c617808304f2303c8b98fe8985f2c9c3a690e925424bbc6fb927d14f229948d191d5244230bc1288be2a2a71d1c15d938f22a6080439e80a7015233dc2708efb22e64fc489e93a50242364468292c327860e34768826d268a365a62ad2712506394c2a18d3b2326412c29f89ad078a0f0c95f8ee10a8a4cf4a48874d0e921cf48118995133e26d49f48aa913aa252c866947d271e296ca4f911322b237346848a711f760b2c1e083bd1f9a2cdc5be8ce3164e31546698c5d0c5e114488491a314ca530453c91d10892334c1d68b5515ce445c106903d26e23f0c04486d50d963fa42b58f1f1a02124c83791cd19be37dc9bd927ca3a301640d891d1299a52b405f80bd01723d5c89e8cc103ca502c7db916f22aa331467a81151e4d3aae4af86eb224245c27eacfd527dd464e2a2933d29221d3496887489f9b34ec2a2933d29221d3416f8f451f9a0f043a491931d561cf47dd902322e64c6417d8edf20e63fb48138cc09d5752443a6832107860f141d582df22e63bec75592bf0e8e3adc1008e6aa57f1b6495f4fcd8a8a4cf4a48874d25a21d22735c747024e0c7c17c82fb1c0239ac96182431f993b7e39e82f905fa380488a803d1dbe3ab41268c9a9a7752443a6933d1a761d22770c94b1aa2353c27592af11853ae638f857f0daa3ae299ec53f0e854a0e941933d0e913c9e7938ee11dba47c474a52838a7e1d0a998c74f06d64cc2729ce530e8e4b243a44e53a9221d243a6874b1ca64a0c39e93e925b61d0a941c4e10db23bec3a192830e9e4f548de948ea5070e5416f8eaba7aa45cc9994e53a06a1d2c05192cf0e91524693894911ca61d24755928325921d1a941d04b0bb646b2722ce4525054d7637584eb0d854afe270948e9d57431c3a587491d56524495f935c97df06c4168805917dd394e0518e53292234943a4903129aa43f43a354d58cba49c436894d50d7a13d4a344d258e9240d46928747040241aa692cd250e9240c40519491206a49c49dd9007206a52d2803d45b0b861b44384865d200e3f4491f868921ae156c7144d25a922431c9ae8749257e3aaa818d35d0e925244863874b1d564afe0d89019273a04ec090915f28094f1e32e86c90dce49ba755c53f0e853d9e8058fd69fc737347c851818e9e0bac8c054918e924d7481190c725b64e429aed35d29221d249388fe325921d1a7f1c73d0af612c48258fe323594d7672994910cba1d2439e90c70e964d741e28f6727394d763a4874b056e028c8084d578d1e4f8c75e54918e9252446ab92c90e8d5246a488743218e4d7438487490e9e0dac39e84b11d561d3c9e392bf064e40c2755d2c90e8d355e39e84b11aad4d7629f8743218e1d3c3a4935d1fce3aaa9aec74b1ca6431c9ae83c5056e1d2439e84b10af6150c69282cb0551349639e82011ece1d1c7f18e12a6bb1d2405192ce9ca71d2472990c6a77718bc224945b24594b8e66791aca72301643a181b10e9e4e443a1812725c54e469c887430e9e4eec09383ab06d604ec0c3935ca7771d3c7dc91811981))) (q (ReplayFast.packedGroup 6 0x42ee67e87450e461d2485d8cfd078a3bdc6438cfd078a084417982f123fd42ee3a290bb0e85321e3a28cfd078a1c8c64391c31ff940267fc894a9ffb321c3a28cfd0e460f143a68ffd1fc219748044ffd8e921cec3a08cfd0e8a321c7fe8d930e8e1d343688d8d0e421c7c3f283c5289233f43a28c871ffa1c8c1e28c5ca8931d3ca24929d0e9a1b443a794490e7615f482f8e0b198e47cc840843f20e2516ca02873f25a646aa94ec2d123521cfc94e8eed20e201643a3925700b21d1c88f90d8a4af331c92b90d8a53b06c4168929d1c5645949e786c0a3531d34368873b0afa46ac2a091b9087e46a48f954058e9a1d3c6c68eed836248240568eed28093176a1782eb05da3aa462e901104264bda787c73b0e821d1c3a2874d290636326c9c7470e9a1b446c687e50e460f1467b8d930d821d2467b845f1b263c3c808821325ee1d3c8d5873f234206c49e752f7a5ee3c0c76d51c98e9a1f9439183c524e23bdc8e4873f0e9246bc3a791ab0bb617648d651af85960eb40f482ed235e46d481e82aa9ffb321c3a28cfd0e460f148e1873b0e8e1d2c32587410896321c3a28cfd0e4615f41e2874d0da251747fe87090b8648b463a8ef71fc2491492f8749095231b41658fd70c8643d2643c7450e8214fc3a1525f8e9a1cec2be874b0896192c92f8ea7245a488c6435005a00a3d9a96ec6b925b939f68ed8e7d2571427e6f28e9f1cfa252c84f4cfd8e921d048d2874719fa1d043a292f90e7615f43258be90e8e1d04a1f874519fa4be46be943d1bf2412c8d64df98e821d1c67e873b287e1d1497c8d7d287a192c225874f07560b7c7a58e0d072a37e43a3874119fa1d1497c8607235937e66fc85b723592fa639e840b17d21d1c39e840b18a21b646c78cc2a87b49c41d6943d0e7e13ac8d3874f0a8637aa6becd7d0e9e1d1c67e874d0e821d1497c873b0afa50fc75e946d263535f639d87470e8250fc3a2874d1afa0eac67e85c325f215f4325844b18ea3d1c1e18c4b290535f698d83c31af93d1e3a6857d08963d1c7ed92f322993af63a3874d0b861c2439d864b08961b448258c750cba3af499a860b19653abe3a685c30e121cec325844b0da2197482594491d5e40bc2548e31080e100497e9000a1bb2304a63873b21ba499c47688eb225a126c93f543f8e824f443a14cfd8e8a33f43a5943f1b721d048d287470e82373ca1f8cfd078635f4a1c874e9b7336e43a654398a8213ac36886eb0cba50e43634dcf8e82373c2a287449b9f33f4a1f874b0e821d1c6e7874d0e8a1cfc0d8873b0afa4e2470283c3042232c46c68e551cb247fc8ca82f1241d50fea1f8742a5bb1d343a7865d20024b74887543f8e8214fc3a24cfd99fa1d1276dcfb9285d33f63a587410e8e33f43a085451db533f6938873f26361d341ca8cfd287e1d3c8d393d10e8533f698c874f23be3f848f1853f0e854c6e938873f0da214fc9f4931b0e853b6e3a5873b0e8e1d0476d874b0e761d1c3a08cfd0e961cec3a3874117ce1d346ee91971f764f8c86993a9274e0164a468741274e465c3a3874b17ce2f3c2758059036247c475184f30e761d349f190d327523eec39d857d285a33dc93d542d8e9a49ec0d8805905a246841ca873b015a02bc7548cc1227a50b498f8f4b031603825e7d27b0e9a1d2c0568bcea91b4b8ca468e970cd646b267ec73d1b1a138436c874d0a7e1d0c9f1874f21a64dc49d485d923593b6e39f93d10e86312c3a693e30e9e477c7f091e2989713ac97d857d235a312c23193a90bb63b6c2888cfca5c74b8c75453a78e822f9c3a691971f764e9c3a08be70e9a465c7dd873b08be1d1c2be82d100b206c4a5c80ad23094e9e39d874708be1d2c9f190d3275215f49d38cfd0a82333c23f8ea923e6362497592cb19814616042918525d5465e3a0853f0e8537763a58be70e9a0e5498c874e97cf1d1c3a086d117ce19749c78ddd232e3fcc5f387410e761d1c0d886d10cba13cc9d591f100b20b449c78d09240a34ec2ec91ac9bbb37748d64ff38e8e1cec3a08ff30e8e2f9c8cb874122be1d1c36893e92905457e8f8873b20be117c368865d271e4fa4168805927fa3424248848b1fa206c48f8865d0da21d2c2a191ad251a333c2dc85cb22aa457c75e8d8319e204841ca8f2f1d524fb460d80eb00fe518a684c1b109e61cec2be91f31b1210fc684928d199e457c0908ea925d633025f3d1970e821d3c1b583ab024e0b4402c81b10a7e4e449618213027a02bc5f391791f6d3fce22f857d19fa15042a18ff323724ea45ec51978e8214fc3a154b98e8e1cec22f94b92906434c9d4857d23e213cc6608491235a333c9a94cc1a07a1cec8f9843f1986333c6609349232e41c479e907ea75733dc23093ab237234ea728cdd325323e847d28da91eea39445a69055226a2c929f4c65d26b94e3e27a85db0d7934ee9ae873f036249bc35e8d0f23e204848d08c2b85a230aa68fcdd725cd30c605680af1f713bbe3118e28979f1d0c3a891e324d62f3a786c74d06aa3c347778c31067233125e7cbcf227944be8978742a6d304749b44d8f8e8e17646c74e35968e2d2471a924b067e03ec68f5369a6d23b9285fd1b926e1356e6a2899f11821cec4da91a31ab642fc69d4f9b9f36346274cd3291fc21f1c609c2df182537ae6f58e9898bb0b4475482a09a3f) (q (ReplayFast.packedGroup 6 0x484c7c84e799cf239da90cd21925bd427e90c8ab49c8b391484f520ba4161cea844d0890e7d45f62c7917ca7ff313c9ff4e459c8a2fda7c0c2d11f014dce9b98fa70e814dce9b987410e9247f43a78ed323924444159820125ea409489d80af1d0a1d0a9b9d1fd1da647243a487410e764dcc9e8874509d615f415982d104024e7c8b9917b0e9e1d2488887430756522c9a482ed1c06308403f8e4ea6e71d3c8e493730e7d3fde7fb873a9a6b1d2c3848d34a3fb1d0496d91fc98f74f2473d4c7798ee31ea8fed1fd0e89524e24e8f12a3fb1d0c8fe874f234e1d228fec7490e7647f439e85811da61d3c3a183ab23920804168949306d6049c0d8918100b24ff49b08e0f17e61d0477291730e9e1cec76991fd2392080416887432926049c39e836b00b2383c3a58bf30e8250943a682df1cda0eac0d890e31cd235ac668874b1cbe112c39e85811a3a41d436c8fa71e964eb417d8d771d653476668874b08961cf42c08d1d245235dc6af90711e363fac7d38d0d05f23d2a772cee526d21d3416f900d184639b40c383211d520a94998817122b950963a5844b0e7a16043a186d3228645cca1292391aee46b4618939097e747f439e94930e861d3c1b580591c1e47249b08ed303620b4439d85810e822fcc8b98ed30e761d3c3a18127239208041d592c30a864d3439e86d322864d6c709850929614d363a6911d26992fce9b4874d22e6308e3a78ed306d61d0c16f8e6d0642049c1d5900d223a06c402c8ee527fa4724100873b21c64b0c7348c231ac22fcc81c915d245e3f7a9b4c743024e3b9439e83ab0da612c48b9935b25864da46315493a9261d3c76987412392080464b549391823de48fe89491a9e524c8608d190e7a1cfc74f895d1ede53747c289ad24ce26d416891c904023b4c3a7874307562aa439d83c5078627546d18e8122b637345738ff90e7e1cec8fe873d0b021d2c36991611c7235dc3a0844b228646b430393909ff31d343a082df234a3fe42318cf7239650248b9928ea8131d2ca048d650e761d2c3a08b551da60f1439e84d70b022aa48e492290db22974a608a6524a64a545594ff9932a2d544ea8ff90e7d4e462dd94a49863397c61882a0a3fb3b4c3a791fd0e8247241008c979a9a02b40578fb91fdd47f676991c923fa325c9c851fd8e861d3ca41895d1da6275439d91fd28e6235c86e87410e9a265446094c7133e356c2be911d05be0f0c2758f7928fa394c8898b55077a0b448e4820107820f144d68aa90e9629c49af94711b9a50047d1939f15ce0ac49298ab320b642548448e9f18be4d4473d944d21963b841b08d529f471d0c3a7948312ba3b4c4ea873b23fa51cc46b90dd0e82265446094c7133e356c1e18b55078a2b9c7fc53a1a3921cec32593a09ab726b44da8d5b0e853fe655488c1298e257472991131ef251f4a388dcd14e21d044d687430e9650049298ab320b642547fc9088a1bb1d2c3a087090e76112c3a1874f290647f4a3988d705a2472410090dd12963e8c2318cf7229646b27d1d1c90e9e4d7c3a1873b1da60f0c27586d3284a3e8c258874b1cfe2aa446094c71ef22754a3e895d1ca6444ca2e8a5d22b237347418a71238e4bbc7c88ae70e12112c2be8b55078a0eac4d68b3922e645ec4ca8e27133e26d48d1905b15664b9c8a48cef1ca23d8c94b808b23b6448c6ed921b275a39ea86ec74b1cfe2aa446094c71ef23b4c4ea947d12ba394c889873b0e82517452e91591b9a47247418a71238e4bbc7c887430e9e520c5738709089615f48fe947311ae0f0c2758b5505a208041e289ad16723dbc86e89b5208a416c55992e7229233bc7288f63252e022c959929f08c64e7c8b485411ac94a7e3a1808b0e9e07a41688ed3253e47249af89d5077a08041e083c529060eac4d6917323c2448c08f8c0f2136385c1b08285132a2f8c7b4547389d651caa15c4eb0b1615e46d251fd8a8a1d02769ced30e813c0678091fc9da71d142a28750a84b160ca1252298e96112c68e9229195d530e1d894c29d6745a46864d5b9ab63a7c7595351935a1d0c9108cc526a2476a8a1c73d0b06450a998c74f024e01649988ed328553fde1ff8ff69c8b3914a634f699ed2476aa12c523080a50928a1c4e52285317e20586d918bd312e99483c31895422646b908912ba252c39e88c10e764a9c6f78e7ca39345cc8e44d85859607946c252a79296235c460895d21124a9c9284ddf9bbe45440d78e3501c944d689a8df4a39347243a887450a8a1d026adc9ad1182252c6a7899f136a1d0c39e91a3208a356c6a38c5927c14a9e46b93cb254d35fe39d8445093635faa67cf791a9e524c73c8e772226530497794cf21913ace460873b1d66379267ece79136947268e48cfd078a1d143918741238614fc3a151c98e8e1d048e490bb0e8a33f41e28f0f260e315a787c7470e8242ec3a28cfd078a3c3c62b5307a60e1d3439d945d1fc2481c1e2872318ba1d2262bcc5b18ae1c8c7588e0d20021d3ca178ef69e1f1d243a3874d0da21d1467e873b21763f8439f8741095e316c62b83c51e1e1a9c8008ec7290216e486993a923593c3e3a087450e9e14fc7878742a3931d043a28cfd23921d043a2927121761cfc3a38c5b18ae33f41e28fe1248a0ba43a784b725b947261e28feea48b1d3425792450e96472477bc53f0e85) (ReplayFast.packedGroup 6 0x452499e8b371862451c7e14f158e7e1d2c6578f1526f2323a7f8c7450e863fc42a2917323853fc660a87450e921cec9198463239208043a58dfb22ce48226fdc74b1bf61fe43a5874d0e124dcc32e8ce30e76112c2be8ea724463fc498193131c16123c7b98fd1193a4c048584dfba6e61d3432e8ce30e761d2c225857d1d4e488c7f893031bf6123c7b9862d216148ce3a285410e921d0c3a2873b2466117c67b8d6500b23b0a6b2cc150e96359439d844b0e8a1d249798f8d235a0b448e48201246633dc8e58d35164e4b049cf9373209619ac99489d515ce1cfc37584eb283e328ca688f1d25761c1438386290c62418c39f90e726e61d149ae84eb0dd61cec22f88d70e96112c6bb894b09f2521463b8e9d198d35de5548c150e9639fc8e48e8311823de47cd8a5d1f0e29c47c594c7293e444c8e392ef1fc644dc4ae89ad0e861d142a2873b2076416493092e722923a846e98f63252e022c1d682792572078494350638e7a52148318e9d18ee35da919c74b0e8a1d248d68ccf24d623047bc8f9b13aa30543a593730e8a1d0c3a492f31f1a46b48258a5d1f0e19ac9948d6505a247241008e83135a151473f873b15522b9c2be873f298e13ac919941f255e50aca4f8da5164e328c46b8a7122263e2c8e392ef1fc644dc83c873d129640ec82c926125ce45247508dd31ec64a5c4ca9088a4d7016416891c904021d0c39d926b26a63244754849123963a9a83cc7450b2a4dcc9ae84eb0e761d2c2258c15290a1b5c9bc90789f1b4bcc3a491c904021d0c3a285451f1a333c90052c18e9618ac9604c778e8a13ac9b986eb0e7615f463b913318f2524c20285950aea3c4c9ae849f203d3e6e4ca8f9a9f1b46b43a2500991823de4a63949f222651f48ad91592076402452e52f38e8a4bcc7c6874b0e9a1d2416891c9040230546b2923319861cec3a6873f0e961c248e487490402112c66785bb29a249ac9a44cc39986150c3a252338e8a4ca49b9865d182a472439d84eb283e4d7436486cf246633dc8e58c6ca4671d2c225857d246636942dd937929493e363a292f30e9630546b28f8d0e761d343a5870923921d2422585bb29a2501a7c6ccc30a861d12989c74b0e124c4a8c6c74b26e61cec3a6918d0e123e3263bcc7722663d2260ac745182a1d14938873f09d64dcc375873b0afa47248ee8749059608047799329234a4f44a0f9281256a4c8c35f92af22421d0c335874d075a36ec9bb808b1b4a45ec8b981e12246437ca298db718321d2c662844b2742013c7ac93949de747243a4820123ba2754573874524e21cfc27593730dd62304a63895d157e1cec2be8f7925b645aca038ef31a9a1d0c4d6949f28fa1d2c554908f1f4e0eb49d191130896488c390871f234e4e349bb91ff015e2cdc7e28fc3184e3f84173917d1c66036c068874d164a46a470f873d1296235c4758a5d207645649b14c158a8a1d42613c7430116309c60a9268a7474dcca0f9173274547763a292710e7e13ac39d857d2392445c3a482cb23ba534c84182b325da47b499483c10a7e3e9c6d291730a82150c3a18d0523724e3487a808b075a4fac140827f2246390c60a8119268a3644a11825917e23b2a841c7450e92534c46b91c9222e0b2c8ee8e8313aa2b9c938873f09d62304a63895d157e1cec9b98f790e962aa4225908326520f048d293d10e86527ca3e91a726ee43d40459113166e078461f846308c233dc8f68deb23960ac452e915918da1d345938ddf235a32a46518a711e3a471c31e864325de439c943931d219644dc7498f9d20b23e9493091031b5130fe99493d10e864ddc0f083ad01160b2c87a83c10e76112c88b92710e7e13ac2be91c91b4a45cc8bd91230a82150c86f9453187e4d148dc8c19198a013c9ca8de71eb230e46128c3b2895420e39d874b0896445c2be91c925b6501c841920b0e86423c7d380af18ca51441d691b10e9a46b46548d3498db1cec3a5844b0a8236ec6368d34a9a749c439f84eb0e7615f49b991c9255e534c22f92db26521adc3a1917322d6501c1d691b10e96358c847844b24464632677ccef2531362e89e8d8b1f7d48f69b9923d276535066a0874d164a36747e68fac98f708ac90252bf8dd6197495f503b92ba23047b794c70e7e3a4c81d895d11823dbca63873f135a1cec8228e9318f633f294cd29924261d327d6cf931f5a370a830d3db20c1484e5938ea0a49f0b9492753b38e9a1c249d9518d8e9a19747b94e779cee463490954938e7610148998c7929253a867508f9f1f4a4cec6d453b9a7724a6c90a9220a5d33ee4974533b9eea3e4c99d8dad166e411a99ec74d164a367499e54078402501a881cf75158e3e4c7c19102a6c7525c9b14be197c246649fd5363a6c6533c89b90292292479c7d08fa51aaa3dd47c9933b21f6411c95c8dd327b64184563523d8e76160c91e4dd79a7a49846eb8d1f2201370e6e18b4b1a5e36a26ebcdd71fc544d64ca9042a67b3e7499e5101a26e45248805299a5323e847d28da91eea3e4c89a933aa203479c8808dd91f26454a625cc4b0e89344e7bc8d13298d4296a4d942121494cee5a7933a9bb32d346ec4f93969a4cea7d6cb2b1f5934be5aa8d2e9f4b2d547d24dc396aa370a98ed31d1f25484e9098f929b9b37347c94f8fa63a3e3a96fd2131f1d3e4698e8f909cef)))) (q (q (ReplayFast.packedGroup 6 0x2fec02c82011d064dcc3a685451b3a2c941e082b315ce03640698f1914e24bfc6eb874d182a4dcc8e48eaf211645545fc8de69baf297482c8dd715560eb49f981e524d53246648908b1a1e30ac0909205198132468e4805919223a3c1be8fc89b1b1cf44a48d8d2286138425886d329624afc9958d4f14ba4fbc8b9895f0e9229c4a4f947d19463c8c7b78e831f16444c6ab8aab238e2cdc6eb94db20b13c6612380411e3142fe3a48f8123924dcc3a2916b26521d3491991730a82150c85f8f9b1d1f016410087430566022c1d68e8f192236140e4924c9f3747243a48e8326e61d1439d857d22d64ca43a68a7111823de47cd89d50a82150c85f8a5d1f0e3e2c919874322e615147c081b122222cdc9d28bfb00b241446ce8b2515ce51cc06c80d308fe257c689949f2226471c8df92330e9247245fd80d926e61d148b593290e9a19743a1917305a23e0402c81b104020acc36994b124f2343c6f38121023635849a48cd3039248f4a3351bf92963dbc74990591bae2aac1d68e8f089649ac6c291bf244942fe36890bea2d71d24919916b2391422e9b9865d0e761d142be91c921163a5c2f19317282e4a327c0c74324661d148e4873f1f021cf4a3b874d234a1d245fd80ad015e45cc89e91e2a8ef4dcc37591c90cba52c4a3b93c49f031d1439f84eb0e8648cc8e482b30e7615f43a482011f022fec168932919ee02b405792af22f630743a2873f09d61cec8e492330e923e0499492af11ae2fec67b93a50b2a15f42a1854128561d0c8bd917326e6469405780ad1d0627544608f79298e527c889947d0dd62b9c32e8e2f257e29744a58a7128e240ec8e3905922223224592913d23c530763a681d5072a0d6c89e8c1d233a3c249718ea91b16112c97c8e09191a31ec7664c89966e1d149b993e90d9e19746ce86eb182a375c5558c8901160eb49b58f28a2232fec05780ad1f020ef41e082d104021d0c159911107563ee49a48d9b2666380c1c7807f01ae4d146cc52338e8a14fc9194c89a6e61cec64492ad1b8d48ce3a2874b0e7647243a4923308c631ac900924f24d548063a48c6b00b20b4439d87450afa48cc27a8463240236946828743265245cc3a591c908961d347e786450c9e436439d914300b234143a2846309ea47241008c150afa4dcc671949d0b1a11fc6e394d91aea319494093c722aa32f49ac93411e5d43661d68e8f24d643640f28c0b276d3f3e39d874d22861d2c384874526524be423184f5239208042258c1526e63f3c6fd92231e7a31943fc928126e238a45f790771fd64992635c7490e761d142be923309ea118c9008da51a0a1d0c994917311823de47cd89d50e964be452e8f8723923a0c4d68c150a8a39fc5548ae70e7e2574a6392af28561654a4f88d7222645646358ff715ce27548e487491d0648cc3a29201265213d439d857d08c6369439f942b255e235c63588c11ef23e6c3a592f914ba3e1ca63949f222645642ca82d10e8645cc6648201135a30549b985451cfe2aa49778fe31c7a2aa460a874b1cfe23047bc8f9b13aa1d1491992f914ba3e1ca63949f222645648e487491d061cec23184f524024ca439f92af11ae4bbc7f18ae70afa3694a158c6b0b2a4dcc37582d10e8645cc10089ad0a8a4afc9f4928112961b24367867b18ca29c481d8e611f9e416432291cb24c242c465e92e71e5a45242b68f97132a422494b8f631ba64a6459b83ab1eaa366a71ecb27226e38f48b386450c9e472c9dc91cd015a0eb49f889951cca403c59b91a31f3a3e946d48f751f26479c8a492e72012498271ecaa9182a1d2c73f88c11ef23e6c3a292f914ba3e1ca63949f222645648e48e830e76235c9778fe3226e1d0c4d68545089638f44a5903b132a42249ed926125ce45247508dd31ec629c46ac4ff78e7a25248a18ff707fe3a7c7b78b270c8a193c6d7923114e23a4c71091c720b2530473b9261226e4b9c04583ad21be452476a8c19132a3a8473d919298d723047bc8f9b0e8a1d2c97c8a5d1f0e531ca4f911322b21cfc2ca93730dd6257439d846309ea26b460a8e7f155215f43a68b250cba1c248a192bf27d24a04977894b0d921b3c6358c6514e23f8c81d8e611f9e3d3482c91370c8a322493090b1197a48dc9738f2d2292326464285531ace265471f90e71c923dec6e98d40a4031d148e487490e8615149008ff0a01329c482c52ef91823de4a63949f22264bbc53891c6a403080492792009fe33fc43a482d10e8a1d2c91992f90e76118c8e482010e863054225857d0e9a1c248a1900903620164a0387f9241648248e083fd211e3fac2e08ea7240a331c9b9874d0cba1cec22591c918b633548ec8f72998f1d0c3a2873b0afa331c6bf90d8a80f1d2480480590e8606c4919873b0e9a450c3a58ff105a21d1497c84632392080460a922322ce501a911c74b0e9a1c2439d844b0afa47247539223195e41ec902918d19aa47666b0907723b140263a591c90e9240248b39406a01327544608f79298e527c88993730e7e1bac3a587450e7648cc2318ff111ae1d348a1900912ba1c2432e8b250e920b4497c8a5d09ea33248e482011d0626b43a18c150a8a39fc2258aa915ce15f471e8fcf2446252c6328c6120764c9435d93c729821c7c7f191371e2a1fe498991c11fd647641209287219e4ae49ed926125ce) (q (ReplayFast.packedGroup 6 0x19ac8b890f122623804a2083ab234e304c7a58f011c863d44706908d183242dca1d8cc523f233d483b8cdca7c7022c85a5019a032061c9f14c678e8a1d2496d92c90e8e477c37593d30e8613ac3a680a305a219b4335874122e2492c8218b370d264b7c9d2854318cd492e8788b4924961a2c898c0ed2262528c645504394e21d24a2092db2592296c82c89d525be25749e9874509d61d1c8ef866d0cd61d048b888d72936394c88991c7132a33ec82182d101461d0c87891cf1f0e1d346098ae7164e32d44d686eb1dce487455f83ad011639fc5ed944125b64f4c3a1874d135a4b7c3a48a710e8a13ac4ea92c90e8e257452d91df0cda19ac3a0899522e233ec46b949b2086394c8898cef077a0f04168808b188a471c57386eb17ba4f248ea926323b6404c6e45263a0b22c9c3a68ee724c639dc89b8f9d23ce45247858dcd213e2aa48928d5897b72f6c63e9131261a341425b93a5262236ec69e8f91118644dc90d8f9d23b6479c6ac9149213e3c2a5edccc519da2f6c69e8aa926a9404e978894b0a8633d4809521da5b64b2452d9059238e0b4405190f115ce2c9c3a68cb5243a235c96d904f18fa44c4a4b91db1a0a4e946dd905ca43b487466a90292032061c8f1521d998a33b490e8f8f1a7a45b2677d2d10e914b7ea488740a43352443a054418e8a51048f453d3a7a61d0275ad2db20d64e4c8ef8744a203476c8804e6f8e9207a41658e6f1d6a3802808d0110e7d525e8ac949720b2486496f916ca2c7458c7858ceea02352443a05355a4c24b9a6d1c8c31b46235a6d6c74d164e36b49734fa59b5a3e927b7cf6f26aa4bc2773cee70e9145b689b916c9dcf3b9c808874d23f61cf43a58741218e4dc6a48873f09b247a436c92db26e24a0c3a18cad27c62f347e153718e9e521c9b84ee7a5b61d2c9c9874901464b3a808d0110e964b6c15b9393237540463a291fb0e821cf427091e927fe4bec8d651fba3f61cfca488740a3f74b6c05191fb0e964b6c15b90110e9147ee3a0874523f614fc3a151fb8e824b6c05191fb1dce1d2c3a291e90da24e4c9f4874f07561d2427592fb07820ef496d8f831fc2199c8b8948705a24e7480c86bf21fe04948aa8cf91c8a3d0a7c1cee70e9647a49c98f831c393b9e3a287411dce14fc3a14ee7a3f61d2c3a691e91dce1d143a094910e7e3a643a48c4d09d64e4c1ca92db272e51140c393330e9e150c6f54c4d8e921d04a48895d1dce4e4c39f8c4d23f61d2c3a284eb189e45c446b949b292a429496d9397014632d48f485db0e9a3a6457383c1072a338459389d5056e2aac5fd944517da0b4452d818702263e1c6c8933307421d3c59b86eb202637144a581d31cf24e4ca48873f189a313c8b8857d19ce118c5fa917b1916320486a4e7991864e0473c934f1e1a492c86889952226456ca608e471eca3bfc830825b15a64b9a8b6d16d1f392f365e68bcb25b651143a44ee78e921d2c96d82b7014640428fdc74124ba1d12863d0c70e893e0e96d91171f0541de83b91fb26e21d3c0f18ee6988b31146218c489d1b47a474691c89d73192475c4beba35a1d028fad1f523d1304e1718c129897312c8f44c479fce311c5f55189a92246227a2cc471e8942de85b91e8a70f4e1c3a84dcd9b9a1d22931d2630e9144068808748a8bb51748f45067a0ce47a29ffd3ff23d1338667091c89fcf3f9c8e45043a0863dfca504fa5a3ce3e767ce8fa51f263dd46aa4f7d932a1d04a48895d1ef933ee4ca87412922257467d51e9a3d247227bacc471ee937ce6f98750a5cf311c9735029988e40a2974cc4725d133be6238cee9f4b311c7d25441a8821d42a2bcc4728ad4e669cc8750a7c7311c9f153bfa77e1d42999cc4726654c666239318a5a3311c96851e3988e478a8e1cc4723853f166238fc49e97311c7a552d78cc61d426c8cd91188f1d042a287449b4f369c3a84c499892311c96b52e1a5c238027c1d4610e914906a4887409be71c8c6f95491a39252443a24c139fc2304a931d263248136a65389400a48334f49209218a98b2574a62873ea5cf3f8c973913722923e748f38fa51f263dd46aacd55272636a2722c23119154d3e3a2949112ba4d3c65a88d70e7e27544ca8e44a3d31d243a3820123d144069318dcda0c249049304e299d1239ba802d0050e9611243178e28a98b1cf44a494c4a31326b43a1895d0e7a252492c92f1231140a655494c12052373488050299552530482c8aa90e9640a47c1901718fd43567868e46a61b4c34a5190d497c349845f09060a4b3526c4ae873f0e7a252474f92f124b13c2e9738f0b19e5449689291291b2a33b28e4d1c90e821d142a287509efb33ec7be5495a92a3df2852d0a5292947263a2874123924b6c1e182091fde0bc417992849fdf4b6c1e18feea49349247404cefa29233ba96dc7410e8a4b6c2a28750a5b74b6c8e4923326e61d245fd80af015a44f43a191731ee2478a9b9d23323924dcc67b8bfb0e914dce9b987450e7645ac994874d0a8a19746ce8b250e8648cc4ea8ae711823de48e48d8d26e61d1439d857d22d64ca43a68f810e8648cc8e48749040206c402c8bfb05a202b485f84f309ea47c464889d511823de43a290bf09d613846a8949f222645ac994928b1f0241444af894b1ede3a4c8ad87430e92520c59b81b123e2503c16892332392) (ReplayFast.packedGroup 5 0x4e1c39e904f19a63b9c3a48a7128e24e14964873f12ba496452d93d31d3e4bc43a78b391d02406482c8741132a2aa463e9067298a36a47f18dfd23b62f846ac9162a70f4e1c3a05117a22e44ac3a05117a22e2ce43a78c0f1292433439e84e1209e27545738c0d135a1d044ca8cfb292247a43a48c7d0af6442c39f895d28be444c2c98e9f28fa403c8d1915b204a4e4c6d2937114e23dbc5548eb5280237248808daca04b30343a18cef25b530369418740980330046069024981f303ca14874d1dce4b6c8b98741292247a43a4853f0a821cfc8d5874309d61d3c6708c0325b2470c98c92731fba4e4c706812517ae0b2c0419171217a4acc81e8ccf0b6e181c6f1934697af1d3c5eb808101da0b5462290b5014640940da8287051e4b847144c0fa4ba1d02a14d42923d141ae96d939320d550a63689429181e1d22a14d42925ae4e3c9df85d91b4d4efea1493bf24821cfa607cc0f22723f149c98eb50e813f167f092db20d608341098fc51d75303e8d586d125b6303c9c9929324de45543a4906b041a084c5e894df1fda45cc8134bd18e9e2f4417692e918223852607c6d1271e486439f84eb25f646b43a04c039806303c812c3a903d20b2c13c5139a27240943a05139859a4b6c05180ed010244e439f84eb0da237cc96d8c4b11ae508416692db014603b40409139293646ac3a789d528fa2574729911328f61d0c0da9151076226b459c904f17be2f745eb8a5b22b23ba40d48741132a1d2463e9381201e469c89f81e927b22b9c55491a328ba0a1c1478c09215a4b94a6088c31d1238b47ab93511dd6418418f8b2525cd3ba696d80a3010203b43a182cd23561d3c1d88ee70da21d043a487092702469c9ec8ee928ba302485b8e5d0a8246e26f9d42925ae37cc9c793b498974b243a44fa58e9a2c9c7d253818146524439f8749259e4e0480c8c4b0e993ad6a48873f09d6491c23492fb2359445e9e9873f29221d028d5d3d30e7e52443a04fe3a9823f8a73bcd3d1ced4f4e96d874927a64b243a353d3a7a619743a284eb0e9246ac88b8eb4a7a71d249e9874325b61d3496f939325a14b7e3a284eb0e924b6c96f895d27a626b437589d525921d1c8ef866d0cd61d044ca917111ae526c8078c672312404c8224c67a5b64f4c3a187490e8a13ac16892c90e8e477c336866b0e8245c46338d0527c61d249e9874328821d1496d80a305a24b243a3874109d6477c336866b22e24b7c375874d2496410c59b869318ce40646908d0501aa16548d38ee70b163ae45fa8f3f261e33bca6183c122e64b6c07980f125be1d148ef86930dd613ac79f874905a2028c9e987430cda))) (q (q (ReplayFast.packedGroup 4 0x3a5e3a482cb20da1d1c8d5874f03d23b9c2e186d123921d043848e9725f64e4c835927719de08341098c4728ae3ee481a92cf1fc240148da4e978e8a1d0429f8742a5f71d1483694910e7e13ac773870923561d3c1d487490596170c368939923924bec74b91871fc20b7c17682eb1fce3904a37938f201615049a39461205a423c7468eef234d461ea48873f09d61d3c0f491551b02461c69f854122e13a5e3a2906d29221cfc2758ee70e121b448d5874f0e92472474b86bf0cce46e48d3808b290e4acc85b4d3f97da34fca61501189d64042836c3c3239241b43a45399a732445c3a793d324321cfa88bd11718961d2288bd1170e9a303c3328beb27fe1d02625cc4b270e41ac109820d18023b9c607873d222e1d3496d939325263fec8d586d309c249bc8aa8bd129be3fb493980731cba06246e591190e854e1e6258c0f0e8e1cf427091170e9a4bec3a093ff2359312e62592daa22f4b6c88b9393270e0aec8dd53878e824e1c88b8c0f250646ac3a7873d2726351416f86d925b6334c77394910e921cfc168906723ea16f48c583a903d202048dd9277186e3834137903f1a06181c8974d4599de4b6a941d2db222e4e4c3a382bb2375445e88b92830e81445e88b92db0e86028c5738c0f1292235c6a290cd13aa51f4a4f9113135a) (ReplayFast.packedGroup 3 0x3d1496893932986524439f87450b26491c2408dd0a987022ca618c45220d2fb674b874d20da1d143a391ab0e9e1d04a48873f23921d245f6859307560b7c808939903d23d14968939307824e949578cf708d2119c67d894912961b648b994b7235a3644a4491b9195638346cf91551b0239bc7d79115053640f477f8089256643e267dca7114b62754836874523561d3c74b874d19f61d04a48895d27961cfc8669447226a444c8e391c90e9240449c9911d1efa3e1c9cc8ced1f1626545938b3915ce3b9c7b7924920b239dc69e91371f4a4524785926120322aa27b7cf6f25e2491c46b50cda19a3de4a108da31295)) (q (ReplayFast.packedGroup 1 0x4724964874120da1d0c29f8744a0db41b43a291ab0e9e3a5c3a682df20221d249cc91c9075644743a08bed1c02361c6628d3922aa0d841b48cf10596) (ReplayFast.packedGroup 0 0x1d143a0925d0e92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004004000000800000000000000000000088400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004004000000800000000000000000000088400000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004004000000800000000000000000000088400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 91, 179, 206, 218, 235] 0x80004004000000800000000000000000000088400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
