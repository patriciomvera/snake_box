import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea19431845) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1c23045089d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12964b494))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd45a1246)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce38c51863)) (.fork (leaf 0xfa1e43a865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbb56f2dc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x5602c)) (.fork (leaf 0x16a2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe75c738c)) (leaf 0x3a06c0c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x132834))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x119882)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19226444885) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdcdb2362)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x11de34466))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc7d8830e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xba1340e80d)) (.fork (leaf 0x17626c4981b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12c8a8)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xd219424829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23645c899)) (.fork (leaf 0x15a29451885) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x115183) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd8daa248)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf21dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc157b2f4)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1422644b895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xed5d3254)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023846e861)) (.fork (leaf 0xfe1c43784f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb65652c8)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215424819) (leaf 0x12781e)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x10317b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba14426845) (leaf 0xced96242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1422741081d)) (.fork (leaf 0x1422744a81d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf7de83ce)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 1 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 20 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f236464899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x15a29446885)) (.fork (leaf 0x1c629451883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe218428849) (leaf 0xd65a5246)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x11d80a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44a885) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xea5cd252)) (leaf 0x1b63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1b42682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11a804)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x13a2344280d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xdf5b724c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x139842))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcb58f240)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x420740c815)) (.fork (leaf 0x1422744d81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xf55e3258)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1c23746a89d)) (.fork (leaf 0xda1ac3182b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ca2d452885) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023e47a879)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdadae24a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21dc3a859) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x9211404805)) (.fork (leaf 0x1b22844c819) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf05d93b0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1e21c437831) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8d6a2d2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023e4788e1)) (.fork (leaf 0x1a62cc49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x128820)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd1d9c336)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12e8ac)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 12 2 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c236464859)) (.fork (leaf 0xde19c31847) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce38c33863)) (.fork (leaf 0x1822844c821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1da394718c5)) (.fork (leaf 0xf21d432835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbc5712e0)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x60040)) (.fork (leaf 0x16a2744a885) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1298a2)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfa1c43684d) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xb1d5c2b6)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15626c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12689c)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1f43d86b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc958b240)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19e23c2780f)) (.fork (leaf 0x11519b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xf45e1258)) (leaf 0x1e2384688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 7 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1f636c6989b)) (.fork (leaf 0xe21a424829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3105209411821441004) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd9dac248)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc257d23c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1b22844c895) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12b826)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x20238450861)) (.fork (leaf 0xe21bc36851) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb7567236)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1a626c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe2dbe24e)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3c4778cf)) (.fork (leaf 0xfa1ec3685d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0599244)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe21a418829)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xf8dea3d2)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 11 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 5 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 20 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21c434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1da3345688d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14622c42883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe218428811) (leaf 0xd7da8248)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1e43b857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xbf57723a)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x7c078)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12a8a4)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1de1c43786b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb45612c0)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe05b924c)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xccd92242)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc216410819)) (.fork (leaf 0x1ba2744d88d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xf6de625a)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 4 3 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 1 2 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 8 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 20 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xd618c2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1ce2dc53887) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x18e23c43883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb035e)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x1f21e43a859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15422805) (leaf 0xc5d84306)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e21c07807)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf15db3b4)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce39471863)) (.fork (leaf 0x1e21c436851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11c808)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x13a25449885) (leaf 0x145683286))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe5dc4386)) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x2023c476871)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x128649490))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xf21a42c849)) (.fork (leaf 0x1822844f899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xfb5ef25c)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 6 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 18 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 15 3 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23846c8c9)) (.fork (leaf 0xd219c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c2d853)) (.fork (leaf 0x1822844c891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1e43a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbbd702de)) (leaf 0x1e230458831))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x5b036)) (.fork (leaf 0x16a2644a885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe7dc838e)) (leaf 0x360680c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfa1c436865) (leaf 0x108609264))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13623c4688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdd5b3364)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xf3de0258)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21c434829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023c4608b1)) (.fork (leaf 0x16a29451885) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x18a2944a885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x11e88c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1b22644b819) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee5d5254)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x20238468861)) (.fork (leaf 0x1de1fc3886f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x11b806)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1a626c4a893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xe1dbc24e)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x122814)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c628c31823)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf85e93d0)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 20 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1f23644c859)) (.fork (leaf 0xe21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x16a2944a885)) (.fork (leaf 0x1c62cc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214424811) (leaf 0x124898)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c718c7)) (.fork (leaf 0xea1942a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10b13f) (leaf 0xbe57523a)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x73)) (.fork (leaf 0x111195) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xeb5cf252)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1c43786b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb3d60234)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15a2344280d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x121812)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744d895) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x12d82a)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 4 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 56 0 (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3184b) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x10f1a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d46c879)) (.fork (leaf 0x12e23c44887) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdb5af35c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23c474869)) (.fork (leaf 0x1f21e43b859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca13422805) (leaf 0xc4581300)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3a05406805)) (.fork (leaf 0x1762744d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf0dda3b2)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x400708de1b836068060)) (.fork (leaf 0xe21b434831) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb9d6c2d6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023e4708c1)) (.fork (leaf 0x13a2644a893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xe55c3250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x2023c477871)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd259d338)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x19231c24847)) (.fork (leaf 0x17e27c4d88f) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfadee25c)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 12 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 18 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 15 2 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1f23846c859)) (.fork (leaf 0xee19c31847) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x19231444885)) (.fork (leaf 0x1c62ac528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ea394718a5)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xbd5732e4)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xc3)) (.fork (leaf 0x13a25442815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe95cb252)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1da1f43886d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb2d5e2ba)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15a27446885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdedb624c)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3a06c0a813)) (.fork (leaf 0x1422744d88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xf4de2258)) (leaf 0x1c234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21a424829) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ca2b452885) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12581a)) (leaf 0x1822fc5c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x106a0b) (leaf 0x1378be))) (.fork (.fork (leaf 0xca12422805) (leaf 0xc357f2fc)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10a20c02803)) (.fork (leaf 0x1b22644a819) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xefdd8256)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x400708de1b034050060)) (.fork (leaf 0xe21bc28831) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8569236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023fc788c1)) (.fork (leaf 0x1a626c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xe3dc024e)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd159b244)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xf95eb3d4)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 20 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1722dc4c897)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3043085109211421841802) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xd85a9248)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x13683c))) (.fork (.fork (leaf 0x18210418821) (leaf 0xc057923a)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7f07e)) (.fork (leaf 0x16e25c49817) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xecdd2254)) (leaf 0x1ba3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1c237c50861)) (.fork (leaf 0xe21bc3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb55632c4)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x15e23c4380f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xe0dba24c)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1da3945686d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744a88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xf75e73cc)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 4 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 1 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 20 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfa1c43686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x19226444887) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdc5b1360)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x11d633270))) (.fork (.fork (leaf 0x105145) (leaf 0xc6d8630a)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1b62744d81b) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf1ddc3b6)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ca38c51863)) (.fork (leaf 0x1e21c428831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xbad6e238)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x42004)) (.fork (leaf 0x16a25449885) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023c474871)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x123896)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xc21742884d)) (.fork (leaf 0x1822844e899) (leaf 0x152874))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xfbdf025c)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 6 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 3 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23646a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd45a1340)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfa1e43a855) (leaf 0x13583a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbbd70238)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5a034)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe7dc8250)) (leaf 0x3a0680c918c31044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb0559232)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x11e23445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdd5b324a)) (leaf 0x2023045c841)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19212423845) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12223c0880f)) (.fork (leaf 0x17626c4581b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf35df258)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 10 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 0 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 100] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 19 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21c434849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x202384608a1)) (.fork (leaf 0x15a29451825) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x14a25444885) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xd8daa352)) (leaf 0x1fe3045f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ee1e43b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11e80c)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1b22644b895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c237450861)) (.fork (leaf 0xfe1c43782f) (leaf 0x10c611420))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb6d662ca)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x340580a012223044010) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12789e)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23bc7586f)) (.fork (leaf 0x104a07) (leaf 0x124641274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xcf597242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c228430821)) (.fork (leaf 0x1422744681d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xf85e925a)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 11 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 1 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f236464859)) (.fork (leaf 0xf21c434867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x19a31446885)) (.fork (leaf 0x1c62ac538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xc214424811) (leaf 0xd65a5348)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ea1f43a835) (leaf 0x114621440))) (.fork (.fork (leaf 0x10413f) (leaf 0x11d88a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x70060)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xeadce252)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1da1f43684d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11a884)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3ec778df)) (.fork (leaf 0x19a2b446885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcbd90240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1322540c815)) (.fork (leaf 0x13a26c4a88d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf5de4258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(filled h 47 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1c23746689d)) (.fork (leaf 0xf61bc35863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c2364688c9)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x11e22443883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdb5af24a)) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1f21e43b875) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc458123c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x11221404805)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21b434851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb956b2d4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023e4788c1)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1288a0)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x114a27)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd259d244)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xa213424845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xfa5ed25c)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 5 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23846c899)) (.fork (leaf 0xde19c31827) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c35863)) (.fork (leaf 0x1c230450891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd55a3344)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da394718a5)) (.fork (leaf 0xf21d42a835) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbcd722e2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x43)) (.fork (leaf 0x1aa2744a885) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xe8dca252)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfa1c43682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb255d2b8)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a24446885) (leaf 0x13f84e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xde5b524c)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc9d8c240)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x3205c0a813)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xf45e13c0)) (leaf 0x1c234464891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 16 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 13 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 19 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21c434849) (leaf 0x104e02262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23dc74879)) (.fork (leaf 0x3105209411021441004) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd9dac356)) (leaf 0x1121bf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xc2d7e23c)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1201c02803)) (.fork (leaf 0x1422644a819) (leaf 0x148860))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12b8a6)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xe21bc36831) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023fc788e1)) (.fork (leaf 0x1a62cc4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1fe3c4778af)) (.fork (leaf 0xfa1d43685d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd0d9a244)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe21b41882d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xf95eb25a)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 11 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xe21a432829) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1660dc19813) (leaf 0x1722d44c895)) (.fork (leaf 0x1c62ac51883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x12621441803) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xd7da834e)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1de39c718c7)) (.fork (leaf 0xfe1e43b837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xbfd7823a)) (leaf 0x1111b3))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x7e07c)) (.fork (leaf 0x16e2644b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xec5d1254)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1c237c688a1)) (.fork (leaf 0xfe1c437867) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4d622c2)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x15e23c4580f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe05b9370)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x14226410819)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xf75e725a)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 89] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 11 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 4 4 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 2 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 1 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1121dd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e4788e9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023e46c879)) (.fork (leaf 0x19222443885) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdc5b124a)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1101e9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x138840))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xc6585308)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xb21240c809)) (.fork (leaf 0x1762744d81b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf1ddc256)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1d639471863)) (.fork (leaf 0x1e21c436831) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11c888)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x114201)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe65c5250)) (leaf 0x1b234464849)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b468871)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123816)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c23045089f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfb5ef3dc)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 6 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(bitC h 63 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c236464899)) (.fork (leaf 0xee1bc33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c230450899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23d45a875)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ea1f43c875) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbc571238)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x129822)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fe3846f85f)) (.fork (leaf 0xe21b43284d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb155b2b4)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x19623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12681c)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x120890)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x15e23c1780f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xf3de03be)) (leaf 0x1e2384688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e438869) (leaf 0x131832))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x16a2b452885) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3105209411822042804) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd95ab354)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xc1d7c23c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1422644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xeedd63aa)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1c234450861)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11b886)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xc216424819) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1e23bc7386f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x124e42482))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122894)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x620b414825)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xf8dea25a)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 11 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 5 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21a433829) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629c51883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x14621c42883) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xd75a7248)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1e43b867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbed7623a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf3)) (.fork (leaf 0x16e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a824)) (leaf 0x19a32c4584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb4561234)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x140850))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xdfdb836e)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1f61f43d83b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x121892)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x13225c0c817)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x12d8aa)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 4 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac3182b) (leaf 0x106605408))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c2374688cd)) (.fork (leaf 0x16e29c51827) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023e474879)) (.fork (leaf 0x18e23c44887) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xdbdb024a)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1f23a464869)) (.fork (leaf 0x1f21e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc4d82302)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x9a11406805)) (.fork (leaf 0x13a26c4981b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xf15db256)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xe21b428831) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xba56d2d8)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023c4708c1)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe5dc4250)) (leaf 0x1d2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e23b474871)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x128649276))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd2d9e244)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc216428849)) (.fork (leaf 0x1822844f89d) (leaf 0x151872))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xfadee3da)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 2 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1c23644c859)) (.fork (leaf 0xee19c31827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13a25446885)) (.fork (leaf 0x1c62cc528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4346)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x64048)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x116a2b)) (.fork (leaf 0xfa1b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb355f2bc)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x110a1f)) (.fork (leaf 0x19a27446885) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdedb636a)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1a624c29813)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xf4de23c2)) (leaf 0x1e234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1b435863) (leaf 0x105603404))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023fc608bf)) (.fork (leaf 0x15a29442825) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12589a)) (leaf 0x1822fc5c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1e23a4728c9)) (.fork (leaf 0x10c177) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc3d8023c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3205404805)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1e21c437851) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb85692d0)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023fc708c1)) (.fork (leaf 0x1a62cc4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe45c124e)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd1d9c244)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12e82c)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 5 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 2 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1822e450899)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x112a23)) (.fork (leaf 0x113183) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x106151) (leaf 0xd85a9350)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21dc33837) (leaf 0x11662526c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc0d7a2f2)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xecdd23a2)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237468861)) (.fork (leaf 0x1de1c437867) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb5d642c6)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe0dba372)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3345686d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc21741081d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc216428821) (leaf 0xf7de825a)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 11 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(prev h 17 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 1 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1c237c6d85f)) (.fork (leaf 0xe21b43584d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x119802)) (.fork (leaf 0x1d62bc568ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x19224444885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdcdb224a)) (leaf 0x1822e458841)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11e22c0780b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf25dd3b8)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1d639c71863)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x11161b268))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xbb56f238)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x4e01c)) (.fork (leaf 0x13a2644a885) (leaf 0x144858))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe75c7250)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023c468871)) (.fork (leaf 0xfe1ec3785f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd3da0246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1822844e891) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xfbdf03de)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 18 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 3 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27545734fef9fd63fbc57a4feb9fd63f8456f4feb9fd6392c5674feb9fce3fac55f4ff19fc63fc27f3cfe31fce2ab27f1cfe31f6a2a627f1cfe31fd23f7c5418a8514f229ec5358a5714a226cc5294ff19fe23f9c7f58fef1fc2392c5a28e43164a2d0c5978b2d155a2afc5678adf15ea2c3c5778af115ca2b9c56e8acd157a2aac5518aa50242174c4bf4e439fde3f8c7da8fe71fd6392c7f08eff1c863f945798a83161a2a645938aad16122afc5778acf15bd3fbe7f78fe115c13fbe7f78e4b15a13fbe7f58fef15813fae7f38feb15613f9e7f38fb515353f9e7f18fe715113f8e7f48fe314d93fa65328fb314cd3f967f28b149fe33fc47f08e4b1fde3fac7da8fe716522cac58a8eff161a390c5798ae115a22b045588a9b150e3f9653c89bd14f5390e58a8ae513a62b9a77fcb1515f6275c57e4ff19fe23fac7f78fe11c963ed47f18b1116262bec57e8eff15362ac45608ad115c22bcc57a8ae515be2b3c55f8aad1532390c5368a8301a229e2721ca651c86299a77fcfe71fc62a1c5448a7b14da3bfc5334ff19fe23f847258fef1fd63ed47f38fe31fbe2bdc57c8ae515c22b445608aaf15622a8c54d8a87151229e4537802514a2295a7f5cfb51fd62a727daca911f6a2a4a7f8cfe11fe22b8a7f0cad51f7e2b5a7f8ce4b1fe22b4a725cac51f6e2b1a7f8cfef1fe22b0a7f7cfef1fd62acc55a8aa3153a2a447258a929fe33fc47f78ab69fe33fc47f08aa09fe33fc47f28a8e9fe33fc47f48a769fe33fc47f68a629fe338f471d8a4e9fdf3f847f58a9e9fc33f947f08a8c9fcb3fa47f28a749fd33fb47f48a609fdb38ec71c8a4c9fd73f847f38a8a9fc33f947f08a729fcb3fa47f28a5e9fd338e471b8a4a9fcf3f847f18a709fc33f947f08a5c9fcb38dc71a8a489fc73f847ef8a5a9fc338d47198a469fbf38cc7188a449fb73f6c6fd4fdd9bf23f6e4ca8df69f9f3f3c66e4fd99f9e336a7ebcfcf19b13f567e78cd69fa73f3c66a4fd199a63f3e4c58cd09f9b0024505800a9f970024504800a9f930024503800a9f8f001450280069f8b001450180069f87001450080069f8300244f2800a9f7f00144e780069f7b00044e480029f7700044e380029f7300044e280029f6f00044e180029f6b00044df80029f6700044dc80029f63265c4c689a89f5f26544c589a69f5b26344cb89a49f57262c4ca89a29f5323240054fa7918e002a7d2c8c500153e8e461800a9f4323040054f9f917e002a7cec8bd00153e6e451800a9f3322840054f97913e002a7cac89d00153e4e44d800a9f2322640054f8f912e002a7c6c89500153e2e449800a9f1322440054f87911a002a7c2c88b00153e0e444800a9f03221c0054f7f910a002a7bec88300153dee005888100113de6005887f00113dde005887d00113dd6005887b00113dce005887900113dc641480069edf209c0034f6d904a001a7b5c823000d3da641080069ecf207c0034f65903a001a7b1c81b000d3d8640c80069ebf205c0034f5d8fe2001a7adc7ef000d3d663f680069eaf1fac0034f558fd2001a7a9c7e7000d3d463f180069e9f1f840034f4d8fbe001a7a5c7dd000d3d2600387db00093d1e00387d900093d1600387d700093d0e00387d500093d0600387d300093cfe3dd80029e7b1ee40014f3b8f6e000a79cc7b500053cde33c80029e6b19dc0014f338c36002a798c61900153cbe30b800a9e5b18540054f2b8c26002a794c61100153c9e307800a9e4b18340054f238bea000a790c571000d3c7e2b780069e3b15b40034f1b8ad6001a78cc569000d3c5e2b380069e2b15940034f138ac2000a788c0030abe0002787c0030aba0002786c0030ab60002785c54900053c262a380029e0f15140014f058a86000a781c53900053c0629b80029dff14d40014efd8a66000a77dc43900113be621b80089def10d40044ef588660022779c43100113bc621780089ddf103c0044eed881a0022775c40b00113ba620480089dcf101c0044ee5880a0022771c40100113b861ff80089dbf0ff40044edd87f6002276dc00907f2002a76cc00907ee002a76bc00907ea002a76ac00907e6002a769c00907e2002a768c38500093b3e1c180049d9b0e040024ecb86fe0012764c37d00093b1e1bd80049d8b0de40024ec386ee0012760c34b00093afe1a480049d7b0d1c0024ebb868a001275cc34300093ade1a080049d6b0cfc0024eb3867a0012758c33b00093abe19b80049d5b0cd40024eab86660012754c33100093a9e19780049d4b0cb40024ea386560012750c0050652001a74fc005064e001a74ec005064a001a74dc0050646001a74cc0050642001a74bc2f900013a5617b80009d270bd40004e9185e60002747c1e700013a360f280009d17078c0004e8983c20002743c17300113a160b880089d0705bc0044e8182da002273fc16b001139f60b480089cf7059c0044e7982ca002273bc163001139d60a180009ce705040004e71827e0002737c13d000139b609d80009cd704e40004e69811e0012733c08d0009399604580049cc702240024e61810e001272fc0850009397604180049cb702040024e5980fe001272bc07d0009395603d80009ca7019c0004e5180ca0002727c0630001393603080009c97017c0004e4980ba0002723c05b0001391602c80009c8700ec0004e418072) (ReplayFast.packedGroup 6 0x266c265917aa30b204c8c1c373131d46063498687226d45fe12a8984a2fb25f44db9178a2f713dc4cd5179806225f28bbc97f106618042f5502d9322263c3ac902ca2db45b46bc516ba2d637228bad16d1af545ce8b68d7ca2e345ac6e5516f92fe20b42dc85eea2db35d47e28d76a2d737147e58dc6a2d32604222844d1f5e19b47e590df8c96437a8b3c9e9036d45964cd838b09e63b2c1f55163875e0e2c1f5516184f6261413d827704fe261c34386d8a1df43bc6c6515fa1de363a8aed0ef1b21456e6ce83bf1b3d45666f284651bcd455e38787150e2e26144ce849b04a945561ca8338a2a708ac4c15151a2a20e2c4cd5151933625a44ce844b229f132c278514d93360e2c26584f6a297266c4c1822d04c613ca8a4c96f133a112c26684f4a28f16dc8938f3f1f8a3eaa8a2cfc90805450e7688faaa283116c22a8faea27f112c88d513d8e2a1d3a89dc709130d44e62bd858f1f5944de12e8984a26b20dc4cd83a9132144ce7e18483067144c64c0866b0ce63e8486f512f93061214115512d884a06da875c99d0a1a43ac22d8faea25711242785129916e06da893c5bb0232261a892c9890bfa1d22891cfc5094e0ecc1a6512193d211fa88fc907223b13b44cd511b92d2266c4ce9119899a13c288bc99306120fa288ac9890c0225d43a45113932618044ba88330f8621aa888c99b08ee13c2887c5c51f5944364c0866b0ce63e8446d8fb0a2170b244c7510986c20d5c7d551078e1e1d3a882c367131d440e45a81b6a20341d449e8f8b115a3ec287fc35f06a63eaa87ec98912d243ee38d874ea1f326747588eb50a2143de279899aa1eb241c277899aa1e719bc4c050f19302193433750ef9b123f1c6c550ed883a100a875c50d1dea1442874c203130d439e4a18998a1cb423411386bea1c7210c7d64f3f905e20d47d64f37933a25944b18f371e7e2682870c9631339437e3218fb0a1bb1a1c36250db9016434286cd0010b0a160486bc12b21ab01bc4be50d3928228f449e50d1902220544c7831107c9433e34386c4a19b01b4034899e9d57266c75590cb890613b2864ce57217e3aac1f250c19f92235486050c79dd63eba862c54f0f51430e40087f91f5943063b0888ea17f390c1f28ebd1d863eaa85ec83d1f5942ee13a8283204142e6322864f1f6142de0fc8988a16b14bc4be50b3932620f44168870a1631f3418d8992a15f245c487898509522672856c4cd09e542ae1d583a710d642a63e18990a14f027c11550a5875213b2851c99307ca42861ce839912fe427e2ab8990a13b18a430f8fb0a137012c05280eca1330dac1ba909790da264a84ac99307360fa2849c60112fe01c404e812aa123133c4a6899ca11f06e40de8faea11b06143158980a1172034405880501da01544c750898a262672843cfcb1f5d42161ae83511f55420e1188982a10314444ce507f8b0a1afa83ec98902a61d2283dc15702b241e63a48988a0ef25cc4b8898902ae264a83ac999128628ec4a050738596263a838c9070926260a837c1f9131141b67178e3ea00f401c6aa506ba00e354a834d0071aa1419e8038d4ea00b401460b5065a00a3052831d005182541868028c10a0bf4014607505da00a30327f8cff1174d3fd67fa8b92a0b73fd45c850599fea2e3a82bcff5171941567fa8b8a9fdb3fb45b650539fda2daa828cfed16d1413e7f68b66a09b3fb45b24fef9fde2d6a825cfef16b13fae7f58b3ca0933fac59d4fe79fce2c1a823cfe71609400e8018aeaa08b400c5744fe19fc22b6a821cfe115b1392e7258acaa083392c5644fe39fc62aea7fecffd155140fe7fe8aa69f6b3ed454b503d9f6a2a527f4cfe914d540ee7f48a689fbf3f7c52c50399fbe295a81bce31148540d64cb8698a067263428e5031932a137a817c995095540b64c582baa0573d444158faca053264c435886d1ea228e47d65027846a260a812c97d005a26ac0175023932626741d985110a1e3ad423483eca0431d3c4c4501f806e25f280ec6872036126c4c2501b8d0e1a4c80cc25b1309405e1f28eb107d140564c782a5060a0b12809c98f0f8e1f444c89011854a0b12807cfc9089e123c201500d88b2117c7d7500b9306027c11850099a6e0b7c69c50079a963ef46a6500598123eec6054e4387ce264a7f7cfeb16823fbc7214fff818e03244c28fab0b3e3f0c7d64feb9fce3fac7ff4fef9fd63fbc5874fe7a0063f9c5764feb9fce3fac578500395ca2b9c800c0a312fe1634054897c9fff2c2c5908b231dfe2c127f3cfe71fc22b727f3cfe71c962b327f3cfe31fce2af27f1cffd1fc62aaa7fecaa3154a3fde7fb897f0aa215644be807513013fde039807912fa15544c04ff19fea3fc45ca4ff5970e3f045c44ff19fe23fbc7f58b8316e23fec7fa8b25161a2c3c57d8aef019e2b927facfed1fe23f8c7f38e4b1fd63f845c18ffb170a2db47fc8b59167e3fd45558abd1fee2b3456e8af09ff72dcc5b889db16293fe65b98b71168e27845a44ff79fc63f9c7258fe116e62dc459f8b41165a2cbc5908b0b1fea2aac55e8acd15ba2bb45728ae70236172c4bf4ff5965e2cb45b98b7115462a9408e85cd12fd3fc67f68ff116dd3fb65b08fb916c53fc67f88feb1fde2d745af8b4716923fb45778b0f1c862cfc7f9cb2d13ba2cba721ce4316493fb65a48b4715ca)) (q (ReplayFast.packedGroup 6 0x3ea47d0831b06120c444c792eb12fe0e740ac929506d649b41f5899125ea192c97989870f5e1d5c3ac897d226602749248ebd009603e297ac1f113014bce4bf8ff70aa646e4978c09d12f944ce1ca80a722654b664c3870f25b14bae184899125d6155c0f88980a5d73ea47d092eb06360c24188898f25da25f44cd92d706d649b4939913507d611dc2788ecb25df012c8ec8ebd23ed4bb64c8854f0eae1eba975c5fd03f22622974cfc71f594b9e346821713094b96702849d1c0d4b8e0fa8980a52b25fc4c8812f02623fdc4da9294a5c31b1c4c152df9c4e38a296ec49b09854b6e083811121094b66343913aa5af05843018988a5ab38148578e06a5a737f48388dfea48b1a1c92252d193320dac25e52cf84de261a966ce671f554aae04f92aaa59706640ca899ea5774aec4cc52c9930e0a0410b826ea1af1b0c3629001142a435a963c19b03523eba962d29d06d2476a960c98307624b0c05892c0a587260c11590270922081c7d552c1813249fc7d583b124d54afe04c81311cce08b295ec1f113014aee24284baa5732bec2cd8afca56f02cc19c529780ee4a5a95ac4270856266445b898ea56726d409752b193221eb451887aaa55f0e341cb8faaa55b0d9c955c05501d94aa6293897ca54f09dc13a8279133a2614486929ea54b26748f3929ea0e70b1c4d89072a5473ed47fe52a192fe01bc937529f92ca267294ec36507c9486e4c1820324354a6e4c1817f24a54a6666f876319c14a5e4c88ff700de4a563d792938eae25f2948c1e9133d4a3e1019026a51725fc924928aa51b25fc1ad927725173eac04c8130a51325fc4c39249026209ac13884d51cba3eaa943d28307160e5492b8fab250b0d3c721528387d20f941ad9256a4f749ec939528193360e7422584f0a4ff02640589256a127165c2cc8faca4db49b44cd527193d6077a937c0ad237149de1a7835b249149b60f8926d12fe260432589871f523e84431886724ee49cc1cc89e324de1124938909312fa19ac31786271306027c098902704c613c2937c68124dd49f60fb8980a4ef49dc0f88980a4f7264450987b2a4f319540df8986a4ef3fdc4f1864b0cce197c850898724da25fc8dc812f139a043493b89910aa602744be5277a002278c42e88691f463e9c1849271013e43fc8db898307de3aec1d98ebd133a258439792330e36477c3635275933a24344b3526d8c0226244f1885d10d23e8c7d389810c96261c936829f131149ce3d68990a4e307e44c4526f83f62622936c27704f249ae4b0899ca4d346e4056897ca4cf25fc04c9265820e04c2915c993133613c428183e8a46748cc915526393360e2c27652618bfa25fa92fc99312ee49763e4886aa4b7264417689b705e1496638a871b130e080c4c2509f88961124226909f0cd5495e1d783b31f5549564c286db143a1b4a929c2331305494691390ff249f47dc06280eea49b260c04a9082a497054c303922f02614926082810d1f55491e3e288a9120149164c2870f0dbe1b6a921c98704d6399c13752418346065c7d7523f8cde19ac7d1909ca47b13c44cd51f7a3b203b44e591f6a477266436f9203130a48e624d84bca46f260c1018232a46b1e2c3c989a0a4670a0c38b8986a46317f430391b9245f0e744c9522d84fe0a344c4922b8e3a2612914c0770255489e05c9225812603da911c04b213603b44c190010d81488602180b701e1487e1c483af07d9487608a91271f553d4e4c9886f1ea621aa90dc17f204d4866391871b130a065c1099136a42f06740d0899ea42b1c543a65213930a475c12d80c3033a267a908c57d0d221b02907c97f025a2744097520d92fa14c45068528a417012c04980f0a3cf479c48d8984a41325fc038812ca40f261410b825aa40b0ba44c852038dd60dac4cc52018be625fa8ffc5fd0c0e25fc4c9806f073a04aa8fec3631f5547ee4cc80c501723eac2418363098143b624082ad21d947e604991f7814e3eaa8fad1f509ba26728fac94d1336135c4c351f3890612ea8f8c60123df0fac4c951ed86d6264a8f5d1e7093647a64a28998a3cf42bc2518998a3cb04d44bf51e3890613028f0c60112fd477e4c291d70d26085c4c351dd9332204c8dd51db927a26628ccd1ad233242228ecc0ef135e03ca8ebc2591309475638d8715130a261c10b8258a3a712f44cc51d18d0e1a348e7c26d130d432e865899aa39b264415982e8a3973fdc038918f132147261d5839d074e264c43587c71321471e4ce8969121a1c6c4b251c5873a13b2838c48720e226628e1c99105d627f417751c18ffa1fcc7d651bf92fe17c450785eea37b3bcc7d751bb933222cc49e51b9825625fa8dbc0a101223eaa8dac6250d1e1b228d9cf7b1ee611948d2899ca3630b144c751af92fe17c450b85f2a35b23944708fb0a357264c435886d106221047d651a9890a121c35f51a784ae26128d2c8ed11de3ec28d1c98912ee468633f8748a29345244cd512d8c5644b28cfc99b090a13d28cec97d0a9e1d5c293519b89ea27fc279519991ce238c7d85197930a0a348bf51958c961c2a751c99d13361c3c38e8987099a43e48bd8ea31f55461e4cd8449071e461a8c9c27f04ee44ec3438986a323461487f91092226263a8c7c98111b219fc335518d82f606348a0518b93022344325866ca313089c48386bea30f) (ReplayFast.packedGroup 6 0x25fc082809902593fee33589809fdb260432186709f6b0fac4c94ffd92fe499c0988ff982223eaa7f2cfe516393fc67f88ff59fea3fe47f390031fc2392c7f18ffd1f6a3fa453f8a791fda2dfc5b8904701aa2bea7fccff91fd63fb45bf8ffb16393fe67f68b8120a62dfc7fc8b549fcb3f9477f9047163d3f967f28fe914fe3ed47fe8fe31c963f848018eff16013fa67f48fdf206e290451f903914a226b45294fed9fda3fbc8248b2f165a412c5a389dd16914c460ff8c18a61f4c3c4c39311131232b413c8caaa61f4c3c4ce8cad0e4a32aa988ccad246632aa987ccad245a32aa986cd6b1f8635b2985c99b261625fc6c983ab1b294c2e6ca91351b254c266de8fc91b7d49be6e792b51b994c0e6ea8fcd1bad4b9697289871336385c8488e14a5cb385c8fa8e14a5a74b4c4cd52d59c0a381c96a91e7a3ce267296ad2d525ca266295bc203046149c61158982a54f4504844527da0e213b294ac97f025e04ac4e683e507d2405c75492eb9d9a3eaa97dd2fb07be0f5c188898f06120c6c7d08fa903e22604325898725d625fc94a810d03e2260418d83090622263c97d83d707be192c4c392eb12fe3ea47d09295020a43fa96bc18722514bae23b81f11302192c4c392fb07be0f5c975899906120c6c7d08fa31f523e9c4cd92d709e21354266927d13124a9c14f527d933a49f4397890b253d4b5e1848fa91f420c6c0f88981133611dc325898725d62664188898f25f6204c1eb92d709e2439c26a84cd133a242c93e5297806626d4018527d9322155c9398f3f1f7e43fa983d0af121a420293dc1a7033e267a899ccdf0eb2338285bd2eb13320c444c792fb102611e496b91baa60b33cc67a87730ed2268297fc0352603004c936c00d133d4b5e83892fb07ae13b2976c0bd0186267a97dd2bd1f523e8418d83090622263c97d92ed12fa4b5c9369301130549b693692fb25ae3e84184899113363ea418d855724e60e7c1f58311131e4bb44be92ff20e24c149758999216e44cc980d3010bfa426a899c64b130e19444cd86bf0d86196c97393010bfa44cc4c290bb22ca13547668266a26720bc4cc868b1e7e430c48a90e6a5f70c444c7830906363e847d492fb226625f4188898f061226447d4831b1f424bac4cc897f02b249ec97f8983120e3e9c4cd839d25e61ebc94a864b130e041431f8f751ef242e493683eb1ce60c0c7d19301260e42dc4c291c7099a0efc92b8eaf025649f402580eca4fb05644cc90db0c0a17e449e90e70eee42bc48687bd13423ecc8668463050a4222983d2eb13323e9c7d0927b1306266c325898712fe056418492ff120e0e749808fa906360c444c79295020a194493683eb1f464c1c37191c7099a0a0492b826f259212341098243048a1b0c8a091d90b52422493ac90d21cd4c1e7d48fa106360c24188898f12fe4bac4cc927b1306266c1ce8159252a192c4c3810924da0fac73992ff120e0c6418193071d5e42dc90b804b22ce03b42d590e4a60f3ea47d0831b06120c444c7897f1f4e4bac4cc927b1306266c1ce8159252a192c4c38109020a49b41f58ecd25fe241c7d192571f5626741db8ebd24d60a0c8ec8ebb1d7239cc4c1899906320c0c7e68f7921b61bb486992b5242e4bf4109826309e2111423484111f5d49ee4bf815925fe4bac4cc8311131e0c2418d926d1f423e8c7d48fa724f6266c98383a1252a124493c83eb1d9a495c7d5897d076e3af475d92a124d649d44c089850c96261c101828323ad4bfe97589990622263c1848991063649b47d08fa31f523e9c97f898324fa49ec94b897f02b20e841f592951d9a49e44be80ad254204ac4c08ff70c961ebc4c3875924e21d4c95b898524ae3eac1db9274a4e3260c0568203046149e64c789911f423ea43ab91330f5e26047fb927902fe49c294bd2ff13064a5c93dc30913220c6c7d08fa924e649ec4cd8ff712fa4c0c2ab90a112fe05649375297933644d423b84eca4fb4bfc4c18311131e0c6c93e9307133644d423b84eca60f3e847d4897f02b20e8404c9307130e192c4c0929702554c1e7508e9f1d364a2a93ec30913220c6c7d08fa924e649ec4cd8ff712fa026c9818557214225fc0ac812aa607260493c844b0322077a97fd2ff26054b8e04980a724ad4596025924ea607261c32581f113014bfe7d48fa106360c24188898f25fe4bb44be89912606459489a92730aae260493c818124e145968b292fea6073ea47d0831b06124bfc4cd8ff724e60e7c8b252ffa5d6266497f899b12fe0e7423b911ea5ff266c97f9303130e192c4c0844b25c625fc1ce84eca5c74bac4cc8fa10c961954188898f06120c6c7d492ed12fa4b8c4c486eb24f94c162ee85df24e549f64c4898124fa49c43a7818503221bc43625303a5fe4bac4cc8fa113360c444c7830913220c6c7d4930325da25f498291659f523e8418d83090622263c976897d1f4e4bac4cc899b24da3e8c8b29300a60b44d493985570bba26049719279131249c4375818503221afa981c97f073a11dc27651658bfa012c96b84f322ca13348e3924f13094bfe4cd83091f520c6c7d08ff724e60e7c97f50b78dd642da980c1f913114bfe23b84eca5fb261475e8ebb04a54bee0f88980a5d74bac4cd52f98db2261297bc9870b821a4489d513393221d5c2a987aea5eb3eac75d84c6a5d7))) (q (q (ReplayFast.packedGroup 6 0x410482a536fa0822de2829cb5720a54b4e5aa9052a0a32d4c828504f96a241429b3d367209d41365a6904ea08341048265367969e41068208b309fcb410459a4fe79fce3f92823d0471fc941068208b16a5ab2c6c820d04115fd4a8e8208b029fd33fa495153a5a74a4a8a836ce2d20d940ee51f903aa6cb290481d4fdb9fb64d927eecfdd25a93f6e7ed93669fbb3f749695373a6e64dba984d30926054dce9b99370a6134c249375373a6e645c2984d30922d54dce6dd9372a61336e49845379a6f24dd29bdd37b26ed4c36986930aa6f34de48ae537ba6f6457a986d30d21dd4de69bc8d86a6f74dec6c2530da61a360a9bcd37922e54dee9bd9174a61b4c348b653799ad24de29bdcd6726f54c366b2930c9fa332f47e85381a7024daa9c1d38326f94e169c2937ea72f4e5c9c95399a7324c3a9c8d391190e4e529cdcc5f27354016802936ca0cb41949c65063a0c64e3a830d0612741417e82f93a2a6234c445f9905ca0ab2dd482a504d969641327f1cfe32005410682090449fc73f8c7f05041a082410a7f1cfe31c9541068208ab9207e29f481e503ba07640dc52a547786d251d699e898ea8e741c44cd54719c5638b483652c1876e4b0286bd0d713054cd699a897ea51b0d3c9464ea38e363a8a8b4c43d22d14d4611e9350a52b4a544c953578c5a4d5a8ffc60923fd48c63049230a497492c4bf523b8dd648ea91fd23f13014a0e9418992a35742cc8d55101a2022662855c39d215542fe85f8992a1a343444c9546f8aae4bca934c55724d14d1e2c09346a56f4adc4c15211a422260a876cfc921d947168e2899aa39701bc8e55215a42a262290fd21f1325475691991d4a8db441c4c451559f864552867d0cf130543268648992a0271f24809546ba002164aa34d2b511714a5e94b897ca8cf12ec4cc54658462260aa31c74f131145f68be901ea2c7458c4c954619f8e0e1aa2fcfb3007951767e6843aa8b709ac4c354599f8205d2a2bc267130d51561298984a8a714344ce54518e1a261aa27c74d13113eee7dd867aa89b19c44c0544b8cda2602a24c66f1301511e3a88988a88b1d2c4c454438e0a261aa20c707130d50fe1778990a87b077c4c0543b858e263aa1cc4bb133150de4af899ca86b17c44bf5433805e25f2a18c6d5130950be49f8998a85b251c4cc542b8e16261aa14c6dd1309509e36d8984a84b1b5c4c254238d8a260aa10c6c31305507e2f6897ea83b21cc4c9541b90de264aa0cc8751325505e4388992a05f42bc8174fbd9f7a1ef2a0ac7b11321504e7e688caa8233f0430e540f9f7e15ca7ffc0bb1ffd50367e588a4a8171e044c74fb99f720512a04c50f1339501e1348986a80b14544ce54038f5e2642a00c787131d4ffe7e4888ea7fb14a44be53fb845e260a9fcc4c513314fde25f8998a7eb130c4cc50d3a1a626629f9c94113314fc614f8988a7df0fb44c953ed89ea266a9f5c67313014fa62f7897ea7cf17ac4bf53e58a6225f29f1c52d12f9405e80b8992a7c304bc4bf53df8d82260a9eec6bf13054f6e098897ea7b304cc4bf53d785da26429eac3e513254f4e7e18338a7a304b44bf53cf90d6264a9e6c03512f94f2e016897c9f6f3edc2b153c98f0a263a9e3c77f131d4f163c1898ea7871df44c753c184121a5c4c24f2d930e3cac796870aa77f25fc1d3920ea77b266448188ad23d14eee05d809501e54ee63d48990a1231f2448051f5a3ea42444c353b7817203147d553b59f861f92808c98f06de0c1c0269010a7674b9c10186c0a7633b0c764925aa75f26648f3c49b268142be85791e6a75b3f2c20a84a508214eae4c9839927530c241f253a78c96234433a4fe99fd22a029d2cfe914fd4c469888c1aa7474c4460e53a1a622307a9cfcc7518f14e7663a8c7aa73731d463b5399993a32829cbcc9d19454e5664e8c9ea61f4c3c6585393a61e32ca9c8d30f195d4c369868d6ea6174c2c6cb5309a6123702937d26f1ba14c0e9818dd8a5a74b4c70052d5a5aa3822972d2e51c314e3e9888c20a71b4c44611538b98ea31f29c4cc7518fd4e1e63a8c80a70b32746525383993a329a9c0cc9d19514dfe9878cb4a6fb4c3c65b537ba61a35c29bcd30d1ae54dde9858d98a6eb4c2c6cd5373a612370a9b8d26f1ba54dbe9818ddaa6db4c44612536ba61e32e29b4d2e51c353fd67fa8ba4a6cf4b4c7015365a5aa382a7f8cff1177d4d8e32886471f614d860bc81891f5d4d7e18483eea6bb3b0475a80f2a15f12748578998a6b7266c266844b09e94d664cd83a5099a13ca9abc75d11ae223a9aac5190a2e26829a9c05500ae1df29a8c987018a091c9a7d24904d94d36838848512794d2e4bf8391021a04c29a4c983045644bc838893ca68f40042c480ed268b012c4be5343930602c484153418982266299fc6310c4a3ec299ec80906da264a99dc09d01d93c5e4c186c51e2e1afa934c97f1fee154c93453399f2a3ec299bc0ab1f554cd64c9886f266717ac2f78f6b22714cc67958fb0a65f44344c8532d933a4cae2668986a6533c5c89d4f1b9e323c6c89d5327813e03b2992d12f1cf2420a991cff71ff54c8604c8faaa63f1a1c363531d854a264298dc5b50b723eb298cc52b12f94c5e13e872713094c561f48992a6270b34168899ea097132c2884fef9332109425d503993061b1c51486c09fbf) (ReplayFast.packedGroup 6 0x13244cc8ff713260e740fc81eb28da261492094f1062211dc4c7911f29d6439c8ed90f31f1653ce3258fb0a9e326043138071132201b47fb908d13264f5498a83b909fe0ef48669121007e237c87990f10c9642747e58faf29da4a5ca2c8ea51cce495aa77c97d0c4e07c44c04f61930e47d4a678f60a21f21247d654e983e2260434094e8a9b33f4c6768ceb29b153a62fe897f03e22604313897d0c0e264c1ce8609136a4f84a7486090bfa25fc76894bf0c0e264c1ce8097210a47bc75d80af2976267450f8425221e25a48e9510f933a4eb40fc9020a9d326642fe86070c1207c44c0862712fa25fc04b80af136a264c1ce93e11da252fc0569001211a287c94a94e9133a25a49d681f920414eb6a6694cf0e2a26144c392412176098c97e91ef1d6a3adca2a54e993260c641818fc523ea1324266925729c2261c75a8eb31d6e53a497b93ad284244ec482910ea75b1a1c34989852482515414485011ce24eb47d794ed28b239444cf803f28bd53b6726800f133d53a626689870e2a53a2a75c999089a234488f909d1156476aa74c4cd130e1324a67922d130a514c920846928aa447c3499420a9c353844c954e7932625fc1ce8311252953967658faaa4e73d7c93954e39a461e4469054d79a0a3404a4294d6a9c3495c8f754df8f1e3eb2a6ec90923d1536e0378077132225f4466933ea9b3341467f94d79a3234546978d2b29ab4e84a69d38f1abe3574a4490431b62400aa68c4a123a5533e387871b2659504e7c8942ea46b48d4a0954cd8992134ca65c99d0e2a261aa64c71f0e224cb27b0c68728554a764c9831125393d2e9dc94031e963d847d654c7809e25f2a62c7c52785530e26594baa98313344ce54bf812e02bc7d554bd89424d02a5dc99324ae52e684291eea96f263c29d93c91e064c629fbc35927ed52d6a0a8f9f277140a684b8f59205152ce1b8880d133152c618b898ea95f343c69454ad9a1e34929cecce519ed41068208cfc9fa3339467e516da2da3f429c8d3911fa145768ae939ca957311c9ce539b988e4e6a988d311185945c68b88c32a6e34dc45ed4fe3978a2f6aa4ad37117c14c0e5e28be0a2bf2e745d75055973a2ed29b3d36720a941368269054a6db4db4820d04127274e4c8b6d16d22be45768ae930ba61645c68b8926fa4de4dc682b9370a5e7155c97950d7a1ae25fa82bd05726054cd67a99334a2d3112c8b45057a0ae4dbe9b3936ea6af22bc9ab524b8bfa492a868c80b21a14d9e7f293669fd33fa4a4a53a5a74a3f8aa47d3a5291d3f9e9d28fe6a9534e94a4a536da74a4db2820d3a520814e4e9d29392a2db4e948b6515fa74a457a8aed3a522b94c2e9d2930aa2e34e948b8526fa74a49ba9b8d3a526e14c0e9d29302a0af4e9482b536fa74a4dba9b3d3a526cd4a8e9d292a2a5ab4e9496a4fe5a74a3f92a49d3a5292552469d29490a94f213c2e454a5909e1482a51c8f30cb15286479851ea93f247c34d549d923e1652a4dc94f0c69526614b84aea92f12b415e4feb89c613827f3cfe71fd552567f38b36a08f411c7f554939fce524aa48d0472921523e823948ea5474a8c59952d5a5aa2cca7f1cfe31665524e9518b38a9234b5459c548f9fc62ce27f2cfe31fc94da69b48e22a91b4da47104fdb9bda3f6aa45cdeb1fb541166f690449c9737ac8225373a6e6378a801d0031bc54de69bc8e4aa0bb41747255489a6f2369aa43d05d1b4d401e69a9006a74734d49d154859a664e8aa41cd091a3952066838d1ca8ff342468f5395a72a33c27e7cfcf19dd4e069ca8ceea70f4e1c9c0537fa70e4dfa8bad17526fd51f661f8c56a8f730f462b5479987e3162969cc3d18b140165f59004a0a72fb4802537797da4dda7f8cff117a5412682490529fd73fac9695037a0924b4a951d2a316313f8e7f18b18a5ab3f8c96a503d9c4a38a281dca51207540fe529903aa6cb29449b24fe194a64d92984d3091bc14dee9bd8fe09c974dec6d45043a6f6368a986d30d1b413f869868da49fc73f8c5804fe79fc63f9a951cfe325454da67099368a5cb38449724fdb9bea3f6a822cdf31fb53f766f88fdca6e736dc9b950039b6a4dca9bccd6326f141766b09378a00f352480353a39a8e401a835cd4520d54e866a1906aa0d33504834538f9a7e41a2833cd3d20cd4e3669d9066a6db4db467c5041a082339a9b6d04119c53f3e6678fcea72b33347e74fd999963f62987ccc91fb13f5e6638fd69fa733147eb4fd599863f529c9d3931fa53f4665f8fd2a08341047e85393a08233029c0cc9b27014dfe64c9380a707325c9c1537d992a4e0a9c2cc9327094dae6489384a72f323c9cb5399991a4e5a8b6d16d27314e466449398a08341049c8516da082322a9c3cc73270d45d66389386a71331bc9c4517398da4e229c5cc6b271543be634938aa73b319c9ce539f98ca4e728afd15f273d4e6e630939ea08341049cd515f98c641068208c44a2bb3124820d04118554c2e8208c2ea00b30148025377980e4012832cc0320c94dd66009064a0c72ffc831516b97fa418a830cbfb20c1417e5fc9060a2e345c482f531197ea417a820d041262145c65fb9041a0822f62937cbdd208341045e15371978e41068208baca6072ec4820d0411735415e8208b9ea0b72df482d505996f641629b7d36f20ad41565bb9056a083)) (q (ReplayFast.packedGroup 6 0x3ece9189005a00202b49ee54eb930a3fdc03893eb1322443488e8f312846123ca6ad241203145c64bf90d925424f729d9c98512fe16149ee86c92766481c9208189091e027c11b530b93260c4494693d4a8fb154c8c7510f9096443a81bcec1226d4dbe0bf82369fd3415c7f4904f20b22e849b7905517924c0c82f903720b62e8c5db8bcf1fea3fc45de8bd120a62f9c9ba947d26162f8c8b58c3b186e45c46298c4f18964dfc9c4938b29564e049be936b273252049878fd31faa33b46758ce91a0633fc67d8d191a2a34449d18d311a5a5352a1ec98127c209944f3943ca8f30ad48a254e9a3de3aec9fc54f58c0e264c2fe897f073a53d4a748481088a4472944c35b1f5549de4c99277251142364c991ef13ee4c52944c31127a94ace30389930bfa25fc1ce86092566492aa7ad4f50d0a26644b994e91f92181c4c985fd12fe0e7450f8609088a436c0f8847d03f2447c87391db13024f5480b9295204246ec7c588f70c3e3fdca67898f1f6243cc4c2835b26c6192c9448283130d53d6a7a8ed10c12181c4c985fd12fe0e744cc90db1b0241b4a748445223e377420d8def1c1a3f245e0908d172e3fd47f88b711b5a2d243028a1f0bf247d40f881ff03fa07e40f5898117de32ec313861f12fa51e4181830906220c6c23689911a6e263c6858d591bca44cca758ff70cd249a432f923118822f5c8008e59015e52fc80294211f8a3ecc4c38c8329f21a4c348898518ba309ca3d917527023fac4ce92df22b6538492b84a71d663adca298cf315f639c49169481208e510482d85c502162e8c70e8fad242e2ef4a468753276a2ea45e88e4b0f3a2edc5f38d23179a4dd4a428be3187245ac6298c3522e6313c9be90ef261e4daca6c4feb8e2a3faa7d9c99923ea133408480fd223626744cf90e720423ecc4848955299248d47d854eb8c0e264c188898f0612264418d89810bfa25fc1ce8999223e182486d8605143e17e48fa94eb130e53ec84e88ab23b64fcc39b89111f223e5c97b93c7280214f43a98fad0b8a510433086490c7a26843c492731f7953ae188898f061226444c0861f1332447c266911b133a439ca75890921e64bec7d8547983e22604313897d03f207f40ff899912fe4c5494a847f1ce613fc7fb8e4700e23a5c4ce899128f225a487e8987130a098c130921729fd53d630389930bfa25fc1ce860924964f844da897d0c4e07c44c054e98c0e264c2fe897f073a287c30494e927b646e47fb94f529e240c4313897d23fe01c44c888d90cfe264c768908d073a47d423e81f927aa405c85b835d210a4b6c9248e671cca4b644c3898529f643c4920909d28b2421aa4bd497063d42de26494cd133a25b481054f18c0e18242fe897f13260e74a7493db29ea46e4a7890310c4e25f48ff860713260c244c886090bfa25fc1ce831906064f6c76894b92372391c7fb81ff03d642dc4cf8987007e53ec84e912d1c8e47d4a099217099253344c29255133952e64c98e7301f652e292ac98725b21a1c31d89190202485c92a54139c8e53bc920810125b2261285bc1eb0c4e25f44c983190606391c26980fd133e53bc01f912ca75b1324a66899d1fd725a4810503183e22602a78c42513263b441ce91f503e24f5498a901713020d7484292db1ce6189c9248e671cbe4b644be8987130a53f492081ff03f207ac89b915729e240c41488feb052553f621e8ef508fd53d630485fd0c0e264c4bf839d29d246e47fb93db143e2664a7a897329fa189c33f897d23fe01c44c888d921e64eb49ea8311216e263c84e88b31022504c92353ad933251dc9d688d921e653ec7d1898724ee263c45987c512014eb630f8999220211ec88f54c5931e20444c7875711661504a62527ba59649ec7d75455a482399c72f9454a9fb07c44c054f583fe53d2a77c06d25963ebc0d3819f219953d63048607132617f44bf839d1332436ca74906d27b646e47238ff71692181450f85f929ea25a4a77903d29fa189c4be91ff00e201b44c88d37275951e64cc89690e2a53ec84e8909285e3e2494f53ad97de264c1ce908d29fa18a430f899912d236046f78e0d17822e5c7fa8ff116e236b40fc81eb1976408487e94c9299a1c549d6898518ba261c642924924820a0c131826501fa043c5d48c2717aa2cbc5dd9005206e2f4482d8be717464dd45db8c39179a51e45f1917522d630d462a917326fa4c3c9ca94ff09ca11ac46f84771c3a08dc6f28ddf21e6355c9ea9315291a310493b8ea51c96313c4c78d0b19be43bc676936b29063f4c6758d051a324e8c85c9501921222aca1750b99f6242e47d493051a4633fc6978d15274234ac6af938f1aba4de48018db12086367c42683bb13423ecc4cf54ff9332447c87390af203153f60f88980a9eb182430389930bfa25fc1ce899921b653a48dc8ff727b6287c4ce84c9099a261ca7a862712fa47fc038899129f642747e58faf12fa01c44c8806d133a2664846899303d653c41888303063611dc236898f223e22ac9f990af1f2e4f1ca0080570eb245e4a7683bd1ce2514aa7dc8d10c9643caa7cc98713323d84325909d29ef22ac48993f2a9e301b47238993262a53c41dc83bd2596267c0d38faea9eb07c44c054ef8c12181c4c985fd12fe0e744cc90db29d246e49ed8a1f29de47fc4c086290c3e01c44c884cd130e) (q (ReplayFast.packedGroup 6 0x436c30285f923ea3fac18d8309132207c44c09269268641c4247927921a64d349ca93f3133a1cdc88d897d099202b479c8fcb122647fc7d74f399322261c96b89811e725124a158f851e4e3ec279cc991131e3c9433086490c7a3ec43aa93c32802500c29e8f3913414b5e4c088d10c96512293cc607132617f44bf839d0c1245c44c18feb061226440f8898124d2287c915898f24e647d493c87372236261c9599449285623447939030a5673c943259030a4f318242fe8607132625fc1ce9171130649cc50f922b1fd60c6c18481f113222604934927912fa263c9a1848f20e20c0c0c590db21ce42bc95953ad9cfe431a959c6090bfa181c4c9897f073a45c44c180ad23724acc50f81eb03f24eb481094cf130a490496b9027007e4964866899d1cde465a93cc9811322263c310903124f22344a2453438c0e264c2fe897f073a44727f5c607132645c44c185fd12fe0e7450f860927aa4c5480b91211d9613fc4ce896903f240847f59259130e4a2c7539342a457264c4bf839d211a3b2c0ff922aa497446c4c35273a4e6181c30489930bfa25fc1ce8999253a263c8b88983090a1094a7894e9257653ac92a908506123fdc768899124964acc4be85410eae53fa92ad1711306181c4c985fd12fe0e74304923127c202640589142a4e7181c4c99171130617f44bf839d0c12436c9398485253a263c92a844b089211344c0899124d21094a7894eb06364bd44c3918b2896190c8189413272b263c2a08fa38eae4f0a97ac99312fe0e744c1848529e2135484291ef25ea4f6c1319464a4ab181c4c985fd12fe0e7493991711306121488e541392fa02b40c39152a16f49a47fd54eb93264f5498a8ecb210949ce2fe897f22e2260c939897d015a53ac272818722a553ae2fe897f24e625f4304860713260e748b889832542260495990db143e1a04a755031915640c2a75c983030e25fc4c9839d015a46e403889911fee4a844c08ed11ff6236c88e9071091e48ac4c794eb0e8e446c9d6898722623f2c4558faf27e6244c8ffc9851ce3081481354eb80e226444c08ff71ff6447483888db21ce53648579131130e134c266826104c62674a7581f921f948ae4c9908d06224f54890922b1ce149ce939844b089211344c089910aa61a047fd503191623ec2944c993211a0c4476593d5202e4a22a78c98312fe02649ed8e6728c949ce0ff9272a9ff400405692a8a08f081492952738c12181c4c985fd12fe0e7486d9171130649cc18d8309062226444c78757208e15049e191b9115622c47fb94ff2236261c0f89130a9ff18242fe8607132625fc1ce8a1f22e2260c9398311131e0c244c8904723723fdc86d854106361d5c9e188b111564f6ca7f907121ce42bc0f893eb226244344c38f3309a61334130826327c6267448694eaa9ff260ca328263130e44c40bf9152a4e7182430389930bfa25fc1ce90db22e2260c50f912127aa4c5480b929509fe3b2c7fb899d12d248ac4c79501223a12449a6928b116207c484ad131130d48ae946898703f23faa823c7570a82400405692a90aa6411aa20d4cf20414bd605892f4a9d3264c1a894e8a2e345c4a208681130140164c78999115650bc7cb93c6a46b240c45892f38eaa4ffaa80d501133153d63df89a0a88307cc8b8d17113025104a7a8607132617f44bf839d0c121124226899125e63fea8b8c44b288151f64c29217234d46d620984191f5d510630385fd12fe264c1ce8a1f29ea510488e85ab23514ece6ce910f1b3d3ece6f391a51bc95106a20868103e62602a20c607132617f44bf839d1332447ca7a8a1f28823ecc50f8999288225cc30389930bfa25fc1ce911f29f2263c82393b3130e53d430491b528fa264418293d5252a51dc9628ff729b222b489851b5a766261c30389930bfa25fc1ce8999223e53d450f8585288246d43048973208e4e9ea7c898f1332264c4bf839d21b6539c8808ff700ee4e9c4c85441a08e181c4c985fd12fe0e744cc911f2766261ca7a8a1f0c12436ca20897d256645c491a898f200a46e47fb807127d63fec4c886430c9a44347e594d911561d1c4b493f3275a26748578f97122648ac9ee85a7278e1e84a05522b930a264c1ce911d091e089c1118faf2482469ca2c90191cde003c144922b0606433291ad44112fa4acc76885fd0c12287c303899312fe0e74a7a8999223e4ecc4c3917121b6411c8fa908d29ce0c447fb807127aa405c9f5899106b63eac321910d020e397c96c94d90e6e25a489d899d0a0613f48ef54d9a3b63e2c87354418c12181c4c985fd12fe0e744cc9047223e4ecc4c394f5143e16148da93dd0d924f0434389852882263c2a094d90e8e25a49d6899d223a4394114848f237249047fb923527d6193484a89910eae44349548fcb004251647d7509593260c2484a84ff224148d67fb85410b0a25fc8b8807725521d5c4c854d9943e266430389930bfa25fc1ce911f0b0a4f748da860921b6476c8738f8b11623ec432581f127d63fdc9188229223951064c3899913264234188912109fe26740fc8feaa08f07c44c04e7189fe26729d9d3b30d024ecc0f989809f6725f48e58fb2a9f3266440891baa767181c4c985fd12fe0e744cc911f099a267488d84d329ea287c30490db23b6439c7c590af121a261485d93b312fa4acc131917129d6) (ReplayFast.packedGroup 6 0x4d54a08551192fe3eb498d85792401543e079950b23ba263aa86c45d08ae3ebaa85c0f3137603daa84cf1f2869541e2de85b71f595416022899eaa07261c10581b9259d42e682f8c30a827337c1538ce0a9ff2f5c0df8bd49cdf3dac7d65005a85e3e5c4c790051462502a8ffc68103e62602903d01b240e261a79cc97f24924f6a86cd0d90b0225fa93cc71524b2261c1419018a6870a8c8a24feb9c8e042408b8e4d2402400480f4ea98caa194c7d8549b86120c3c8d550c19f02476aa3ec2a127a54a461ce91c91016264a839d073131d45c64c990bd22e150f64bf854d0afe4f9a84ac1f321b54a367b792b0a5eb263c2a6855712fa26440279014a52b26749169452a8d3477c8ea94eba45a267297ecbd726c62f52935c983130a13541019237204e123c2489241226e4064960ce571d823eaa86dc29d20f149564bf931b235d40a64c987c7205143562c0858521aa25fa945ca7900ae29ea950cc2725ce30a2a62cde7201a379295fcd231a424e9c3c689a0a2e345c44c9532d8e261c849965289975606945d452c5891a0aa48a250bd908242f295dc0cd01963eaa8d2cfc12349530e7738faea9e703648eb4feda89a3fb4a7954f1965e043c59653a79a461e5c6905273a3ae3bbc89b5171a82e28dc84b53958bfa25fc9ca917113061214939809f22a549ce9ca917113061214939817f03164e9a939d17113064e5424292730c0e264c2fe897f073a18244c0817f29e244bc05894c3133a25b493986850c0e18242fe897f13260e748b88983272a12144c094f102fe44bc05894c3133a4aec50f92c4a72b49cc8b889830c0e264c2fe897f073a287c304899912e64e54944867f03164afc838848f092253e44c7908d298a2674950928b11c249544be80ad23723fdc038899111b2512479290db22014a2e4ce898312fe0e748fa91c7130a4a2c960926aa517261476594cd0e2a49649208987251642ec97e52a1a9f2263c4cc8983132625fc950897d062253ac04c9468a98b260c4bf839d24ae49fc9ed8e67204d4afe8b88983272a062c9399289133225cc30389930bfa25fc1ce860923ea4afc8a980ad016225f4310862d298a26748d691c7130a48dc4c392530e2a4f0494f942b121253caa62c9991326495c84694c525294a26939899912e645c430389930bfa287c304928925ea41c4a7c8311131d4bd650f9273133225cc4c092f50d0a4b164c081ed20414a5688b8990a2973c9c792942aa4ab188431691aca513264c4bf839d13062604950897d133253aca78907125113ca679490b4a72b49cc4cc897322e2260c30389930bfa25fc1ce8a1f0c124e5433f9255229626449d3907129f2263c84683051d964f5494a9477258a4a347fb94d9115a42529d3d171130649cc3048607132617f44bf839d2296264433f93a71ff63fdc1849294a74f114c88e514ba4d2463a8cad241234d495693993950cfe26644b991711306181c4c985fd12fe0e7450f860924aa41c4a7c898f232a264493488d92296261c33a8643274d452e93985fd0c0e18244c9897f073a495450f899912e641c4a7c898f211a3b2c8b8930b13054e56939899912e645c44c18607132617f44bf839d143e18248fa898125424e542729071092253e44c7908d1d9646544c8928905fe0c4c8a58099044249fc7d5899d1d7a0ed475d943d00d64a448f4890d28f950f64c0943d130e1a140f6913ca297181c4c98a1f24e626644b9939520e253e44c785fd0c1245c44bf839d13062604950897d25120c4c17f919513224234765849102fe47d49ed91b91c8e39cc8a5899d25224d348f490c10b5e16a448693e5130a486c81392c3130e49649e083b7285649ac79991aca523267450f899912e653e44c7897d0c0a17e44569291130a24348e3907511d623a4a4d91aca29725fc1ce93db130626040bf92571cce409a944c99312fe0e74a7c898f06ce4f528cac99312fe01dc1829294a93716bc2d4935527c94a460bf92172206011c9485469a7b6260c0bf92a112fa2664a758e67204d4e564c08a1f133249cc4b992f50d0a07b481052558bfa25fc8b8898302fe027c8a954eb932625fc9ea9315202e4a547658fab00ee0d6ca628990a5eb17f43048607132625fc1ce917129e2260c0bf92732576454c4ce80b1099648b493f94e11f564c5475a846f28a54aee4c19259253553a6920917ea7cb25f498c8a1327c948ae48692f8a4e745c44c18607132617f44bf839d0c1247d4939922b1332121494e898f084a062ca7894e925764bd48a9925329d64954a3b9085130e4004056831b06123fdc26593c112fa26444ce8541272a1d5c92c8f7f279242d47c68f291f6251a445d949b232a18ca95fc983257e25fa915d27322e2260c2fe897f245612140c5809f22a548ae3048607132617f44bf839d24e645c44c191f524561394225898103164a24399865b013e260ca32914b130e4f04a1552898bfa181c3048a1f22e249cc4c9897f073a436c91584e508921134225898129e24a244c789830316264493494491d520c6c7f5898725664e544be80ad22a53fae792898312fe0e74266914b133a02b44b4950112fa4bec3168fb09d5317f43048607132625fc1ce917129e24f5498a90171d963eac7549152a297452c9ed522b83fe17f43038609143e45c44c1922b24e6062c4c9897f073a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c3e493d4ac13266ca6790f69fff264c1d791eea5174a2c7ff5607ac0e5824a6954d7ac0e5824a6b5489ac12581ca445573aae6582494596071fd14deeb04937aa6db55cc945936ca72755cc9459392a4df4a2cab9926ea0af55cc94590569fe33fc482953779fe24dda9d2d28b2749523e945948ea5474a2c95152d5a5164b527f2d28b1fc952469459490a92b4a2cab99494a0ab55cc82a5367a5164d9a7f3cfe720b552a694594a8a0bb582482e5041aae64a2c820515daae64a2c8ae5379ac124de29b9d60726e5457eab9915ea007581c8015309ac0e4c22a43d609290d410eb049042a61b58249865371a51655cc9b8516da51655cc8b6563baae62e82b1cd57317453fd67fa8bbca927524c4c156379322153caa7563586e251d2b19c99b087a53349f65631a00216248a9562fa79e3d4ca0d87ff1cdd58b6916899d0e361c544c290bb130d530e77a94c2ac57437c4c352ff92fa0bf417082e325fd58a6009899eac4f41c48fa90f6ac4b42f47d6894b21c1588e2c086e1284158864bf931b2869587e4c987c328395806b00899aac3b192431e89a0ac3701c41d391b8ab6b3fdc2a995b523715866857890d2111431e77c90c6a7ff236c9ff56179eae5002b0ad57512f9584e1578759131d584669187951a41583e2648fae9ecf3d9ca0a560da19e2612a6fd4df2561582e0bb81831f5d41263a993b49fe74e3483394adaaf652b2854c39d074e42a44c953c1841e4f044c34ff19fea2f047f84fe7a5163f9c5a48b471fe64122abdcd372af634e2b04cd7f2c12263c6c0960b2966264ab05cd7f28ee3602b04cd7f267a3602b03cddf2bea37727facff52ae755cc4be8b99031e2e5aab9d57313022e643178b96aae72e5c0c28b98a09352a48245413a82655cc4c756058c46187c8135343891e4d0a7a7cf511e9e4aa2b01c36f23a54ea64c9836b27515806242911cabff3b449db55fd93f24fd2af3c2072bcd57ee4cd91f5074e48f2ad7d08b2b5d4aee57d92bb15f957e64cd91f527d957de46d95f0abeb11344cd55f391a257c6af48990abdf337c1578ce0a69f4d3c4c35537930244c4a9b93eaabdb0c4418b93ce9c8f46e472393daabd70dbca1c55e993360e9c88e55e78172475aaf2c1c7130d578e924945aabc312e48ed55df81da03dc75b95dd9cc63eaa953d2a713394d0e0c484212685576e7f19310a92702b48a95491a9223bfca4955d99cbe475aaebc97d2bab0a949e555d3874a3eaaae8c79f0f324f8aae7c9930c0e4f3aae6c99328ee4ea2ae5d3a9132548be405922f21a14ea61cd93a8a38b266c24291c4ab93203c40394390846263aae3cb2f0b822cb2ae2cf1d1e4244eaae0d5c1130d570e4cc935d06b2474aae0d0df285556fea8b9426ab7b0d647d555bba30a03b2adcd1e9146a439a738c1791ce156de9b08ee7203156d61d38990a62f48b498b50c19efa4302ad9d24926c6501aad8c391074a4edaad7d18523de03cc76593b6a4530e9c91455ad893e4062ad5c913285d56a68c288051c85569e4c987c1108a5062ad2c54d0c4e3feaad1cf5922c155c620f9570ab433c7485a54179326506c5199416ab3f4f9c78a93e8ab3b25fc2a691bf27ce3daca8f559b92fe15342c493e6ab33071ca2d5597a00203c2823c17d208d565624b91d2a34b379c8d28de4a913341468c8d2f27424e8c6af948929ae400c6748db11faa410c9cc8d5d273e4e3c6258d2b1862345482f8cff17be33d4679877125f9564e6ac90b11aad564679993e2a01b43240775011931e108c80851a5a34a4032ac7c1bd259d563667a89f519e5562e66f82b719c1562604a90271cc603caac3c98904f64fc2ac2ce5b20753ffea548b2f165a16f47ff5583965e16ec59650b9a7322f7c9cf90b9189556066ce8d9f2aff0f0c1e08faaaafb2bec0638afc9fff2c54a478fff15f555ee69189fb1a4155e685e941a9fff2c54a4794a915fa2cb48938ffea6cb4d9428d903aaaef260c0c39152aaeb26442a9954eaae7337c3af8ce0a2171d749ff543ba87627cc8855571882e3ebaab7c98302fe454a99cc055267155b667a82bf19e555ae67d8d109fff16747ff5569a10e4d8aab3cef91f5d55968dc89dd026d558e8f289c127b54c8e99191b8aaab312caaa5561a492501a99cc36f01d93cb67969338aa0b014ca82555f9a460b54690555da76e03caaadcfc71f555566800941eaaaf2bec2ce8afcaaab4e7c9cc5553930a4edc8eb9551894e3eaaaa2c5bd2a89553e4c887c32a294936103924ca9a73f4468b8d3127424e746898d2d29a555368c287ff01e63eb47e393b6aa9707e44c455498c4e25f2aa3d54326c5551690e85b71f8a3eb2aa1cfcb26c154be0c581872a5e3feaaa0c53b13414d5e7e49356aa7f1d6c9da553d80aa4424076553b9b3a211c6cf5539a2124aaaa9bd363130e080c96755359fee075c7fd553381923eaaa96d52d27d154c64bf9001014a4f9ca97c54d12f954b63329442aa5748748e7552986122642a93c90928594c5e98b899ca5d3167c9748faaaa2f18eca8b55258ef61de49dc4f2992fa1d5c794919ca8231f0ca085523813e46e2a90cd2305a63482a8fc5790b163eb2a8ecebb23ad546e5d592c7175154666ce8d9f07620edc7d555178c6e3ec2a8ac7572771544e1b392aaa8231d5c9a95313818602f498993b6a6ab) (ReplayFast.packedGroup 6 0x447c4cd86bb2de65cda772cee51cfe3eba933d4b9089226444bf809f23723fdc9ed8ed12a26499c4c797332e695cdeafa844b1ff55cd607680f7017243fab99c05700964a4c954526792fe027c9ed8ed123ea26244c294cf25ee13344ce96f321f94bde4c2897f013e4f6c4c392d925ee17149338fad21fe245407997318b3e4be2b97c99b0c0e17f44c9897f073a4e5487b522b9f564edc064922aa1eb25fc4cd839127b63b4487a572d80965cae9499352a55725fc955836100aa027c75b950b130e4d2c92495391cc6473ab94c36101560e8ca3e55b58a9a56d2b93c805230a263c02a80eeae4b178c8dc50b7a16e2602b1cc4cd2b813f6e05d922aad4f03dc75b96b6ac1f514ca0484a52c1d52268999488ac9b59344c14e599cb25a9a984d3091fb5411698490449feb3fd45e84fe79fce58e2b91c21704064f7ab90c62f12fa064c3158982ae3f0eac4cd54b982a625fc301815f13114bfe18692feaa9b1fd4aa65715ae2a264ab12d625133949ae269926aa9df01a4a7755b5ab6a25faae4c80b2b9154be0bf952eab1356244c152798e3649e2735ce6b297152dea5b897c9fdb3fb44c0571da63e260ab83c04b2e0d5b6eb6d899cadfb5bf44bf56f9adf225fab6ec09f2db9429e8538982ad235a444cc51a1a3422622b60d6c1130539c67388982ac37586c4bf5623ac46260aaf9c8d32be557de46e95f6a08f411c4c15531813e54c2ad2d5a5130153eea7d8980a0a751cc82956b3ad6626629a1c44f268554d6b799534aac7558c4bf571b8b1e24149da5719a5ce4b3ab8bc4a11f555c561c5923d1d9647bab89c98704ee13349675711893e3ebab87c97d0a9e4aa2b6acd111a265b54686570d9c1a3874a46570b87160e549db57098e2a5b9ab83c05700aa46744c75703930a1c3cb814f55a78a3d549e156db85025b6aa2ec4c928b95c16a0489ef28095c0e3438f5cae0313647d756ff99fe33ec68a8d111a62564a871c83f21c55bf62c4854f27cd5bee0c0897ca267562c8998990adf317f42c093e6a4ab4c6c92a93e9105e44e2b7bc60110664f3a7c2cf851f064aa2b7ace6721095bc634096f0ade747fcb78c20113115bbe4c4870f289d5bb69868db2add7469c857942cadd3262430386ef20f15b9e4ce922d21015b964cc896f1336267424292dcadc747fc0fc9078adc3309c9e08c28adbf062424a82b122893ade0768eb701ed5a4e4c282032d2553a6a7489849d4b03b407b8ea51d6e5adab6ec98320020274aa493dcadb7126c8445469a8d25082b6cd0af096a439ab6bc455087e4482b6acd0b2b1a4e72ac9cd2d20d65b1cac956d38772267ab2fd65f13264abc9ea9315075e4212b68c3bd1f713936a058a31278d40964be9025279650cc0248e4d133d576673395d8ad9f106c8a25593acca564c6ae967ca6533c5499456cda7b25b2e0838ff8ad9341acb3e8d5d2d8f4e3c834957b1a4d5b1622d845526c15b0e24d84c6ad83081c9fd56bf8622390ab5ec1c72bb5443e1db910ea45748ac4c2510f8762443cb5dcfbf1f5541fe313907eaa3b3af4a8e51a192e64682b1ac9992c6a50e2a1ec97f0bfa50f2b5cc99906d650e2862c9910eae4312b5bce5f1f555ad64c9831106ce4f52b01d60313314a7e7c98f97253d3d76a138f5d28513c069e18f0128015acea168a29285d3bae7778eeb21115ac69db910901dd5abe4c9831b27a95ab64bf91b923ca0e9492456ab80ae03bab54d4391d6a4fd2b53c97d0206399407d899f0082407ab52d0af048a50929bcc307084611faa42d4851a5e4e846af8d2b271e35749bc8d27271a356c9bd93731b625a8e6d98dab22b64c32b50cb2f165a560c90e8986ad3f125c9fa55dba5fa59bc8435397a7324e5c642939b2d16576a893cb2f224e2cb2b4ecbd525fa59bc73e9086ad373f74b4ccdaf2d2f4c246f4569592fa40fc00d8fe0ac772bec05d8afca0b34164b1d559588265652b49d3b723ad5a4620c848927e95a3e15b897cad1b321437f8c82ac07108cb01568b97ae19345ea567d9abe4de4821967cad0b5a1467a5689841a409ab25c91d0eea5032b41d6831326592c87f965cad075a0c4c95687a01a03b2b42c77119e556de4898984a18f05e40c48ef9218e56dab3fc98508aa59fab41c389075e4c52b25c9931f5643fc1c993d4a763264c4c893b12c955a06ace897ca927260c0c39492acff450492082052031504e4c186270b1259e451393dcab17562ca09897cacfb36c4801567b9756545c5d4533b80964ceab3cc9830c4e16249ef564da83e44ec800964cacef4cf440291d2aceb012caa4566b930659ac7d856739156549a950cc2718524a843498986ace31a24a11566f97ae2f54b36c64d039a261ab35d09d0d1e508ab34c7c32c9d599e7319018accb37bc8ac8e4aacc733d43b68cf2acc326143439428acbf264c1a8965d8766390ab2dc99906a212648e95659a4ae390ab2bc20724ae43aab2ad0a124d14a3694693e8aca713fc91e5651a3ea44eab27c449132159369e093faac970e2498a5649a4b21c549675647933a1c6c4c25645930e590e3878715130a126c4ce56418aae2602b1fc6b9204d58f679f93e8ac5f39f4863516fa2de25fca8f951110624f9aacfc99327d2567cb17505b892245527b3cf6728314996932897ea0a74ad425b91da9fd348b413d944ea9a7)) (q (ReplayFast.packedGroup 6 0x5e444c795b9215e24344ce97990e1e48b4b7392ab130e4b3c8e79619254e58bc74781c51ce61184bcd8811267a03cabcdc9990dd6476c89481fd0086267aadcd5b913315e6624289990dd607e4b799020af2f3dc4a28530b8b124cfc36452ab933a1c3c91696e72d6e473ab16c99312fe0e749ed96b723dd5e56afa923caf1f4614bc75791af225354114979512fe17f430092ad13255e56bc894d52f1612144cc86eb044608a4bca96f313321bac0fc9020af2b5e54399870f2c5a261c8e792ab2696181c918812326155e56300979393260c441b3839d27a95e460fc9790adf344d41ce96f8af2312144cc86eb2de641e2a6ac48513321bac86d56b79d9a3af4b5b54eb8d92012caa4578b890a2664375978b21b752e4b7990daa42b1bacbb6921529d55e2e24289990dd65ddcbc5578d8c024f6abc7c05501d95e2ebc584e7090a26643758223092208a424790712f1e2614bc695af276e439c26890af29a95e3e24281f913321baca6796f320415e3607991d7230a5b62bc5d3952f1312144cc86eb2de607e483c522b93260ecc8f74fdba76e3f6c915578792ea4a044c95785933224344b490e6af0726149db91d6a0ff41fc4c1578186d64ceabbfc04b01d95df60a7907ca42b0a6ca5c86eb12d24854bb689870e4e0a0c4c2577baa925ccab3ac39d073225fc4c897712cea5c1a997cf731eee26048508399265d5de64cd8993133a03b407b8247130a5d3ca149427017642bc92b90ff09960e2ca02923d08d24c52ba7d74f258d5dde14c96f32c5a4082bbac99b09960e2c87b577385325bcc83c9447145e53aabb8c589009625f2bb7d4b90536511abb6d4b90536513abb5c99328ee05449ea4e4d9c9a263a72bc6011cad5b0e1b596c2ada303f40a496d0aed339244cf57678dce51b2b2ec1512eca4abc1a9965ca7a70d7c9e9576593264c549ea835f24ad5d86bb093d4aec706dca7ac23d01ed3c4e4c7875728165004789853b29e95d8685f8e4301de3b0c0d78fab1d76469abafd18501e5585602580552c295d762ab93e6ac2b58544c754b18dd649c2858d0b129615d6e4cc842d23a55d6602a80f0aeab45049538ebb28115d5e4cd872f0e6658b439c94b92eae5334baa89932dd244544bf92ab013e1c540f481ef2a1626749db839123724f6c72381cf1d9e4bb4233945caeab266ca66872f0e661ce4a5c9755073a0e2c4bf912500aa5cf2babc17f248201540db57559336110c91e5753a8ee203c4c9571fa34626028d4d1a9133544d689a971f12fd5d460bc820b046d539675d94e4ae9f3f34a8b525da4ba264aba6c1792ae15d2e92092c7284d5d2679f93e6ae7f3fdcb9f518f9302155c8c75747a99e4fb2adfd5bf13095d16b7981ed20f15d0e24d92f8ae7f44d409493e6a1eb44d4850839d27cd5ce6686958d1a15499e73391d69e7b3cf44c8947324ce25fc9f2c99b089257a2933d267133251cc0fc89890c02264c21296b8a2d3266c1cc911c9e03263c78094010ece587272bd6b913255cbe33f89809e7b266ca5c92670d7a1aec35686b528e63cf49f6911d1d8a5cbc4c98e5722d218044bf83a7074a027c9f29739130205fc11b90f52bbe3fdcb99573993322864b99842501ee3adc9fa93b71f5642bc4c280bb299e4be28b4c1f91311395e30381f913113cae9f58f2b22195cbe4cc84252d715aae02b96ab2e5e395c0764f3da9721aec79e9168aa8f2604b2a8ffaa2d3264cafa899b08962604b2a96f31ff55cbe02b96ab01da3b0499b4f3d9336112cafa947324ce1af435d8f3d05ce4f92a91c499268142de8f2897f2d5a3eac083913a9e7b1aec79e90b70c0225fca5c9522a16f26240af96f3216d3cf6a9a8980a7cb266c9f2817f1e7a5cbc30090f512fe3fdca5c809f07220e94b9995df046d3cf60f68988a1eb266c4cc972f0c0225fca5c809f07220e948f282371cce3eac9ae835926814f964cc899b13024f9487a972f0c0225fca5c809f07225c7c1d291e526725a9c4c7804b2c2943d60fc8988a7cb54d44c052678d7a1aeca398903133607e44c4972f2972499c4c9860112fe027c9f2899121ea43dc9f68391074a57d479e8ff702465cccaef823703b605e44c0944b22d210f4aa394069e7b25fc04f91e5074a0e44b53804b2e6625f42a9844b13014f964bf899b089257a287ac1f91312499c4c9860112fe027c4cd94b90d7643d427491b91fee5bccb9b573380aa5ccc4c750f5a4ce264ca3981f913125cbc300897f013e52e4845899b0c1617ec51186bd0d761ad488e90f52e3e0e94b799021299e53244c293b701ee542c02b804b131e4f944be90a92e661d5ca0c8f05279252dc79e89a0a4cf51cc4cd92672e72112c9f65739a8e61aec933899b130243dc85093ed2de65cda933d47303f22624b9794b913361af435d9267073a0e641ca838b12fe2644b799739299e2614b83973cae7307e44c48991133647d4a39972f2972241435e86bb0d5a1ad4a31896912422674266898722764c6c7e28fab012a5c1cb9c54c19f524ac2b9cd73d01ee5cc6b988984a4cf51cc0fc89892e5e52e44cd89050d7a1aec35686b5223e499cb9c85cd2e825bcca6089852e7e5cf2ba0d1f509aa5cec89d54c1a3ea262487e94c125b15cfeafa804b2e0e25f44c884512b495cf6b9a80ab012a4edc87f80eeae77132c26a94caae73) (q (ReplayFast.packedGroup 6 0x25a44ce976b25ee0ef41ce814908ee4c52bb5c48513325e3c4ba8993073a25a44ce89730dd60c0c1dc8fdf262a52e4bb952f7890a2664bc7897513260e744b4899d044e124411492f722ce5dac4c793bb227e446c4c08449132246048cec05700965dc44be862723394eee113848513325e3c97b91670922088c4b4899d12ea4eec4c295491326054406d9790aa93261489b89ef234d5dae838848f0452089c24289992f1e07c4bb5804f1302552494153bb844e4bdc8b394eb277601544c754eb83e226029ddd071090a266437582290922089cbc7979929ee25cc97b9167130e1a1c387897513260e744b4899d277653acafa88db247a47d4ae054f7a9ee26629ddc993073a26442248309247a448427f931501d24fbaa75c98720e212144cc978f12ea264ca7593bb1ec25e1ca2581512ca94eee32593baa9d71a1c4cc86eb0d7253aa9ddd071091e08a42488227090a2664bc797990dd648d44c7976b250548d63218999206248d49f9891321bd4bde24289992f1e123c114849125ee25a44ce897513260e74b299241130a1bac0a89793026e55944c7924b2492261c96c92690e1e1a1c8fa94512e965e1c91e8913130257d422490df213a48d44c8524ba496264a97bc48513325e3c4b4899d12ea264c1ce9653091e490483894ef12fa4bdcafa844b1302189ca9a518193260e740a88f3924970d4c91552f7930a25d44c9839d12d226743759757247a446c8fa94cf130e1a1ca7386c90b1216142c8815125ed539e31392bcaca7132421e923ca5074a0c02a9166a50707f40fc8975132625a44ce839d211a0ef41dc831125064ab40f889812ca6539c9259535272a57d491e5653ade625a44ce898112e6594abb5c48513325e3c4ba8151132558a64be901f1c8258a272cc46b28113f7e4ce8461077250242729120a49707ac4ba899303e226041ce8969133a1bac92586c90b0a25f47ef8e5927a13f7ea9a94ef2bea132491e524b8dd6492c7ef579992ea264c1ce8969133a24a4a3b9799075e495cbb5898f062205449ea524b9fee2604b799535288e4facafa86f124953f7e9e88fdf1cbe040c4c38687130a485cbb99180aca7427cb299120aed73efc4c9839d2f3251dc37588110ff25dacb1690b106120f4c4c880ed01e64eec84d93471e7e4edc4be9707130a431435495f5263a4be2bccc99328ee05447da562d93260544b1680f2ac0b397c8e7531da99e48f2babc4cb071648f2a9cc27b288d3dde4ce8edb09924a9a934c9870e1e1a1c96c8fa728a15e2e41a931aa9ab0f341e480eca4c3236c91a5641ac8226427d0cffb1f424faabc7d78f20e212144cc86eb24c2439c85794d923b653544c2978b04461244114848f2de65ddc80c91d7248206bc7e69269131e22c4b71843d03e2260484e95371fee56d44be8f7712fe47948dc923107225a9a7bbc6010aae264c4c893b706124ec2934d4d5130a123c1119071090a2664375926121ce42bcbbb901924823f340d791d72de65e3ca6c978b044e08a49348f772a725d5cba28981213a4c74a9b57578bfa18049568992a63b3fdcada855712fa4c749e55539a0e21214114822713321bac930978f0446535487390af2eee475c80c81af130a123c9208fcd24d23ddcb7994d920a65e2ca9c933f2eae2604ada9536aeaf5bcc24289990922123cba281ed08865d5c810553992fe41c42428229044e266437592612f1e088ca6a90e7215e5ddc8eb9019035e261424792411f9a49a47bb96f329b25e2c4be95391fee01bca9b9605130154e64bf822320e212144cc86eb24c2439c85794d52eee26148eb978f092208a48dc8391276d49a6b7994d923b63ec47bf8f7d2dc607c44c08ffb2a6a56d49e5901f12fa0a9473089912caa155c934899312fe0e443039538af1f12144cc86eb21b54616180899ea4c312141149261230a264c4cc86eb100a263c86d978ea30b498424289990dd608a48c28805131e436cbc75185a4c212144cc91852f3253544c286eb092208a4b79930b01e64edc05c90bf08f25c52985d4b902ba41e2bc4c3b92c1d498624289990dd6436c93096e2af335e6424289990dd608a486d975f2f115e6624289990dd65ddca6a848513321bac248822920e25e6485795b9131e26144cc93b72616202c06c9350a61726648c2930b00aa03b29a8c99307165ad2985c9990dd6436abccc22329aa4064bcc899d130a5e2c2428999092208a424790712616261c8e796b7230a4edc9a88fc702323b1c4bf94f323de1fd43009139235e44ac4c854f38dd6436a985d019130a266498594f32ea54c2e4cc86eb21b64edc7e380b913324614375908b132658b485f8311131e56e486189090d22426c920897d1f9a4c2abccd4d5130a12144cc8223092208a4bcc9215230a4edcb10908b22c5588637590daaea720444c7880b13260c4440197530ff648bc868962d217e44d42fe85811cbe58848e75215930a1bac8eb92152ebe3fa2930d22f24c15d7e2d8975eaf335e64a6a8985090a2664375822920e242bc12791eb2b724ad44c792ab21b6542abccd4d5130a12144cc8223092208a4bcc89ef226e46149db8e8f2116458a747c9990dd6436a955c80b13260c4486d880b2ea6434472184eb0a0e11fabccc6eb2eee4062bc8d163276d5356bc5848513321bac1118227092208a4247907129aa) (ReplayFast.packedGroup 6 0x1be4bcf945b2b323bccab45267933a0e7491893d12f3e261c85f944721021c3c92b96b724cd5f66beb899313360e74be9858512fa286c2c090012fb226648d68ff721aa472c4c0861f0d6e19fc8d094f920fa16a44c793db220253ec93b8986a35b5f5c4c9899b073a5f4c50d85812002436c8dc57d9afae264c4cd839d2f2a5f4c2c2897d1436160480097d91fee43548e589810c52187c33f907d204241e487991ad2cbe261cb2190df2332491c94e898eacbf26744c9839d27b60414bcf965f090611e427c51ad93260e749ed867f0c3e18a438a91ad130e4a749a58105131e421492393d525f64272becd7d71326266c1ce8581200205448dc579f933a0414bcf57d7afae44d423d923cafaf07e4beb55678902120c9248fab239e516c10e9566a12b506c7a98f691f595f5ebe997d713360e74b8f90010b0246e450d90949d7f3afc83950958c0e468c4c0897721295f5ebe989770f8e16b4ae7571f8c0e286c86a971eafab42f4abc85a928315f4e4c4814f27e15f4687b8ee124795f3e24093ecaaf355e44c957cd8df249248798ff727a1460e73b8e79259d55e64b59578ab3356644c35209874e4822a20d44113114cde04a9336a9af18b43108fb0acfb53cc6828d011a3634bc9d090072cfa535c6ae973923055d7ea5c975eaf97080cbe4c983013e409a88cd1191335402e101900aaf8f2014a165037a06e4062be2c80523755f0e1cd8992af83264c6d5953b2d915efe67d97bd9a225b26a7996c8a53343744c14ff3a95e3fcaa7fd4ff25fa2602b64cd2d2d91562e4c3820d1fe3261c08291cea50b0ecc9424ff9930244c450c944c9fcb3f949d2903b165e2cb4b508e651ff225faa1dd43b131d5b8686f876f2c394dde7fa93772dc2261c7f8968b17e15b867fa93771fe253fc5f74ff59fce2f047fa52a1a5425b844c15133a266263cac5929913214dde5f39376af77400404e91aeaf7318a448193dcaf6f44644cd57b585f60c2c4cf4fe79fce57be5b994b916e14a6694c95ef12f9588e4c186872c455ece7e2931aaf6342c49e155939a2a33ec6988d11200e564abd7c39d026d5eb6a3993ecaf575994a4657a9a07e00747f057a79b3a438c6cf57a58b8a261abd1d16b20c65e865f794ff17bd56366828d191a36342cac68cfead33410c9868db12d315e7e08692571f565e7624c9080af374284b7c532181624c827a5c7571e955a3e3af968e9ce72604afa84411d1f3fec2a98990a55710f42228faeac431d744be52158a9a18b47fd57539db63b4c81e948d298a392a792cffb1e4a5122a79cd592162355a9a8d4cd039a4b3a85fc9890936590c4c296558dca511a941c7c3131d5e460c39166a30357d4afc5235a782420ab81d3b72d6e5c0abbcd0af256a24ac9fa578593321b9cbc253ff930a4edca744feba8923fec7c390deae430614b908980ae97015402b8e4caf1725fc9f3978b235d544e0a89512a9ab55c42409144a9a71f143e494d313220e644c953bb916601544c7572989225ca2abbc983014a55da8c1ccfb271e345c6955147a35e4f9c08a9146a67b4cf48c150dd8dbe4372960c0ed258203baa73c99906de5d6a95ec59127bd42e64c38c832d1642e2baec97f10665d72bcbc98721be5e5cae052f789aa48f2b81c4d5239d5e3ebc781f91311575e8fa84cd2275531e7fb854d298e575ab1cd1f52c714956871941ca0e320144c755bba97216bc02b95baaf1f12144cc8223044e1244114848f0dd65e3c4b48975133a5e644bf90710892112c21e84e509d626444c0855708ee5dec8b392552e0617f497b525592fe112c4c086b92de6427a97bc43d258e49044bf84491322112c4c0855725ee1aa4b8194b90e6e03dcbb280bb28515c0e963924112fe4f9c8d788352e06261caa29773239d5c0e4bf970324a95daebb58986a5ef25fc22589812de6427abb5d545280d5dee4bf85572ee2012cbbd5071af3212144cc978f12d226744b989751326088c11384910452123c838976b247a4bdc4c292bd2cea539c8b391212a07115492052f793321bac4b98969133a25d44c9923d25ee263c1cc8991226a5d5ca8193bb224211548a08461257a4284b3a96f922ce5354b178e812e96261c9679407050e5a9ca5c815b2dfa3fac93d574ba4824b1c4bf896912ea1bac34397032e9624a4493930729d61ae42c7858924aa45e4a5c875927fe5de2a75c97f283e412498d53bba9ce07c44c054e787b60f5c85096752df203b2a81c99d245a1c3c967950322420f2ca045503a28258bca8191672cea260297bc31103e244844c0868108aa4284b3a81f92df2459c95692412c5e52e44c29773288e1c3c967576b890a2664bc78969133a25d44c997572f3225fc4b986eb0446089c2488229091e41c4273976b131e0c440f8912113021a0427f850109f607e498a967f2972533ca23576b899a261c26491f50dd65dac96c86870b6a16e486192f722ce4b1c9209703263644e484686c91322539c184917d22423a048a0508d9e7e412297bd7710d92539c025897caed713244c29241276e5522bccc48513325e3c4ba899312d2267411184910452123c838839d2f32594cbb592f702920ef48469117131e26449dd923d223653ac4c2828b248202f489b54eb930e266437594eb29ee3d8432590df213a236c91a53bb890a2664bc789751326)))) (q (q (ReplayFast.packedGroup 6 0x4e7c9cc8fd529f233ec6888d2d2d8e5b2483595791c965d148218de71bca36c48d9904525fa36bc7f1930d262253bc9cd8ff327224e72bd5d7ab25bd52269b594892f7f3f4c9334ea997ae3aa45ea5305931e342c98297beaaab4404aaa5593931e342cb319592af7b2cbcb658b2caf7f3454bdf56d3877a5b4ab03d6071fa25ce468b97bca12b06acb14516197ae2f540e59160a523417c880571fa74a4132b5ecbd72d7a2f527b4cecd1da25b9abadd75b08fd3d7624d91d29cd703fc735502ba54e125c7d754fb9faa53e2afec46d09fe4fbaad1c9f1280945860e1899eaeb70f4ca2953d1a3ca277c9e85317af4a2cb2b97cfe326215f4ea2686f128455a5e7e88d17226634acb638d272af24e3482194ef1b624c346d79309a6124564b4b57d583f25f54be98a1b131248cc4cd839d2e5e28942d59446a9774f6c9a5810529755cbe4c4923314365db481090d92e5d5f56be98a1b0b02161c2bb900113261f1cbea897112ee25ac4cc899b1312267498b827704f6261c4c286872eb652e42d485a70b424584b3090af1f325bcc0f689812b463eb4bcb86292d6657f4bbc898f0eaa4f0aad1c981130e26647e28f5b2b46120cb598629213a437ca7d94511fee5b2c8f255a3a15e2664afe9779278d5d6e4c997d512ee2624be9896b133a09ec4c28277130e1a1c98b899b12e226643e38a1b0b02161c2bb90012eb6568c89a902b1f8a16647ae91611f323d6c0f689811ed2120cb59862921be5144b65814f27b53da6857899b13325de4afe90f72802263c3aa9638ab47568ca0e827b130a3dac7b455a393263eb4ad187f728395d6e50d8807101e168c4c7975b215e4582ad1c27b130a3eb484995a2afab264cbea81f92e3d5f564c987c72fa6286c2c085870aee4004bea899d245a4a4413b827b130e26143439095297216a42d091b923ca4be489a94191eb23eb42e28f699ed2464a84ac277130e09ec4c28687245a264c3e38a1b0b0e15dc84a902b0fee1664814509584f6261484a941b1ea639bc8c952919312513c918899aa05340a497c57d3afa62664948907712e64fc2948c99b14364a44beb57d3afa641bc9de8ff721aa260446c899b073a5f5c2c2897d14364ebc7f7815720ee26248e5896d144a5c844ce94470992133426594cf130e261487890bf2c5644749a093f51dba42148d695709fdf5f5cbe9906f277a266c8fa839d0b0a25f450d858120024f6c9f896f312ee472c4b9896d0d4a26742668fef0e7644ec96d926523de538427e91e29fdf266c4ce84cd130e132476893af288e42fca6789852c563fbc88e93f5210a3b74a2a52a1a54242e2899d1332da957beaf79058a9e753cca425397a5424e5ab03d13329e6581aa44d2a129e65222ab9d5ef226653ccab9536da54257bc899936ca7274a84af79392a4df57bc9375057abde415aa4ad5ef29294d9eaf79366a09b57bc8264fcfa2663f3a9ced13327394176a79905ca0834a84af790409fa344cc7e8515da54257bc8ae5487a9e6521a9b8d5ef26e145b695095ef22d94e068999380a6234a849885377a6ee4a84a3d52d3a5424ddc9695101a54230c2a7cd13319d153bea798d5a9feb3fd45f34fe79fce2ee2ba1cff517d13a5e9508c34ab334a8461c5267a26633aa8f3d13319d955e6a798d5cae8b53cc6af50759fce2eda9ded7d3200216044cd839d2372055c4c497d720de2894a5c8a1b12da26742668987288e533c85f84c927a23b4483b962b223a4d049fa8edd277958ae4ce9795084a596ab59d473090a508aa21c66328854ef68428e5f29d141bebeb8a1b13364a469d796f303f241e283dc157131219fc83d57d3afae5f4c9488ff721aa266c9d7898111b2264c4cc89711336202c50d85870aee41bc814899d0d064ef4b5984cd21e6229cb155291afae264cbe9899912e2266c2bb85870b025f544ce84cd130e202c50d93af252240a483a93bd2d661adc88f88a72bea5bccba28fecafab264c3e390012faa55e489a94b923715f4ebe991e6afb3345467d97bd9a625ef2bcac9850902120ca7492412cce3eaabe9c99303f25c7a9d7d4b9272a4fc2b8fd71f131141be4c9896b2af1479e800858123ce46e44c9906f12ee053c4c4558782f606347d7506fa00216048f391b91436053c86d8988a3cf264c8f3897720dd57260bd8019203d42deb31956aa3cf5f5c89a89930f8e266c27391e7130a42dca5c95c9279d479ebeb91e7029e561aafed5fd2681548e26692d8a16f15dc2c3913513261f1cbea899d2fae160480093f10c0e573c4cd90b71016203c2739522ab0f264cac3897727e1561ebeb913513261f1c2c385772faa2674ac395cf1336202c40784e7275d479e89a89930f8e161c2bb89890c0e25dcae795791336202c407899d09ce479abd2cb2f29e25e928b8c6b71ff542deb5691b9130e44d41d283910e1e1a1c84a90b6aaf3264c3e3957920561fdc8b857d783f25f5c4c9899b073a5f4c2c2897d1436160480097952fb225b45128973133a48f487b97d11332120c9338ff721aa472c87989812e4218a435295992972168439b93db2f3e261c87890df1f963a5c85797429d2f267484490811d2e3bc41de925729de3ebc00c8e6728b156664c090f3133a511cacc8987217e43c486f870f211242047e589851de2495c7d791ada482006410c9458ab33) (ReplayFast.packedGroup 6 0x57bc5d98bc917ca4194acc8c5322e65e8c74b8c4f21de4e0c98791e7292a49bc830910118964e7c9c28fd324ce341468c93991faa53e46808d151a624e84ba29377270e4e04a4193a326224e6c9c896071fa244cc696938f2af2410c6d890451b5e4c34a778ff3273a4db467a8cf3058245827a9c9e91ea55f564a895c0abc7125c24c908f2bc540a6814944c9ea726247a989930c0e286cb718f531336286cbea8989132625d44cc896f133a4094bcc92330e1e590c4c28f771eba0374a7457999326262430396f3288d40964c9898912ea26643038481204a590c9fa5025ade6511abeac58512fa5f54812919313123d4c4c9896f12ea26644ce86071336286c2c38577130e4464266913507220e949f684812f32013cb799773288e559c23f96db28124224858898521c6125c24c941d269e506c2d192e71f5e5a94b598fcd0c52545c8965567933a261c266899308da116cab3849906aa5b9c8718eb920e6201cb0f57999312264c4ba899912de26744c384cd0c0e263c403961f21c65dcca04908108b61264ab3502593123d4c4c9896f12ea181c4cd8a1b204a5e644cc89890e6a590c95c84e527e95e66b799446a57326744c49447217e48cc2359088a04b5f544cd843d088a26247a9899312ea26644b7899d197616144be85810b0e15dc8008987099a4094919902b02f64ae40278e7d22cd506ea0d8986a57310f44c9896f088a26744c384cd12ea266481594f1190a112469b951b08962fbc70e906d25be383ca4697a71b562d2423596db2112261462d849925725e64241941ba492506a812c9891ea6264c3038a1b2de6511abcccbc120ea2f34ba193752b324b4ca54904f2bde2ecc5e48be52f463a5c62a937f270245cc9be930f23ce342ca4197a925aa41348af930320be440462890ef26d63f4c9338f6329f23f549cc939f18965d4462057d7873a5eda7a9ca1b1ea65bcc2d590789cb32524ae04f539c3a3d4c706899b20da26244cc896925be52344ba8dad073a32ec72c92332fae48f488e911b299e5e644c28c5d2326408c620899d204a5f544cd85850b02161c2bb90012f1207c45f7578999064ddc8ba93811a162f049449075179a5d0c4c3968b17c64194acc8c5322e64df498791e7290626748ad8b4912fa45ac74b8c4f21de4dac7e9926703d607f4bc4904f2bde2ecc5e492a11faa53e47b18d3702a2586a812d7d5133651642c2897d0b02161c2bb9001031a3b8c81281f117dd4096641937722ea4e046858bc1251241d45e69743130e5a2c5f190652b32314c8b9937d261e479ca41915b169245ac74b8c4f21de4dac7e9926703d607f48128d371ec653e47ea92a117922eccaf7904f29525f4ca48502592fa586c038902524115f5e4c48e590e6a266c7a9899912d225d481197d6af9b346cb7a502382a25e4abebd7d51336112c5f78bc1073a2674b2984452a3641d45e6974326ea566496984491a6e2604afa898924663874706906d25be52346f791591c96456c6d68999197616045a4858512fa286c2c385772002263c685881124c25f5c387968b130a31745f1916b1d2e31548b993872702408c641937d261e479ca4197cd209e57bc5d98bc917be417c8808c5121de4dac7e992671ec653e47ea92a118825e3c35c8187046e3fb41028fcb25555f36a548b2f0dee43cc7fb81512371408e225839d133a1c3c4c295f5246625f426686f921ee408c83b90f32f9a05ec7fb8ead27a246e4a1980fd02aa11dc0f58fdf29d95f5e4cc844b130249845f79075179a5d0c9ba959925a6112469b899d22b636b41ce8987190a53c426694a921ee408c82794732f3257bc6208bb318a62f249bf8be52f464e0474b8c4f27124df498791e729065f5c4c28c5b29ee43bca4496112ce33ec484e9670afaf26744c384cd089657d483b918304264b3c9a781c71d0a3ab48798ff7286549863149260a0ef111483b899ca04b05248124e598b56286cb799446a0ef4aac25292a6abb72f5c5ea865b038e4984aed57d39fc22cbc0808b2ca8b31184181847e9fc325f47f0903f0022005c4cf56f59fa2345c89990f19a6243c2bd4d7a912f95e264ce897d295252445978b2d1fc240fc080810b002200744cf91412f113d8e4c7958d1bde45647258d012cfa564c7b150f1a00e5b227a9cf532325599e5179446a1b3120cbcf4f5393360e744c4858512fa286c2c090011ea652e42d0860724624e543a2873721b24f6c7fb97d1247a57d421e90f31ff65c8435286292cce43c486f8fcb25563e649208477225a4f5498a801f1d9a5bd4a2c566793360e7487b8483247a160480089871e7211dc80b4f5393360e744c4858512fa286c7a996f303e25dcca2387152c861c3c4ce89852ca6599c24284812fa64904b59804b2259599e4c29653223a5dd42638445210a4904b3394e89ea7266c4c48a1b0b0240047a98a2f2de6511aa5dc4cd2976120c87b4f53930e0e744ce9653099a5edcbe890f709063d4c83b83d52ee6396283bc99d1e720d4424c83b307de39be23494049ea7120c4c3899d099a0e74bb9899d130e408c815979f28374d3c741945aad3736c4b4d57d38d4a1aac37897d3205328649f54f63a9c63eb27b6c9870e1e1a1c2e292d928a23db47b1865d256139f673e8e7f259d464e0f88980acc34e34a774f99a5f23e64b3051b39bde)) (q (ReplayFast.packedGroup 6 0x2624aed86eb12d22674a5d92c91f861ae435286b727525e1c86b919323ea175ca2153a99ea63f0c50a897d0d721adc4c4899b2bb625a44ce94bb2592264c83692df1c3a40041ce9023131e4ea4706948d02a22f0499d89811ea6264c0a8839d2496408c4c78dad1976262499e835f2f7a57f4bcb926913213f0e0f889891336576c4b4899d29764b244c9906d25be38748008f53073a408c4c793a91c1a52340a8924b0dd62f046d68cbb13023f0c9d593d51322571c34396a513121c3c343899302a20e744c8946f131e49849ea90b12002447487b95f52e6e47d47b096392bae19f499488ab0bae49949ed94e11eda16fc8aa90c30eb23c02ae3c39d21622f04ae3978f08ee44727e1c39d1ea6054465d898906be5ef4afe86870e1e3f0cb52d4732d493f0e1ce815120025dd487b90ff2bae53c62eb9264abfb0d7c5f789812ca62614afe8c412f1e4474bba844521fe4edc920972b840e5522964d0011ea6264c1ce9023131e576c9d4815112d2267492596530dd644fc88d84cd130257d4224844521ee2644a39978f28de4b24a1186fd28954ea64c9815106d64ea449b893b27aa2644858972aabb7264c7a9815120022664be9836b09064d1cb1654bb930e264c4cd906d2046263c1ce81511976262492584cd2976266470686eb12d244fc88d92df1c3a43dcb2997d108925234a3995db25935c8450a897d009652744c292c908ee4f52964c98102a22644a378999223657d43759001267a0d7ca7b8f39213a17a49588fa92de65122aedc981132605441ce8449132251bc4cc9023131e498469b978f28e657d45f78987099a492ca11944b1ff64b9caed92c9130a316cad98f171326456c4c394f1190a2f047a9902302a236b458a9001268e58b45a48fc3263956ce4c3933d06be53dcad952c9930e133414092c920ed52ee4c9839d02a240041b5934729753ffe4c9838d1ffd4736a608674a63b52a482795ef1fce2f34ba193752b324b4c8ba93811a162f8c8b58e9718aa45cc9be930f23ce520c6209423189e43bc9b58fd324ce3d8ca7c8fd527324e7c625910120be2f7c5e48bb320aa2eac82686d115fa4e92957c99302a20ef405a92af23dd41ee82696cd2de948c6988939aa93b49048b3546b832e4a9aa81d7052a06469a7a8c99d093616447a8897d2c3e012c913957f2ee642029ecd7a71ec55b369c88f55a2be5cbc9cd57a5abde413c8288b492b064e92ae3c981131e49847a98151130e31045f790012bfa2cb4ae397a52f7a03b499d8fc300ae25f47d68a150eae154c7aa918b125a22acb35526993321bac4c3900121ba53dc313909d12fa49a403885d72d993fe67fc89809e2b448427f917a9f4b11248bd5797930e1c3c343899924c21bac7a9900121ba53dc313909d2f2e57044be88d124d23e942eb8f152d964f647fb807125623d4441c946b293a20eaafed4a91bde4564725915b1a16263c6419377130e5a2c7fa93752b32314c9bf9381162a40044c28c5d251255f48b99075274a4df45e69051261e2f8caf791e722d62ecca418e971792313c95090ef1faa4daca7c8fd324ce563468096f52b264e449cd93111fc6457c8268b492ee244e47e39734ae575dfcb9580eca17f4e3cabc561b884a3d72be1d04d22bd5f4e4cc84252d713d4e0fc89890b0a25f47a9899100e2286c2c090012fa65f0cb799078afa72624be989990b0a25f47a989910b0240044ba899b13260544b0d5013809e404abe9c1f913125f4c2c2897d1ea626440388a1b0b024004be19772afa716144be8f5313221604800899b2fa6053cb0d57d39ea626444cd97d30b0a25f450d8581200242fcb0d898912e6436a85fcf531322266c80085810b0a25f450d97d3217e262486d961aa17f266c4c8844913120e9c4be807112d225d44ce89932fae5bcc4c3961b2f864f9491e90bf096e12e4afe975aae335c644c357c3a972181cbe191b8afa75f4c2c2897d1ea6264403885812002266c1d3814f23715e764ce84cd2f393a9e9fa8ea723a55f4e8c997d31ea626444cd83a7143648c44c984492de626243039447299e48f2918d7d3133648c47a98991074e262450d907b0c0e5bcc98e9446a0f716144be8f531322160450d900120f626441d3898912fa01c418496f3239a4814a5c93d1288e533c38789872f3e4822902c99112fa01c41849205056a44849eb8e951dee47340fe81eb27b2572c9d893151cd6394c84296b724f6267c732803f203e517c7749586a463266c7a9844913215e26bc48988a0f7262433f8071074e41ec9049231288e533c38790f721b2261abe9d7d31336286c4c489930c0e2614b79907912de267424d842523a64fd42408f7701ba53a2837c48127e95f4e7a9899b0b0a286c2c090012fa54b260e392c8a8674fd490396b2afa75bcc4c883a712fa01c4be9899d23724f464c494b92cce41f2be9c9850936109496857898c0e468a83dc98912da41ec8dc52b997ae06ec5ea4eb9856a4f2a812c987204a4d3ab52d78f28455f367f18fd5262253e49cd8d0127225f32b6dcead27953fe686f8ff89ea707e47a95567abea48f2bccce67234d409610a8faaa2c3261c4ce84cd08d641148448499283541164ce8445087a40aa9fcc49921f24fe275fc98f06aa3afc8e9560789ce4744b594e83a8b63a0c8e757a3a0ea2f34ba1948f209e) (q (ReplayFast.packedGroup 6 0x4dec70f953b2d3540b681697c89f2f50b47cb940a9ffb52e4a22550f93321b9c121870f2b92543aa1dd33d100a50eaa5dcc8320ea2f34abe8b15291e2d2482795ef17662f245f289872d162f7c8318e97189e43bc9b58fd324ce5d0c832959918a645cc9be930f23ce263cac68d0b26ee45d49c08d0528fe264ca9d8dab254252ec7ea863d29f251446808ffd1a2a031469880f3200e3accbe08cf32ad540b621480552ec548c691896f4a977263c6419075179a5d0c4c3968b17c64194acc8c5322e64df498791e7291e413caf78bb317922f7c8318e97189e43bc9b58fd324ce56349bb91752702342ca4192a11faa53e468096f51a2a4e44698939b200e4c447f1915f209a4e945978b2d0b8616fc9825575a15255d29e6c71b13321b9ca3294732f0a572484556eb81e603dc99e81ad2dd5581e4c38281239e3fc40869552ad374c34b4d92e49f473e8c4be5103933242bc11f910328595bbe37396ee9f47015402b93bb1f46263ab8fd71f22bd48c69189390a16f5b2485b8faca12b26243759020a5d32bec57e80c925d15776aee934eab1f134cac755c9a972053ca27507b93ce06dabe2d7c513313c0ea8580b92a793cee0e38faea7ef12849fb51b3a0be440462591b29e1348cc38a91d7042a261aa9ad0a92a69574648695b8aaeb25f489a83a707220e9485595352aea26449db860b0eae03dca0a80572ba23c2479d93c91e062682a9ad135073a50628f9c999286647cc9244f4b932215f47a5506fa4b24b9ca11543386b20d8c9245161aefe012c1b196a6a5d32bec57e95572c764ba2aedd5811f7e5e9a99ccf53267205446d589892bb625bc4ce8e1d12ea383c83692df291a59944cd899919762c545e0842522c2594ca1986df0e7a1acc35786a10e62261462e8c412afa126c7ae928926ee523cb018ea727ea0d6407480d720ea263c68584812f7a41bc5e694e924824e94ba182812a9241444c38c8303e239e4af7917513022fbc8a08bb327025a2c9ba8bc917c65664950916b18a63f5474b917329f2313c9be90ef261e4dac8f38fd32906499cac68d012a6a48f4aeb85030bae36745a4907aad9b4134b665535933a57d484f84e52a6a5c149078ecd259950ce4c495db133625bc4ce91612ca625d44cc84252672288ca1995c92e4228544be804b036e5bccbb99447299e1c3c91e8e7d208957264c495db144625d44b7899d13364ce48b0965328662664ae49119223a58044c39473253157264c495db144625d44b7899d13364ce48b0965328662664ae4978f2d661a34241947313124a642728999133a42544cc84252b2a474c95584992ee6506a84ac3592ee64d3aae4c99b089626044c490f7299e1a04a235433933210944c294331eba5c84074906ea2c32624aed897513324ce470e8e0f12de41b496f948d133626745119001074e0e441d28125023e4584ae490952c0e5c8450a897d009644b4b79901f288e5dcc74093cd130a52eca67870f0902473cbaa94979cd23eaa9e6c999133a126c8378f779da63dda84ad0011ea60e9c1c883a5024a266421291612b92047c5968991024e2d2489a8147029a054465d8989162a1b7c3598985188255f424d91fb1eba580c9fa933d06b203a44c784e71f5642a4b0f95032d1642540f88beea12b2f04a54904f2bde3f9c5e69743130a4a245d98bc917ca4194acc8c5326ee31748b993872702342c9d2904d22be4c0c8318e97189e43bc9c1930f23ce520c7df8999084a126c9fa8481131e34dc4c88dab2cca400482f910118964e7c9cb93851faa3f4ca7c92671a0256349ec859112fa5a540f5916d2dea36741e2909522ce55248c68e6922424f3418e94972059540e4c382812049581e4ce899b22c22624b039502a2c307c44c056079332266c4c495c929765dccb0355c9a26a266421295f509d65854b5493f528723eac24b836f2556263caba95c912f9540e4cc8425133a2614a19849b1da65dcc7bb533983e22624aed899b12ea26644b7899d14463d4c80093392ca6540cb9086af142a5bcc4be944700965dfc919836320de261438794cf22c248f2837c999084a126c837949caa073d4c4cc84252002570c4cd899d2a061b7c39e86a10e62261424d8ea71ea248f426595d729e23eaa7a8c9812bea427c991550393362674b298f531332109480095c32866540ca39978f09065acc94c868d130e1334bb9934eaa073d4c80095c31336266487b943923ea132c26683631f5653c496c54339332261424d93f509024904bb99432a6732624aed89751ea6266421290012b86266c5118391074a3eac99c86af142a5bcc4be9447009648ccaef9227130a1c3ca67934ea6732624aed89751ea6266421290012b86266c1c883a51f560e9c4c89339131e42a489a898112de2674a818f510dbe1cf44c2955d276e4cf407b8057009658544be88db11a228643ab93eb27c64f0c9e48f331f1a3ec27a8c9892bb6266c1d38991074a0e441ce89751ea6266421290012b8625bc5118f51297651ccbc784e72d664a643469773269d52ee4cd898927da533cb799446aa0744d44cc9339131e1094afa843d09d655d4b0a93f512fa03dc24b8e612b0e54d480f4f519332109480095c31f563efc89a9339131e26744c2955d09364edc99e93f52c3e120427396b31ea2086c8719502abb7264c4cd839d02a2) (ReplayFast.packedGroup 6 0x27c89794b9205a263cb3994f512fa56d4813976300ae1c5430585fb0c024f04934956311625704afd894923ea264481894d7247a1d5caba953527c6254c7978fbaaac7260c04f902d131e53d44be90272ec62f0410393c1214e1244934928903e22fbcab194111321558e4c1809f18860e9cab194bb247a3b44a384f9d9f465d9c30585fb0c0252e4a8789831336429c248848f28e6027c8978e71133a45047c192330e5e583c87393a9215e3ddc9ff4f839306266c04f90272782429c24792691ce253d4816897d131e56d4bb18f832c4357d42259669289a3fec95996209f0756d44c79141224242c47c188ab1162437cae081f1289a3e749f54f83aec6263c0f893532c423e0c3ab908713215d8e4f49762aa1f3e8c4c1899b214e12442479473013e409c8978e710cfe543c91491c9288a1c54919899d278e4ad49dd81b7220649047e1923d1de242229e3c99d285a42bc9e38fc38992132c9ff52299306266c04f9269225e409c85394730cfe52e42fd860b24523f0c9a4872f1fda549c4c1809f204e4f0481694f5131e25f49ab95b521be44c4ae094491f3b3e74a6b4fed9306266c853848f28e6027c813912f1ce23fb4afa84e5278e08e407b950b131e1f24b104fed9306266c04f90a7091e39c44ce9027278251cc934902d29ea263c4be93572b6a421c4c888d925ae3fb2843c3a72bf6594c84395c09f4707c44c052299306266c04f90272782429c24894b90c0248a44c887c708963e8c75b95df072248f4b6597409f47012c7d15065a28244829e3d42d215e4a9ab10c04b26a658844c0805700964f1c4be96e128995cae4c280b92e5544ce7e891329f771c447dd4f7f9ff651247bf90dea9df261422a914108b64d84920949d040a0354aa456e1adc21d9c86f4fbb8c7a3eea833c1af2a913fb64c0898f21224d5c7f65091931e22a4848557faafe4202bd5d7ab13394aeea54948f165e2cb408892ba9fe753147d78ff31c9543ae69182db1a41578eaf18986ab4726748a095a321d555564c494b92aaa5df2801d069200636c49bd94adacc252b48335373aeaa4d3aa3ad0b107c24f3aa59d4b328e957b6af6898ea90f0d8c2459340abab57544be4eb19d6203cab76d6ed290d417682e9372a90f521c9b95003a0ba400a833d06729dd5d0eba190649feb3fd49ba5745ae864dd27f3cfe7179d41567f38bcca0eb41d45e65367a6ce4152826d04d20a9457e9b3915ea0d741acba25069a0d255e27eccfd923cd3f5e7eb9266a0cb4194acc5375a6ea5662831d0631d2d45ae8b58e96a0a34144af756cb92fe5b2c9ed5607ac0e2612a7ad4f513055c0eb818986ac5b58b44bf50c78e36431a8a3d14712fd583eb07899caa9b202caa64f099e122612b4dd69b13093afe75f8998a55f02fc957508d9e82423276aced529a93fae7f58980aeab5d544ce5715ae2a266ab93c80b2e4d5b964ba96e4a2cb52e48b256f7adee264a803d00713054a3e9478982aecf5d9c4c4528386d64a0a9dfc54d277d5bbeb778988a4d34a3c4c1579783f226227aecf5d13315ee6bdc8982a50b4a144c94e73888639cababd75713355976b2e8992a35346a44c155fd83f226228c4d72123114396a3990e4a5934b244c457d7afae266a811d02313255c16b82899cada30a1cb68576da4665db296ac1f913115656aca8998a49b49344c15229a45225fa93ed13524f951c687f955cafb32f5c0e08bd4af975f2c4c1556d931e3434ab697d8a127424c2d9510f9b3a443c6cf53a1a67a03b2880cd192b1a3432830d06122014e3e695938f2af234bc9d0974522b237bca385419a832260aa7ccfb31f6253e47255699a7425d12987d30f23cd43c668890f0a6cb4d944be4ff3aabe59f2ad6c985248256b47d756c7ad8e3fccb4c4eff815a061c94752a3a5463bfc96a5443a49209caabdc4d324815ac6a378990a4eb1b8c93a55279332229ca934e999d32015478180912d613bd605093b6a18f06240bc9259130a48cc86392cf29863bd2803c1790416409a9d1d3a3200e55ec697553dac5e515a85bd3b3216d4efe7fb8553277e264274cce991d360284a9e5557aaae3eb48aecafb0b3e2bf2918c0b924614e367e891331a2e34b469396c7271a5a66abc94ef2d313f4eb9095b51ff54bc631392f0a1f7262436f90faace759cc4cc4f9f9f3e23446918d392cf953d604f81870096459ca7a97c8a3672fbc4c09303236548c69198fab2e764d3aa26c98128922844a26555594565112be6d4d722615e4602597909fdb535c7f65091a122263a754c98719063aa49cc97cca0bf417caaa54f9ac2259f2a0cc17f214d5b369d296cca017402c4c1528393264cf41b7928328313f568268fd522be53e47f18d012461413e7fa93752b3241d4a54904f2bde2ecc5e78be322d63a5c62a8b15254641348af8bcb17be417c8808c5127124df498791e71fc64c44626938b26d63f4c933967d29f23f549cc939f22ba55f462d4f55a09a3d52aeac04d2ba94ea67618ecd27b5579eaf389849f874ad49dd9762a593408450f9444a9e32eacba78ba89ea35bcca224eb3a09e57baad5c999115656aa848c7c921223e4ca05d401141a4f1a7cbc98f133222ac7cb4ef5a4f23bd4920510b9162442aae8c9990dce5742b4dc18926c249042529018a8e353cc6939665271a5234a77947125be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39bcb2e4e6998864ddc64191751306266c247951b20ea261cb45900b18a645cc9be8fcf17c61244bcb8993073a267492597bd2952456c81395131a16263c58a94732a66577c7d597a500ae012c7348e67176625f481d93db277e2f248af8bdf1fc6418c8308c4f189643bc9cf936b27323f647eb94831a0a25f4bcb8dad18865bcc0fc81f11976511c5f785e122163aa2990c9832f2e264c81382072586597423b9756af9751cc4c1899b090a5f24bcb89932a26263c81393c10922123c984839d269a439ca6c88b1215e5f2c4c29785133a492ca7a820d200e4c82a7ac39d130e437c38794512d961744b7157cbaf2e264c4c19513131e5f244cd934d11621214a3994d921ce409c9e0849126120e74be58e71040e53d4bb1898728e225f486f8e9d1cb2267492c890b28a25b2c2eb931b0bb654fa72cc99b2f2e264c26592811cb146ee4b991baaf935a7c0f8898313361214248947326125e5c4c9839d145a1bbc3739513130a027c0a8898f2f9639c4be489872782081ca388e9d29ea5d8c4be80572b6a39644ce92592ce63e7491e91f52e825704b6585d722173e148854f9da8e657d42248f9d1322535cb7992d69cb3260c4cd9309013e5e5c4c981512b6a261c10393c1090a12442479473073a132cb2e9257228242c4184970513224964b3995672e5a3e744588e5929ad4c260f88980a4ff5e5c4c9839d130649fc8b1922b25854c360f88980a0db3a844c2972b035e5cf2bd5d7ab20d94e3e9c7906caea75d4c83652dfa5be41b281ed03d20d9410ea579069208636c49869308ae5f4e6c8af972ea643495cad152f38c86196c86f903125e55a7e0fc8988a2875a648a15327a6da410468991439a5a400a805cbe32e853ac65d98fe6a7534ea4b5b8eb11f555e5ebcb900b133a25bc96a500b9306266c80591432f2e4c9c4cc8475087a5aa4b4f912f1ce64c82b4fc99903665a7c9b04e738722132c87b532792ea07e44c4500b9306266cbcb8485133225d40fc8988a2875e5c8a1899d12de4b528a1c99b2286260c9f684c9223a0e948a7979703f227a44c4897513325aa47d593f50132125c9b09152a2875e5c4c1899b090a26644ba81f913115db6105820d2ed94b367d5820b2ea9400ea579002ac6b4a9c87c941a9f472f5c5ea966f1e7551d6a599474ae2f081cb8b54199eae4f22bcbd6f31306266cbcb8999090a429cb9094191302027c841949312fa3e8c21296352d5250e41b78363131e42ac9668ffb0aa64efc4c88e672286402a966d5f5223947968dc91e507220e949664fa39f46181c96a4fa3ade63e8c4c0898313365e5c4cc8485292625f4a5c809f214e5194ada972103624c9c1b195df07224474afa8ffa9f47260c4cd979713321214a0c55f7abee57cc7d852319302155c7bf53cd840e4422aead5d513215db6baa8faaaa672bec57e963b2a6540de75e8ec12dcd402e1d3844909f13f4e7e99152a51f533c87b550f9dce5022afec17f2a5e2602986cdaf295a4c32bcbd7972bfa1bbc30396e2abfb57f40a789892a1e261c947900b130a1b9c86d528f9336543cafe94b9029e4a3c4c1809f131206244c39007090a124410f90370dce5db4ae493cd299e4dca81bc98513125bcc0d59445246644dc81b9230a4e749cc9b0528fabfa053c4c48983013e543c4c3928f130a1b9c86d55fdabfa07e47d15785a8e61214bc24fa39306027c4cd8fa32e42061c0bf897d130256d473995f52de63fea739d6f313063e8c4cd809f2a1e261c0c490072392261437390fd20424454a20923326965d54ac58fab09224fb28e4c983013e261c805849125ee06c407b52f7a76e56c497b4fa39306027c845899b2a1e261c803912f214e4a3ca39848f130a1b9cbc290e7133a42bc2669777254d543ea8795fc9eff3dfc4c0550f83f2543a885c62d2215543e4c1809f1336543ca59908b100a52e44c796ef2eb226147d195b123925bccafa817f1302061c4be9721288a39cc7fd871526c24efc2a9899d094a3da44c89729276d472688e923d09224edcb9d96f328893e8e4c1809f2dde261402a9027047a459aa87d50f130a1b9c38796f3204157fe26493ecaa1f543caff96ef2de63e8a7cec9812896442c86f4fa3930605fc4c0818712fa5c844cd809f1ce2511438a87130e2248cc4ce8fa302a23e74afa8e731ff65a6c2a9821f27ca26427cec98303123e7489a91c9279e42c48324f9d9f3a44727d1c98302fe26040c3897d2e42027c4cd95b527d63fec7d195f52a863e7691e821f09925a6aaffd6f32bfd3e8e1c88f032aea263aaffc9831336543c0bf8981030e25f404f94b92b6a1804b90976727d63fec7d086430c7a57d4aff8f0307224f6c768923cabff260c4cd817f1302061c4be809f297256d42fd9721131e55d488e960128e6124410f95fea29f0e448a755ff92fa52e4ada85fb0c025c844c790312aea5bac9ed95ff2479550eafa898302fe26049f695f70992550c86f550f9306266c04f8e71214e123c248950f1f465bbc7ce87152de651127cec99d1f3a450489a84eb215657b48904f9d933a594c7d784a52de651149198fc3254d3e8eb79860b0bf652e44c1899b013e39c4853848f2a1e53146f78fa3225e38348138cbb1c3a41b4bb38c5d1f3a1c547c194f5205a5d8c81e897d131e5234ada8e4b2c42260c4cd90a728e6) (ReplayFast.packedGroup 6 0x45cc9be930f26ee4e1c9c08be322d6313c877936b2f7e3414a3f94a9254641445d98bc917be4a44625939f273253ec680967d1a365bd4a7193912aae5cba7aacff518a645cc9be905517c645ac62790ef26d63f649bb91751f9e5efc682947f209a2f245ef929118964e7c9cc94fb1a0259f468d96f52c224e44b3d8f54a55f264c95796d09ed3383cbd550b7a16e392aaecd4b32406497a753d2331332590c38a91d31d4e57647b495bcab171daca0557879eb6502a991c6890c4a4b8293fd1b72ab957f602b973ca1a3536486f54939fee07747fd531f8dbe4c7a77fc9ed28b549169228984a4d31b7c83d824f13093f4e36f8985084a5342a05d40b131d5c26b219708ab774b9c4c355dda06e5772917c83f107a4204140899ca18b5a7c34396ef2842178486b55cd942a5082bcbc687284154564c885532a2959563879654aa2711b4b82569fad3e266421295132f2e264cb4f96b8aa275a7c4cc8983090a266a90dc309222e13fc8904ebb9332264c1a891d31d7647baab0c987093e12848479560ad3f5bccbcb899302a207e4b4f55d192d25742b4fc983013e2624bcb89932d3e51dc4cd839d23de260c90d89812a26261437390fd133a48acae68987099a4314917849121ed48bebcb8993073a260c92b8f39041a54bc81355cd93121b9c87e899d13025e5c4c9969f28ee266c1ce91ef27aa260c38794472b9a48bc1888991131e56ec84d897d1fa61d5c24892572c5a56242f097212e1d544e90d898113125e5c4c9969f13360e744c19513130e49a477f92b72e4225f424895b51ff657d4862911b2b5e28849ca9078aa27260c90d89811336544c24894931fa625f2a89d69f2f2e264c4cd839d2a264344ad755139306486c4c4979713265a7ca3b899b073a47bca8990c52bfa49fc4ce8969227957f6b9095fd26454316afa923caa27260c4c4979713265a7ca3b899b073a4f5485891ef12722884a8980f3213658b44c793b72d6e25f48b197af133a1c5491e94452bea0b942f290c4a4372624bcb89932d3e51dc4cd839d23de260c90d89850dce43f44ce9787299e562c92b8491089613e2bc3c98302fe2624bcb89932d3e51dc4cd839d23de511c8109787272a112c88e84912b12495a90dc98302fe2624bcb89932d3e51dc4cd839d23de486c8a9927f130e12444ce871512d24b24ad7844b24794c262eb96caa5ab26744c390770502506aaa3d5f50892551c4c8569faf2e264c0a896f32d3e260c96a818712fa05fc9848fd3af2e264c4cd839d1306027c7e995f522395a7eb4f9797132605448535077933a13341409076ad372614140969aa14f260c96a82251336061c4be8179031205fcb9093092f2e264c1ce95b5214e25a44ce91412ca64d847e596f312e63fecafa911b2242261c184913111b62642853d6f328e6260c4cd8485214e1bbca6c930925aa08940c3897d2b6a087c0bf97212a6e5e144ce8ffb27d6430486f9363130e5c4c266902124664b3aa9bd4731306266c24290a70dde439c85794d926124b54112818712fa56d410f818902fe5c844c28ffb27d6430486f8987217654dcabd9018a14f5bccbcb89931306544c4c7899b214e4d34458848528e6536496a821f044a12440c3897d02fe5c84984839d2f925e144ce924b2b6a44c49f581f9130e4d8ca209560a14f1b9cb7997c9930a5e5c4c9899b073a260c98492d52f9257d491e84852a26263ca3990a72ce608940c3897d2b6a087c248817f2e423e849f591c90c86443481889912dd60c249db8ecb26295f26112818712fa56d40bf97211ff5429e4c2898325aa087c4cd849102f20624bcb8993073a2674b29914124825524b9593b724ae132cb8252d5a5aa429aac5d2332b154b564c1809f2f2e264c0a892d4ab171c3cac552d5a5aa266cbcb97c92f26263abe4d7971336260c4c9839d26125f2424294732faa26744b4978521a659cc4c288b124d2409c4c393c124b2437cae0945123ea2524ab29281247a40c47fb95f52de63c92bead7971336260c4c9839d0922409cbea97cb2236083492b847726295f2e4c1899b2f2e264c1ce97c92f965f544b490270922123c4c38e71130a1c3c7378e6727b617f40fc96f3288d39be4c397971326266c4c1848f09225f24be5839d26125f544b48e71130a1c3c242947329ee409c9e09257262a39bc458963908ee48f2737d7971336260c4c9839d26125f24be5849124ae445c4c89315130e123cbea89691ce22614387848528e653dc81393c127e642bc73791f52c724e54a158f7511b64bcc0fc94469cdf39bc91e4e71a04e260c73882072282495cb079705272a5dcabeac9831336409cbcb89932f921214248848f28e6439c85797d5041a49a48039257130a5e14ad157d5a8e6260c4cd84852f92439c857934d1162536481393c12f2e264c9848491130e5f548dd898529ea1c3c1d996392eee42028ddc983278212442478e71040e450492b91baafab2564bea51bba52a58e4b8257cb9306266cbcb8993073a409cbe58969133a46ec88d820d08ee59728ddc98313361214be497971326544c4c7947323765f2c4b4899d073a492c990898529ee316c81393c11782124498489870e1e39a485793f31162437cb7981f928a2511c2e896ca9cd3260c4cd979713260e744ce9653090a383470e97ab1cd23a8426583af2eae)) (q (ReplayFast.packedGroup 6 0x52744c2809d0dd651ccb1390f7099a533c96c94470ba211dc932965ca23725a44ce899b13260e744b9911b2de65a7c4cd8993073a447437589872af62614bc7911f28421a4c8c497c902a2492c8a791b7247a594c9a6862712fa012ca4e91672e6a106c2468ee3033a06849ca9459276e3eac9e592972a725e0c8668e6509fa3ee29a6c1f11301486eb4f96470dd6266c4c9839d02a2486c4ce934d20de57d42258449088a10f44c8946f0d0243f47fd89852e42189c9a2949ca0df5bccb23899313360e74b4f911f0dd64d34b6e923d223a408c4c7921b133a054487e913d20f242544c28987272a48ccb9d973500a2012c4be86272f9241bc2f093db1c8e3b7c07e93d52c5a0c0c8659213215e56e276fc15106be0d4c8e44ef581da3bd40775053a36e4f6a9a6c1f11301486eb4f96470dd6266c4c9839d02a2486c9a6905328ee4f542398edf2d3e266c9a6978f28e6429c4c996470dd60e7491e97d728823d844c3865b25313b7e4c9815113360e74b23969f0dd6486c9a6905328ee4f548f790a728e65b7476f92b5130a47ac239947713360e74b4f923d2fae13242818987248256bc80d8f5328854d3690d899313360e740a8911d269a11cc9ea50a7a436266c4c9839d02a25a7cb2386eb214e414ca3b93d508e6266c4c9839d02a2492cb23969f0dd6486c853905328ee3ffc8db92b528e612dc8f490af23de3b7cbc78981247a5f5c2648503130e43144c292412b5e481c7a99420a14f26044cd8993073a429a90dc99313360e740a8921b27aa57344c384772f6d5b6eb6d9248ab9b5734b2396f32ecd57364c981511336486c1ce93d52b9a261c23b97b6ab9b264c0a8969f2c8e1bac4cd839d24965734739921b1ffe261493a94732dba5b2c91e81d91efe5ad44c74f7fabea4f5485894731efe20443fc977f12fa189cada97c908923d2a7bfd1db29b23dfc9d596b0a4eb5a7ca3996dd13365e3c241927f276e41fc9a280f8ad9726144c9815113360e7490d8fff23de5a7cb2386eb2b9a39cca3996dd2496132428184fd2f2a07c4b7990792e4a4e54781977f2b5e263c4be91db29b2189c4589130a4375a7cb2386eb2b9a39cca3996dd1336264c1ce8151249651dc1b5835f06ce5b648ed94d921ce263c45888b324365b2c93a97d12dde5ddcb1a56efad3e591c37594732dba266c4c9839d02a25bbc343957b29ea178479c521bad3e1baca3996dd1336264c1ce81512496261490d95f509ca112c224899128de3dfc4c392d52a06581c79c890b1f8e4b9c89c94429eff5bcc7bf521bad3e266cbc7947313260e740a8923d2fae486c4c389912cd6437ca3788d12de607c4a244e73ab9a266c4c9839d02a2492cb2390f71ce613348db8987269a399c8ff97669ccf266c9f2839d21ee1324739911d02a25a7c4c28e672bea2644a3796f327a63fea733c99b073a429a9a6c99b13260e7487b84cd130e05449258e73236e13248fa911d2d3e591c375835f21fe5b2c4c293b7088a4d3492084a52a9245fc8cb8e670d263fa489d85d127b54316b4f96470dd6266c4c9839d02a24312ae6c1f1130156bebc794732efe56bc4be848d2482406cae656cb9336264c1ce81512496591cb4f91f5099a4b644c396cb0ba25bba9a6c98501724d32bc9c99b087a5e4a9a6c9851f5e49049a65793899245eab75cf77083652729e9d7210c4e25f402580f9036e4edc92082b927a53aee861972cac8f591c2128998ac8f264c0a8899b073a26641b593d52d3e591c37486df28723aec4c2848324fe11dcb8a5647ac8e5bac4cd8993133205441ce836b23de5e4c241848109ca4b4475d96f32cce511c4ce92332c86495c24b941b237a490abc9d6b91325591eb75899b132626640a8839d06d647bc91e91d309fa2674b799666abc719fca2257259fee5c92b75d6eb132605444cd839d13320dac23b93d4aac348ccb2195612bc6591a8e4d1b71e715bae4c9899906d6266c1ce81512d3e5bac3a090cb2c0248f488e9715239251ccbc9899d12da4ce4be4978112fa189c9865793933647d44c9836b073a0544b4f84cd2496261c8db955d130a5e5c98492d8add7264c0a8899b073a26641b5969f2dd65e4c36f898521965c54aae8fd3236d5e4e0f88981132605444cd839d13320dacb7590cb247a4474b8a94732dba55744c296f328815bae4cd839d2393266c9ca923ca88751ccbc79420a03b1204bc79473099213349208987203a50829fcc99d133240ac9fc941aa1f3422495390f92c5e39fca215561930e12849249560a63f4c7c3438f3d0d915f26a39978f27b94d3610c9548accf599c83c521ba436264ab89c99b088a5c4aabdd4732f1e5e5ab89c99b09024472b64d4e924325c42a9cd2332a7153e6b8f8fe2ab1b3ecc725958d1a02345469893a329f255acb645785a46651aa814d029130154de9198277288d429e4cd844b223956f685e91c1212d3ede29f854b0f963eda75cc97d031a3ae2b68cdef298a392ca46903d2282257423f90b121313ceeb368f3aaad75a14ab5572fa92646e28c2c3152309555e800809f27b9538e818972ca3fb012c91391fd26754b1e9638fc92a2d5736ae69422a8d3400406894689dff39f49555561930e127cab0908f1dfd51ae4ce849b0d9e51ac9034f61899a3d82836d06d2d0551e60c6844728f1414683a974518a6) (q (ReplayFast.packedGroup 6 0x5234240947329a248e4b0e97bd1f5652cc1b7836b01d203aca548fbf131e342c6d58b152de65e94a238bc103e24a2482a898117de2eccba2968b1792314c5f192a122e645aca7d937d189e4c3c877948326d65efc8fd9135074e264469b904927b147eeb4f8999133648f4b2991fb24821a4c89693deaaf71b7cabd561d9332589cb2391c914465a7c4bb9339133657a44b7899d229e5e3ca3994d12472126cb7994470dd21b7cb0e804b20ce25f498686930c4e4f7a8e4c999084a5a7cb1391c9130a1b7cb799020a393266c8e483912c4e4b244cc95e909064bdca6891b71f563efca8594b92de65112a85c99b074e26442738391226a5a7cb23944f090651ccaae950b01ee52cc2589283131e015c02590ab10b648bc4be875727923d5c7d685912769513e3748607289d47269648999133657a424196272c8e5a7c91e84d5099a2674b79944521f652e4300898529a24722964c999084a5a7cb1396f320421b7c4c2944529724b244c38999133657a4241964729a207c44c09309226a0e441d395b1236e49fc74c91fd132203dca59898f12fa1f0c3ab80572c2a4d4c313972d27923e347fc53099332266caf4969f2c4e5bcc81086df130a5344a2294b909064c244cd89992bd248f48fa8cbb19065a7cb1396f320421b7c62e978f18822f044c2928920ea591ca2286011692120c9648b1525763acc5d98bc917ca5d0c629917326fa4c3cabe94d12f7a4e94be1930320c6313c877936b2f7e341495281f113022fbc95094fb1a02346c4c3968b1fc64c449cd93911fa2345c698913326ee45d49c0947f274637bc30585fb297251cc7078e1d2f32474c99d8f5d24fe42bc4be899d207a3b448708627277e2104a46885d10a6215c90893eb2c4a5f0431e93b51c961d947968de4a54b26644cd95e92d3e589cb7990210dbe2614a689647288a1804a5c92c9130e120cbc79473254a44d41ce8391074e56c4b2891b71f5649fc74c91fd132203dc4c08fbf296612c4941898f12fa1f1cb96875700ae06bc8d388a927921a4c8f28f571fee553c7b394db257a3eb2952c999133657a4b4f96272de6408436f898529a25114a5c84832612266c4cc95e9247a47d4b4f96272de6408436f898529a2591ca22860129724b244c3848309025e3ca39979923a64cec7ae927f215e127c952897d133a13448708faf11c2239442988571f823ec499f9211217a1d949da57999332266c4c294d109025a7cbc7947309625e642688ed124824f6c06980e3234e06dc349972127bd5e664c289991336120c9db91b71f5658749ed81af2f314c263509308aca3266c89a8391074e56c48db899101ee2364b0a5309a002266c91e93092ca153464cc835929a147eeb4f86df130a26644cd914f0992126c8fd9194abd3589c4cc96472d3e57a44b78a23133a4d0424d89850dbe5bcca235341933210949fa540f8d22503aaf4d6272d3e57a44c286df2de64082af4d5e91322266c88e83a5072244d4afc96272b625bcc4cc964713365a7c8109445259252e42fd86010c164d0474c94b306b24a0c4c791b723fa3eac42d80f712fa3efc02b972d0eae4ad4bbc92dd133a42f42c890490d621a8ca5b93192e663c147fb8f372d5a50aab13d6f32c4e48cc4cc964713365a7cbd7848109064fdc4bb896f0e624ce4be494432e42189c4be8425009606dc80e89850e1e533c3468e7d26e540764ce9233203a51aa9fbc99913365ebc24194732c4e48ccb23969f27ee1b7c38794cf0e36555483c96dd247a181c300839127525acc313897d00964584aef91cea753261c241969f0d1a47449a78ff127525e729fbc99913365ebc2418481246626149fb923d072256c48ab902506b2128421291d2a2af48cc38a964322ae475c73f92a6a7ef26144cc899b09061204919973b299a4edc9fb8987099a5b244ce53f793365ceca6692331332590c9ff5053a8660d6482957afac4e48cc4cc964713364474af493ed1322533ca6689852b625ebc4b7899d0936465c9fa91d71cfe46d2bd7c99b299e2614ad894cd29924cb4bd7898713360e441ce91351332591cb4f842528ce4fdca59836f236e263c85490ab2b9e5bdca5c96ad23fa3fdcb6dc97d0c4e55d2bd7d2331332590c8ab93f523ae39fc8da56bba9660d641b196bb2355589e0f88980a68326649a09023894249faa35c48128d54d564ce97ab2bb65bd27dec643131e5b847de4f2d8c4e261c6f38fb311da23c479686430d1e4d527ded0312815569e04880a12aa54d4e3ae8f7d26a558764cd91fb1f1346dc07b506781b6419a780c98f130240a43ab85530c863fec88688db1e025b847c493c90a765874ad388450f363ef2b63d39d2d8d446e4c28f77254e4904a74901901a6446abc2c6e9130a48ccbc28f77254e4f7c92094e92002406406b911b81b639e4bb1546da8da1c3c5119446a43725bc89e5647ade65a7cb23921b12d226744c989732672446cafa899b08960e74224899102a22604a379023131e4984222924b2ca61bac7fd94492e42189c4be809d009652744c2962722ce5d3cbd78987099a43dca2196db0d1a01a403695b327aa4abc181927aab670dacad957af930a437c4899244adb75b6cbd756279336591c90d89732d3e25a44ce89932672446c222839d2ca611244c8815108962604a3795f51ff65c84313897d0096) (ReplayFast.packedGroup 6 0x563eac78986aadb523c759905517c645ac62790ef26d65efc5d98bc917be4a44625939f273253ec6808ff518a645cc9be930f26ee4dfc9c08d0528fe44049d1956d2dea5a84b66563da63658f2998c207046d3df64cd84cd21ea43daaa2d54516593e3e7c78ffb27d63e847be9330a8cf519c0bf8981030e25f4b30836b296244d48f29203287a1094be984c70dce1bac4c29083048206c4078566186d652c48f284252fa6131c373898509424cdc1c5899aa963519c0bf94b1133542fe85f94af200659846d6937b2a765bb2a34d233049651a2863c715218d52c6a58946723ca480cb0091c5264a5b6c21e911cadb74794a3381891f5e5b6c4c286e72e9a5ae2b00c97f0c022604800975d13221124b00572fa88a496484151c5a3ca1bacbe95203ad3e027c0a892030dd21bac07681b52d7152c64c094672e4252c44bf9647013e47140a8873f2bea5cbaa58d6f323ca519c4c09721213e447290ad2151301519ea3391e529624794be94ec39d963b0c8bd5717849e03baa33d46701560dac8f29253084a5f4c26386e7130a5b6c102971713364aac9315467a3ca1bacbd2c4252d715c7ea548eb320aa5d146298be322d6313c9c4937d261e2ecc5e48bdf2522312c9c5936b2f7e59f4a7d9399273e52ac62e8c5b26221b94abe8fe3162a5c7aab8d7d9257255c2a34d445297203bab6dc36b23ca127c20b84c6a3cb12144cd52eb89f611fab1fd721200258faa95d52b130d5ed6bda925aaa3b48cc92b899d0e36496438a951d25d6473aad0c991087e3bec92d5657840a595aa8fc97d12fe547c7d695a1283d40364c992ad00aa4032b0dc15b0296267ab3dd67b25122612788d4a3294e195c78885c6a6e352a47598eb12016314c5f18bb3274a5f0c5e58bdf20c6313c9c4937d261e4ddc9c393812522312c9c5936b2f7e3414a3f910126e24c44a55939929f63404b7a93912736586c62d51b792fa012c00c917caad359b4ab455e58c9a5792811d445145641e2880cd0522014b364c392cf24864b32a64c9890bee1c84a224ef58dd657ae4cc842d2bd54256b238988add35bccb23962712ea5a7c375899b2dd2445484a90792efa48cc2fd8ef5223a4fb40f88391074a56c4a6794c91302408ca59836f096a0d644c791d7236e479407b8ff700965b6a811d023098d3bd6b4f86eb133651ccbc784b9090612cc77a898725ee03bc079900128d21b3ca104ef593365a7c3878715133a453c77a94692ab9589eb13842513313b9677291d6ac4f589cb23899b2d3e5e94a33897712de288c99c844b088a10f44c0935927f24b544c286df2de6511a96ad69f13362664241899d099a534496a90770502126c0cb82132af640629fcd7a528ce591c4b789772d3e4ce44cd9627088a10f4225898126b22674511899927ea126c4c286df2de6511a9acc99b133a13344cc969f24661cc481593592f92510c37a8e7d26894d66919899b133a13344cc935927ea590c9fc5467ade62664b139467130a5ef4a39969f13365e3c27584e509063b8436f97a52c8e4084aaa90790c0e1804ab089812dba570c79c5561a4665a7c36f89992ac2435c8e9943323a15ef6b4f9467130a1b7cbd2899b2f7a5aa48f98e832de64082741d6271336266491994cf0e363a0c8225467af4a589cb23899b29a247cca3384eb1d4e48644c096f32bea591cb4f94452972180490793db25e2524a90cd2192de6511290cc60103aa483a753c9991336519cb138ee109ca13acbd294d123e65a7c9198ea728b60744b7989811de64904afa93452926427c907546793325344bd296272bea591c4cd969f28ce5bcc90c944f288a52e4300844b1302414c89a8391074e56c4b0a8f88a0a7266c87b84d520a54866b13899b1332519c96e899d27ea127c1b197a529a248cc753921921ee0e448125219ae764edc90c92aaaf4b591cb4f89872f4a261436f96f328d95e964cd96272c8e5e944bb844b130210f4222896f133a5a7c99c89871332126c91c96e527ea51cc275957b24824d149ef869321f6035c8d357a5930e5a7cbd289850dbe1c3cb799020af7b5a7c4c2870f0dbe5bcc81057a5930e589c4cd94d11d4e5e942758ee121f652e4b799444a1f75a7c4cc899b2c4e112c4c0843d24824d1422489912bea51bcb798ffaa68b189c9a2912caf4b261ca688ea72de65114a5c899928720dbc6858cbb1906261cabe969f2c8e5344753944f162a523cbd2899b2c4e2f0482a928917662f245f2974325a64b744ce96f321f631748ba938106c65ef49d294450c022d24be1930320c631548b9937d261e520c30585fb131e59a470e8e0f207a5234a9d94b327ea127cb5c8dab2e1237bc9f2844b2556264469b898117de3f04b4592911fc6314498890ef189a4dac9cf97bf273253ecac68f730c524434780946f12fa0e448fe570988f6589a753d6271332591c4cd92330e1e1c54b218ea7133a4fd48e984eb09ca3b841b797092112263c77896692f2a53a41e080d701a65e3484c56279332591cb4f96272bd247244bb896f14464ce4212961d2a06261436f96f3288d540e4ce899b099a26648a7848309025a7c97b94d12472540c140849b2af643e48bf561d9976320cb4f899b2bd25e3c62093772392591c4bb9339130e55ec62e9175270226144cc96271446120c4b7899d229e54cc70e8e0f25be)))) (q (q (ReplayFast.packedGroup 6 0x1bec78594c329ca261c73c8e77022a40d4788c69d1e221a7aa7ecdef17822c540db949d049e134ca7e975301de39741e98d9c9cf726044bf8e7b2df615344c8897d061253f4ac34e7ba4023e849f58f1f1e621bec785898709a65c8cac38faf206a483473d8e770d3a5284a5190331e1e195a7a7c98112fe260c02b8055009606bcbb8898f1a1625f49a293df1a2a56942a6959b1a6248347c292011e9e3c848d28f65216d477e4b68977133a48ec4c9577bac4e12dcb744ebb80aa263c8ce81f11301505602a898f009625f43ab94b5282a40c47b78ebaab17430ca7b4e5d930e560cb458fd4a8e30e541c59470a0db0c24836569b8dde4492a76d4ed28ad4bae4c289e925ba552c4ba92eb03f24252975c98513d24b74aa5897312ea25fc9758f151322155c0f88980ac83112c2249640a5d726144f492dd2a9625a44b9897513264bac4cd969b1cba1114920958b2ef6459c0729152aef7112c4c0844913225dec8b3558b930a27a496e954b12d225cc4ba899325d6266c72e8445089226442258bef13025a6c8ad8dad1c3a2c54b618e0d2f56562cbbd949cab172d1c4bf89852512310c91b89871782560cb4581f919763f5272ece5d22395be64c9847f09fe4fba72ed54b12fe26144f492dd13364fb4266898712ea264c8a6896912e64bacb4d913507320e544c88e5d2e165be40f8847f1302140427d958b23be25f4b1896fd0c4e52e4a7c9038adf35be41ed83d701de59d40f889809cbb25fc4ba89931306454c92990011cba4f9ca0f8fab297217f4a7585b90b6a3f14b9e90b106223eb44c78801211a24b4b96558b93260e54b7c96752e16562ca5c89d92b2e43d2ac5d22724054bae4cd9793087a132422a970507964482b7dc5570a9e5bec4c0569b930a27a496e954b12ea264c4b9969b13064bac78a89912e4225fc4cd8969145a5bcc0f881b1035658044c0914d1f3625f4ac58589238a52e49e193589f372604b909587031a05ec7e584a52db6261c2668281254d562e4c789811ff62644814898312fe25f42c4875720724f749068f31125a24bc4828f21221a562ca0f8f9b281742c4a0594150ed63dbc7d6558b931e1e8cac58f3e9f3725fc2c48993130a566ca0f94b90df65cd4b43898701a6085caa4569b930a27a496e954b12e625d478a899112fe061c0bf897d13021534b4d8179130a27a496e954b031245044ba8993133625a4bc984c903560e54b82972b24ad5a6e0bf89812e4226149b08fcb2de65b6c4c382032d354baeb90897f130a27a496e954b12e625d44c985fd1e2a2644975818702fe25f44c0857f0a9a3df47cd898726c2462c7e591ff26714baeb90898513d24b74aa58975132625cc4c1897f0b0240e42fe899b145a5bcc0fc81f103565dccb0094471302481c9e1979b132245ec18492eaa84f4fac37d9200a0970ebc8255235abea45ea7cdc97f133643d4bc94f159326266c224830907323c529e1c97f13364b8487a91af0de64cac8bd4e4d87965c12998c999084a4b7696e8998aeeb25d44c983532eea43fc99b9330a9f35e6cb3a973ca673535cb6d4f7593221c3cbe98a2d12d225d49ac899b133a47147ba9775131e4ce448988ab29f20dac49d84252136131c4be849b09325aac3ab93371c9a4f0c0768f9b2d5e59d491a9426a9f35f4c4ba91c5131e22ac7e58969133a5dd44cd899112fe402ca7c973d2bfa0e54b85975f009649344be91911f56480c3ab912321621dc49e2500b933225a44ce899b12ea28b44c889850e1e4d647ba933920163dcc7e5891317de53e4225935b02fe44d49f695f92ab2198cb2692452cea545c8b3564d92fe454cb2690010df65c1cadf9166aab33d84aac942a9eeb1c3c4cd8f751ef24b5c325844b02fe4fb4b1c8f612ab34f04929500b933225d44b98a2d130a1c3c9ac91c518b625a44ce977517824b7c7068e1d291a36b44cd93391ee63f2cb3d81f129f244d48058c83099a4fb4afa92ab28925d443819558a9f35dd44cd9653223a492c9b092ab266e08dc10884772ec9402eb458b4712fe560ca548eb320aa402c5f1916b18aa45cc58a94f927064dac7ec8bb317922f7c94892d3270e3f3c8ad83952a664e94be18fe3262231349cf93991fae3414880947f27465bfca7d81f919754d66a5c815d288d5bfe4c78d0b2d0a5bfa99cc9912e9a07c4b6d574da9ae4274abb897cadb73fec46d91309e2b3c549f754f9a9523acc82a8be322d62ecc5e48bdf25223144877938b18b63134988957d29f14716188836720193f5664194a91d6641548058be322d631545d98bc917be4a44628938926fa4c3c969937f2702312c9c5936b2f7e3414a3f9101130a3174abe92a1274a3f52b00c44b213e2602b76c5fd2caa5dcc4c29755258553aea5c809524055d7ebcd838b2cea5cf2b30d66112fd44ee4bf898713324f04731820722765d7c4c285cb0b9e53ac4cc891521071fe49f953efa7de276498a5203932643fcb2c56cd933612441ca90acacc359844bf96cd2f154c9ea478eb320aa2f8c8b58c4f21de4dacbdf8bb317922f7c9488c4b273e4e64a7d8d011a2a3fd4629917326fa4c3c9bb917527023414a3f910127464d942db8b2f264d543ea8796e6a15b42b44cd54b19336533c87b55699336155c850899108924472af2d5e52ad159862c1978aad9b15d4b1ed63d12fd) (ReplayFast.packedGroup 6 0x4a2483a8b47162a55f4a478eb317662f245f2974318a645cc9d297c32606418c62790ef27064c3c9bb938727023f8c8308c4b273e4e14bdf8d0528fe44041b5898117de509c9cb897d29f6012c90591d91a0243aca8c815b02965bd4b3e916d1a6e3f84184950d08fd40fe6f7836b03e2260481f94272ea646ac4be503f98822f049449075168e2c54abe948f1d662ecc5e48be52e86314c8b993a52f864c0c8318c4f21de4e0c9879377270e4e047f1906118964e7c9c297bf1a0a51fc880898117de509c9cb897d29f6012c9058d01036e03c4a8c96f5004640fc8b655e3a662260c36f89851332530c241873d2e225c2c9db84d52bc657d491e55e39332530c241933113061b7c4c293b72e16503cb8892b9090225fcaf191ab12fa07c4ad255e389aa10f491e5711a662260c36f8985281e1ba44bf899929860dac2418e1d2e222644af1897d0b12153c8bb918f297242ccb4380ef276e11dcb8a50b3a81e25fc99889832e222644af1897d0b125c1c31381f1130155c6b4595711301463eaf1897d130e07c48c7510fa2b6443c4ce518fa662503ca61947313025bcca1355e3abc62664a6184832662260c37486df130a0dac905951900965c444c8940f12fe52e4300916501de36b48b1918f03e226028c7d33113061ba402586df130a4ae49448bc1162a3104a078b4712fe383c4cc81f9197610949689269049e2fbc0db8e5d2e42561c8c78def2ea543ae6918d2121d60b7416c961b249d578e4cc94c309064cc44c186e90dbe26141b5920b2a325c4469b92b90902109491d92d129a23eac8d590eb2bc607c44c055e3930e2664b21899d2662260c21281f919761b7c62e8c41178226149449075281e2d1c3748b152afa523c7598bb317922f94ba18c5322e6320c9be930f26ee4e1c9c0897f2b064e94be1930320c6313c877936b2f7e3414a3f8e0f2d163f8c8308c4b273e4e64a7d95e31bde5d4cb3e8dad12de5bcca2255e383f2477caf151ab809646aab88c1f919764cc44c186df18ba31045e08985251241d4a078b470dd22c54abe948f1d662ecc5e48be52e86314c8b98c8326fa4c3c9bb9387270225fc4c39583274a5f0c9819063189e43bc9b597bf1a0a51fc88093a31332530c95c836b09061204a398e0f084a48ec968899d207a590ca4697111b5a4eaca5c90b32d165bc47f1944520c225b46258def03e24e7c5f79399262253ec9cd8d011e9e4e44a13897d24165464b7a97532357561ca4e520b8172482aa13c9830c4e509a859c1f113015c4699889831332109491d899d281e25fc0fc860112de5bcca2252b99332105c24f92d0aae32664ab897d925725c4496854c3a98626642129438a9872664707940f12fe4cc44c186e903f232ec36f8c5d18822f044c2928920ea2d1c58a957d291e3acc5d98bc917ca5d0c629917303e22fbc8b58c4f21de4e0c98794c306d6264caff9377270e4e041b78d0b29060d641b196a1274a5f0c981929118964e7c9c297bf13024e5ca7d91011a02345469893a30c024cf481e899d216646ac9e796f7226a3e944c850b392fe264c30090b3131e1f24b3487cb0f861a046f789912992511438f89932a76263c6d5897f1c3a523485294171082256c89c8de7286a4f9c7258f072609530e99889830dbe26144cc842525b946ae9988983281e25fc4cc836b235549764c987fd24b957fe4b79325a5d62672811c97712de5eaa998d3310dbe2664a338993281e25fc30091e5133639ec811896f133a10949fa849703e22604a989153264a4d8495595fea04707e4a07897f1332519c4c993310c025bcc8114e7b933644d4419911d08922642998c99928ce264ca07897f0c0207e44c293311cf6530cb799444a98726648f294c31dea263c3599331297a519c4c9940f12fe266cb979135223a43dcb348425235650e2b97d2590e2a264c4bf8601286a505c420972f046e4dbc0c3968113015cbe91980ab266e5ceca9554c3a66226648f294bd28ce264ca07897f0c0207e44cd94c324661cb438a92592e5e4cdcb9d90f71d8e473aa61d3311332519c4c9940f12fe18040fc96f328895e561c784f89cf726144cc91e5133a126c21293f4a81f07e4b13533193324794a33899312de4cc44ce54bd93320d64a5e4f1b812a4b0aae2c9990baa483478e8f331f5a40c47ac942ca84f25fc4c085890a9a509cb3c56bba4661c54b9d94cd130e4edcb6451ab9326180499e91f523565aec2bd84d52e76261cae28f1b0b6a503aa7ed1e513061bac96889930c0207e48f289830dd61b7c91e94fd29a239ecb7994452e765334bca4e7ba4665bcca2254fda47a38748f2898317821ba458a86eb1c1e1b7c620848109064a243a18cbb2c4e25fc5a391df03e226045f794fd12de2674bd5849b099a48ec7e18dab0a06367472e54fd8e8632ec8f289830dbe31749448bc120ea1ba4abe8b15291e1bacb138b471d662ecc5e48be52e865344241897f2d424e94be1930320c631548b98c41189e43bc9c1930f26ee4e1c9c081f117de4a44625939f270a5efc682947f22024e8c4c0939729f634048ef8def0e7a1d0491e8e1d1c1e1204a3989931b5a0dac968923b093e267481e948d1e9e53f473d90010b1203c44be93b709a2561a73dd721132626044bf93df1cf6263c97a831127ce48047d093eb22424fbc78f8f651e62)) (q (ReplayFast.packedGroup 6 0x4f7c83d94830af644e44c08bef2cc64a446818c4b1a324e7c9c293972f7e53ec67f8cfb1a2a34449c787c9213256f4abf56c9a81e25fcab88993106634e44c88e1d105a44d476b81f919764cc44c186df18ba31045e08985251241d45a386e9162a55f4a478eb317662f245f2974318a645cc4cc94c30906477c7c294d12d424e94be1930320c6313c8779383261e5bcc3009445090251cc9bb93872702267438a96bb130e3214b64936b276e5efca908d0528fe3f04228923c9f8332144c38993133a54ec4c294d11b563174620898312fe383c4cc898117de4a44625939f273253ecb3e909f1f823b6424f95ad23a65c8cb68857b0f9256f276bc1f92662260c36f8985281e25fc4cc94c323be5bccab889930c025114a3994cd1dae126c4ce843d2a1244d491e55099326260c4bf9417107a42f442091392a124f7a99ac55726693b5e8ef81f919764cc44c186df18ba31045e08985251241d4a078b470dd22c54abe948f1d662ecc5e48be52e86314c8b9897f1332530c2418f8529a25a849d297c32606418c62790ef27064c3c9bb93872702539c68594832ae2264c8e996f30c025114a668edb1dae36ac24094731c1e4aacbc2953b0e2a3214a7e90b10f921f0c8908def03e2264469c8ef922822fbcaaf8bd52e3e3874ba954fdaae2264c99889831332530cb3b86df130a503c4bf8601279e44d4a7e4f85884a26628efc999084a4cc44c186af2e425bcc0fc940f12fe55c44c98601288a2664a6184810dbe26148ef86272eba25f44c8804b036e4904a6684411f0a44d491e4f8593224cc44c186df130a2664a61848124821104a6896f303f2503c4bf957113261804a228483282e50d47c291d32bb251d48908f771dee42f492d8fbf071e3eaa7c2c481248253342419643047e54aa8efc1f1130149764c9883124b955c6b79933113061ba44cc957125a2477c1b586df130a07e47c2804b28d24cc44c186e90dbe26144cc94c32ae25344241836b1f0a482c7d5838b2e221354025903f25a242bc91d91df257251cca07897f211e52e4397860123e24764bb096b70762093c72a90e1036e3ff4b9094570e02488a847d33113062664a6184810dd20dac36f898525725c448ef957125a248ec4ce903f1f0a012ca68848324163eac26a908f281e07e4a22946123b203b412781b72e42561c0148027087a49a44c08f3b1df640a48e154619302120c4c2836b24163eac1c584d5009612044bf815b029649a479d9461243a394476797bb0186093c0db97212b0e3a24814843d2f695eee025836b130a44dc07896c9033a0684bdd8ef32f6b5ed44c85461930a3ff489b96c9033a06840e48efb28c2267a7fec04b049e06dcac38e8903923bec9769461875a5182934c715090626149058fab09aa4b3a847c6e903f2423c93492cf01de1c547fe4f859f0a279c4be96792662260ca07897f0b1207e436f89850dd22664ab892d123be0dacb36923304965114a5c860101de5c1c9d58990acdb2664a6184812662260c36f898525725c444c0897d2cf2503c4bf854d27d63cec2c4947327be1bf481f957129a20dac241966d226e5c2c9db96f509aa515ab7ad6f512fd59b69988983281e25fc4be8589298651ccb3c93df2e2226042a693eb0dfa40fc37486df130a2664ab894d125a20dac2418481049e49040d784d32cda03bca2b94b9243a48027c2c97d2cf24cc44c1940f12fe162481f8999298655c491d899d0dd21b7c4c294d125a2477cb88836b090612040fc8f851e22092492084d3035e03bca5c94450e2a563c4c0854d2bc53c469988983281e25fc2c49679207e07e436f89992ae2477c1b581b7226e5c1c9198991288a52e430093aa9f0b4cc44c1940f12fe25f42c494c328e659e49ef903f0dbe26144cc957129a24b44b88836b09061204b8593b7049e092c26a81b700ae07c44c095a50a9a3e149f586fd2bca515cb7ad21d2d6e47c49005679a662260c313930ca07f4cc44c186e91332530cab892d10dbe2614b88836b28e6503c4bf92e7047e090481f804b12fa59e40f88980a07f06dc078972120025c8aab8c425133147c6a5c91f0a3bf2664212873d0e825c4499889830dbe2614374899929864ae41b58483090251cc0fc8cbb18822f049449075281e2d1c58a957d291e3acc5d98bc917ca5d0c629937718ba45cc9c3938112fe383c91d92d129a2477c4ce96a11bde25bc9d28e1d1b5a5f0c9819063189e43bc9c1930f2ae232149b597bf1a0a4404a3f903f03e226045f78fa3268a4a447f1909f18964c449cf939b27324e44a7d8d012dea3f064c08985130625fc7d791ab1f82084c4be85890a9a566cb3c92011f424fac7b28f1f206a3c2c90e81c71e215bd64c08e1d0906260c4bf84d32ea65bd4887858f21ea48f281fd28920ea2d1c58a957d291e3acc5d98bc917ca5d0c629917312fe5a849d297c32606418c62790ef27064c3c9bb9387270232149b597bf1a0a51fc880823f0492490426997532b1e26045f78fa325223f8c6259311273e4e6c9cc939129f63404b7a9519221e482c2c7897d0a9a189caf1d20127d64874b369456aae34cc44c18999298648ec4ce896f1b5a38748ef8def281e25fc24186e90dbe2614a6896a10e7a1d0495c848128e62f0462e8e0f03f232ecab895e3207e065c0ce81a124824aacba981f11882) (q (ReplayFast.packedGroup 6 0x267491997132ca64a3c8f284b30906260c8d4904b268a4ffcabd94cf1cfa40aa947d28f264941feb7981f92c8e41e2a68d4d112fe07e4b1354d1ade653444be854d20fe07e489296672c4e2674a1e92011eca424aa68d6f303f24494b33962729a226742a6943d24023d94849907fa8e6479483f5093884a5f4caf5943925d6264c4c7933d1062150484954d1ade64494a689789130651ccac75789ade6599c4ce9627224a012c21292332fa650e49fa92eb13264cf40739643092e5d74bc489871322266c8c3844928f2133475190a522f65cfc8db918d281244840f590b125fe0f1ca0e51b7a36e4f2c7d782e12dad5346b799667133a589c025842529a24794b5480a5030e264caff975d296226444cd918713fe525c8be558fade6599c4ce9627084a48cc9ee94212e424d140f5958f13265ae4968965b2c86261c973899b130e264c1b5804b21ea120c2668e41132254ac8d74e4193260c249d593ef01c2495c1dc917d1c82004cb0d558fa7ba4d14b90942118825bccb33899d2c4e449465d804b1c1e1094919975d2f1226444cd8e1d0892408cac796230d9e1b2ca678c5b17563bac953943928f245ec073973f29be4f2c7d782e12dad4a9e642842503e22fbc5e090752e8a314c8b9937d261e4ddc8ba9381268a3bac4c389910892404469c86292e422d1c4ce804b09061204b5e8be322d6313c877936b2f7e4404682947f254e474c24c96a129523acc5d98bc917be4a44625939f273253ec68097391cfa3ebc8a08fcd2abe4de484e94f31a1655aa953c4b101ce537c953558f930a4074aff54979336447411b83a3292d3b6e167961aa3070f3c1e99346a28751cc8bd504187ae0f6c07656bb82f20814813553b92fe155c870c99312fe20ccacf5119933a08ec1229656a51b25fcafa964108922644417928ca8971bbc7a8574992fe155cba4532592d24c92a6fd17d1d02459a79fc993075e0e2c98a53fb9306123c0c493faa9c72644a5a94e2a11b264434586a5211a3cfca6f50dd9322155ca3990dd2f92508c4c385df0d123ec446892b11f52512c2259118af9f266c22297ce9ee33dac7b890e0aa8b551459751dfa68e4f72a68c99923ca5e92998c9832a62061c8a957d9a26a44728e6c99111a2473298fd1f5099a4b644c385cb263d591e4c4962712ea591a77ec6eb1ea13b167658ec523dd4aa69548efd27f959beb3797d913013abe84597271d5e4eda937cb152afa49baa83cb2f2a0e2cb2b44c983012a5a22a9fc8012a7d530e4c180a50096061cbb19026aae3261c1019406a81f260c052818701ee08f4813554981a60884aa44f45930a260c75080952e56081cb9e81ad204d3d467a8899aa17f052c05e80eea2db0acc05393caaa8314fcaa050f19a0633ec68c90f0a64f093c0d780f0a6cb41d4a478eb317662f245f2974318a645cc5ef9063189e43bc9c1930f2522312c9cf93852f7e440468097391a625a649bb93872702520c9d19365264e2cb48b6936d226634b485f4f5d933210947ae57399a2e3454b9c8cfa9e13261405c8f08af4b5e944cc4f51933210947a88d0b131e3d14919940f12fe55c44c986011b562664a61848328e64cc44c186df130a4a245e086e9162a31045a38e0f03f232eca6896a123be126c14096772a765bcca2289771c3a5eacb5d81f120ea2d1c4c2957d291e3acc5d98bc917ca5d0c629937718ba45cc9c39381274a5f0c9819063189e43bc9c1930f2906320c9b597bf22024e8c4c3897f13022fbcacd968b25423974a7d95812bb634047df96950b1e3454846936d208234c469c8d1322855aee4c29289178221446cf81f113022fbc72e553ba466264c300896f2de651128efcf452466503c4bf9571132618040fc899d12de5bcca224f519e8a48cca07897f2ae2264c30089992662260c36f898503f2539c24d899d12de3d427a2d40f12fe55c44c986011b562664a61848309024cc44c186df18ba31045e08985251241d45a386e9162a55f4a478eb317662f245f2974318a645cc70781f919765bcc7a2944523be263ca73842d00aa126c250849f2c86267481e96a1190a54ecb5d93a526fa5f0c987930320c6313c877936b2f7e44048c18edb2b1e26045f7956d2cde4a447f18c4b26224e7c9cd9397272253ec8998fd11a02345ca628d311a5a41ac70e948d2ea6522c6f790131066264469c955f2719404e4c7836f085a264c4bf959b12fa404480993351321563eac7823f20f555b64c08bef2cde55b28c1c98f00aa26149208faf230606da7a2c985133225bc4ce849b1f8610947bb91d329d2035c88d51dfa81e25fcab889930c022664a618483090251cc99889830dbe26148ef8f450b1e20c43fe925d211a4f9c9da93cf13223fdcb20968f0eb642c40f581fd287e25f489093131dee53a424f91aaa3bf5bcc0fc940f12fe55c44c986012662260ca2289992986120c24094730dbe26148ef8ed71f0a505ca84899d09363f0c9ff83c12dcd3e1699889830dbe26144cc94c309023b5c92081f9197631746208bc1251241d4a078b470dd22c54abe948f1d662ecc5e48be52e86314c8b9897f0906477c7c294d12d424e94be1930320c6313c8779383261e5bccab889930c0251146d5947326ee4e1c9c08e0f105a20cc70e89911a725b2424d92391f86465ca7393ff240e036c05c8d0b2a42) (ReplayFast.packedGroup 6 0x582c826948d130631045f79029265e3f9c2c4959b2e364ddcba2967b27fa1d1c5e08c532f863ccc65d8bc926064dfc7d88be520c64a449c09685189e312ca40938927164df49b5930f2f7e3d8ca7d9399273e52ac62d93112e6a5614937576d87ae0f2c960846d28094106025918d00564104890521d933625d44c9839913220e744bf838b072a25cc4b4897d00964874bb692252e42061c0bd8181231a0634b7d89812de6427c7d091211f5a0f5c1e589872582568a912d76d243a25f4025899b12ea264c1c5839512e625a4912979b23ee0294aef90272f1e08da8fbc99b130e07e465d84cd190a264c8e2897d00960e6469b8991073a2d1c4bf838b072a44d470e8dad130631048fb90ff012603dcaef96a71cc2501c80f936703a62fba8fbc99b13260e2c1ca92c123ee5a1c1d9846d28094d9e4be925118b64ddc8ba9381131e4984a998b15291e3acc685915b25be4cf41a9836b21fe5a847068fbf01265a54bd5948d01ee4d9c82b8e611fce2f2c8bc974517ca584c629916b2e3645cc627937d21de4c3c9b5948329125efcb088f632cf653eca4a905eaf37266c4ba8993244a4284b79976d243a25f41cc899103e24b5cbcd8fad809625d44c9899b071649444c2870f214247144c7839913220e744bf8a2d13063eb4930868720024d1c07b90ff01764be47cc89212ce15e6e4cd897513264284b79804b071649444c28399072a0e7405295df1eea5e3c813522583e226027d6c9751326266c1c59251130a260c343870f073a25fc1ca9135145a507cbcb85b50b7224844828fad1f8a5cc49128faaa66325f40259001268e03dc80f8e6121fd5db64be899b12ea264c51689692eda4cc44c3979b03e22602bcdc99b12ea264c1ce897f0bfa28b4b7990a11efa5e6c80081f92ca95db60c3818113065e6c4c0533193364cc40f88980a66313341ce897f0bfa0e2c1ca91352de63df4bcd95372002260c9989027091e5db290ec97d226a266c4ba8993145a25a4a5c815d079a487407096092de64284bcd9447130648cc0c390272caa261c266933104165024b30c48f228159564cd897513260e644c8838b073a5954b30913f930a3f14961560983e2260290ec9751326266c5168969243a07c44c0521d879a2764a5c897d00960e744bf838b072a44d4b7990a11efa4d649f49001246603c49db89850e1e533c4c39409206e48742308463231a3eac9108e631cc2586c8d0d4571c92407aa48c04b1326456c6d689831dfa31049259491268e43d42fe8f7ca9235244759835f06d65a8470692a31eaa5eaa87ad16323ed4ab607b93b7099602e499e92ad06d6495c4c7899912d2412cb8290af049e463489493f29efb5bcc7be81f9288d4e8634386c90c4e42744be8f9929ee012c05285a527413df60fc8f7ca20b47748824f7d9efa2664b7990792cce591c4ba899d12fe264c4cd90f52342582497551a19efa5bccb338999234241e4b23897f133625d44c990f5133a48cca39913f22a2260c9ee942121ca189c379897d240246bc0258ff7132245b4a9451518e1e26144bf899b12ea264c87a96f3091e1244b2992412e56495c9f78309132246bc2ab978b0dee3f147d591512eae57d4a24513fade641e4b23897f1efa26644cd8975132643d4b33899d2466261c266913f2886260cb66848f247a57d422496412a5e51244c891472d12516ca8e950f1e75510e7be89992de641e4b23897f133625d44c990f5130e599c8d0923321ca510cbe492e70c4e187c9e597492a5246bc2ab8f231e3e4f9c8a390351eca1a7ca4f94a70e56171c7868728ae93510c4bf899321ea26744c384cd21ca5f2431392e70d165d24a94952b235d3a36746897d0096264c4ce8fdf27de448497183bd24ae58bc0fe8ee32c5245e4722926caa5325f40258993133a264422483091fbe4fbc89092e3077a495c231917d001a004c0fe899eae93264c7e283b32e9254a49f753cb9efa2664b79907913365f24313897d0096510c872964712ea264c4c39667133a1334a3991a12466029c2468ead279645e47fb8e4527ce48047b28f1f22ce26744cc8eeb1d024aac7d791411f9a5024890909d077a0ee41888319242e263cac589849efb266c7be91e5130651cc9ee9345035e07c45f78bc10c52189cb908c4128425bcc0fc9667133a41e465d94d1162a48cc83f8b4712fe10942418481203a5a744c28c5b251655ec366868d299e53c47598987190a2bf45d98eb117922f8c5ef916b2522313c62590ef273e4dac9cc97bf29f65d541b590f51ed24f9ca1a85572c822644184935512ea468cb2d847f243a54f27b4c99d22b625fc87a836b190a261c5a3928b1d661204b4e848317de2c544308e1d1b5a4d544c88d370aae451c5969457274a5794b178f552892422447c84b31ed14d564be830927de4b8c92b917d1cc203c2baaccbb190a479462081f117de260ca3993dd0c524d14240969d1fea314c8b9937d261e4ddc9bf93811a0a51fc68091012de6599c77589870906189c5e092df133a41e483f8b4712fe264c6d589752eba468c70789911a7237bc70e948d2eaa20c4aed954526aa3fccbd49392aeab25fca1a8e7d2eaa54aa7bed6f303f2599c4ce907920fe25fc975870f130e266ca678f7d132639ec9f6964127cd53460fc94d12de6266c83f897f2d36599c88a899321ea))))) (q (q (q (ReplayFast.packedGroup 6 0x49044bf972b24ae4fbca1e84cb1f564edc87f84a729d247c4bb9543da47a11a4b82521dad56266c4ba899312e628b44b48983243a50f4b7c8f7d297217f4b5a898f1e2a5ee44c293252f92189c4be92510996544c79f57b992e625d4516898313264874a1e96f92d563df4a5c96b5131e3c5439b85fd2f72266ca4884cb099a3d8498f898721be5c8431386870c96244c8b3897d24a256faa48c97312ea28b44c18993243a50f4b7c96ab1efa52e4b5a898f1e2a17f44cd8969292211b423593ef2d0e3cfc86e914322f60d7cbcb9413284246244be868d22ce4b8c746933dad4e515aa48c975132625cc4c181f92c8e2d1ca1e921d145a5be47be85fd25163accb5594b92d6a263c78a8b1524965ee40f88bef197607f40f58c4122b638746d689692922445c9f791f12e0a264469b8477267a0d7c1b58c5b0aae450ca7b96a11c1a5e5c9ee9421213a4bf4bd58c85178223448468f5522ba4e92a48c973145a3df42fe94b912ea260cbdc8e1d133625a4a4892452d7a2484bcb4f159336012c8ce897d1322189cbe48f14a48b5bcc4c19491088a427cbad96bd248a5d3c97654919326450c8909413079e43d44be56bd990a261c4c983b9077a2fbcb7989832bea1124222975b2b4a264469b96bd1782316c4be8fe129215be64b981f9287a4874b7989751326260cb55899b145a25a4bb896f92e62548ca0294470e1e4cc4bb6909f2e42459c7758efea66316244be97710b0240040fe81eb1336264c2368461231a11ac9f7917b07660ef41d7933124423eac2468ead228245e47438e8529d948860788e632442398472f91a1133d4cc62c497710b0240044ec835f21fe03dcb5393312bbe02dcbb49456a80b260c2c4897d2ee2160480081f103fa07ac4f48993297217742ef96b5268e03dc4c7933d06be0daca0294592eda450c236918d29ee4fbcbb28f3f26620ef4b5b8e63016e39844cf917d1c922644a2b926125ae59aaa91d1f5099a533c96c85cb288d5cc64c197710b0240040f896f31326266c919977326b217742e585df2d6a4d1c07b898f267a0dac126940521ba5cc48fa9522ae6311b44c989832de64d649a3836b267a5ad44c797710b02400407b85dd03e2266cb9890ff0176460a86ec99327de142c8905405abea112484f944925621adc7d494f72139460e4c1899b0612460c23b8991280a450c8bd9261215e53dc97c86a521b95cc67e38f3f227211dc48a859f22865cc4a1893f30d4a3e3ab7cd43d130616244be97710b025bcc4ba89932d56266c5168969130a5be49199359244e4944bb284cb2a270ebca8956f992e6266c4c1897513264874a1e9771130a5d6c99294730b1225f42c0900103f2591cb7996ab145a25a4b7c94b9268e0d7c956575bade6111421e909f24824bb6b909166adf351cc2c4897d0b1e5dc42c0857b200207f40f589e913265164b7c976d08da115422d918d27de0ebcb9a89d901e24bb49db848d1d5a3ebc00a9178adf307c44f489930996132426696f92e6a261c184831108da2764bad8991131e42bc24d93270aae58f47cd912921055db68909183281150f64ba897f03f2425290ec1f113015aaeb55921d133625d44c9839d226a50f4bb656ab83e22602bb6d76d133625d44c9839d12fe0e644c8921d0a9e34dc5a3838b072a44d44b9896925be28b4b7996ab130631042c486272b3659d4bdc941f27ba4b84be4909f297217fc3a387370bee24c44978921120a24b4b868f1f2d1a4bac8e28cbb2cca5c74991898f130e1d5c8e6935b2a8a3ec45f790291e16502ca998b15291e3accb3d8eb12e8a314c5d993a52f862f2c5f2916b189e4e249be930f13264714685898f2d0a4ddc9bf93812902456c6d6912124061154232970f01ee5cd405d8c5b286243bca4486391e6a4afab87d6850eae189c2c480931cb65c3c81d8bc122ce55cc9638bd5281a19043b39540ad575bccbb6921d133625d44c9839d12fe0e2c1ca8a2d2d564f9c7ba95f508965694b18915329d63df29f3d6ab133613acbc793e6ad5711b489a90b1243a266c4ba899307320c444c795152bea26443ab83cb07ae0f6cbb6839d12fe153c1c5839512d25aac7bad2eb2de6266c4ba8993073a25fc1cc8991243a153c9f68f7526555aae84d899112fe44d4273978f280a562496096ab1f564d74800941f216a3ca478e9414a7cf5db49f396f3133625d44c9839d12fe0e644c8921d0a9e0e2c1ca89732406448404a9661204e261c7318211040e03cc8a0836b091e402a9f3d6f3133625d44c9839d12fe0e644c8921d0a9e0e2c89a8973145a52e41ed935927ce4fa4a9891210b1659844c3870f227e4c6ab30d02722a6082cb30576da43a266c4ba8993073a25fc89a89732e4207c44c096f3213e5db4a5c83db2b364484b628982aedb5c844cd897513260e744bf8399132248742a78a2d2de606c4bb689871906410427392eb1eea5c742c48982aedb25cc4ba8993133606c41ce897f2de65c8484f8399132248742a7838b072a44d44b484cd2eda41048908c8508aa116c9b0960b130640a42c48703283d41064b98975132648744cd839d12fe5bccb90909f208247144c783991322153c89a91cd0eae342c5a3838b072a54cc58a948f1d6634dc8ad8e1d1b5a25a496f976d24065a1c8908fbf1d3e4cf41b5845508b65a847f28e0d26c2) (ReplayFast.packedGroup 6 0x5362a6ec9812de65a7c313899b225626442a9935d27da5e3ca398efd284640a4798910d229e48f489a8eb5073a264c9ee859129ba3e2cbbe8ffb11b64e8478b96dd21c65f3cadc94d9269e263ca598ebd00aa03d2a6ec9812d3e3bf4b79977d225626444cd978f28e6508c8148f31221a3fec46d8f1729ba420487197cf133247a4a6c8eaf2b6d5376b4f8efd13365e3ca398f17217a5f3ca6e8998af9f5a7c77e96f32efa266cbc7947328464e8489589912f9e4a0caf295572c1a5c629aec99b2d3e57d422589810c4e5bcc9ae4eb593360e744c98eb503e2260275ad69f1dfa266c89589910c4e5bcc2a98eb51ff6112c9f694732f1e466c9d092809d6b266c89589912d3e189c77e95f527da51ccbc793a123364a0475a519b896607e4b134eb5ad3e189c77e899b2bea4fb4a39978f27423c5cb6e96f3215e26649a789751d6a3b04bbe80f2a257266c1d3912aa69f5a7c4c086272de626649a78efd1336466cbc794232b765b742a990291ff657d4ab395d3073a0e947f88993219e1bc44ba89852b925534873519bad3e2604313919b1d1e4fb29a7d69f1302189ca3997ad23363a3eafa8e8ea6bb154c7fd5281ad3e266c22593ed2f1e51cc77e94232b765b74b79923d074a4a044c9914f215e26644ba90e72efa4d749a790cf1d5e2612ae9c99b229e574c91e5557a8e6120caab955ca0c73f8482850cb872a432abd0d16b2f42418abcac4d508925e52a22c1f928894bd64c78365085a4bd294dd0ad130a080c94d511793062674140899124ae5c041c484db222e0624bc54eb9ad3e25fc4c18ff70a9a25f4052804b1d71445e4c8899d222e53bcb82578b930648dc247899aabaf2f045e4524da49a3eaa821c99322b636b48214e9b9d363a8404a955cadf73b549ea4e7da482261491994cf0e3639f4775521da43a25fc98b9094a7e355649f855e1a8e657828d4d1e5235156ee34995baa5830d6424c84c6a3c3027c8f09530a6034c048be56ad9d6e5ab2755d2631d564b028eed1dd2f8a4f529d0c9831ea64f728efd1df13055916b028faaa337466c4cd4eeba4823ebc4c294cf1dd54a564ce9409252a1334b224e7fae2a4eda897c983266e44baaf0d4b32bc1556613d82771e8d551eb7990fcaddb01bc04e91b8a97f01bca5f55f1abea2864af84f5fa79e3d7c84b5119a002027c9704f47930a261c0fc89890e1e42b4b2396f320413c66b55899ca5f34be478c90c3285d4ce668097389ed717647b554eb815653aa96bd2d726714a1e9438992a8db42b4a3657c7af8e266290dd21b13115e5ebcb8982a27b44f44c45487a90e26627a1cf431e8d4c5e4c4944b0c0e41e2a31c9890e1e518a76ac399133557164c48985133a1c6c1475035930a261c10b90349ed73dacae24fbd8c963ef2a75c60129d559c6b388982a63f3bf498f51c5a38a264a836d06d13254ce699c8980a97f52fc4bf57c792e25f1aac4d58913255aeeb5d8982a097412c4ce5239a472266290dd6f324355b8e77e96e2af2f3bf4bcb513dade644f28a7d14f13353b4e7698ed4aedf48ccbb753efa7de264ab92d4b92e4951e620d9478accf599c4c45493abea524aae8d5d11331594eb29899aadb352ccb6c507dac8e41f2b13d62713113d1e7a39316a15b1b9c7a85325945a3d42883c9891dfa441a9f0cbc120a949260ae9346a8ef26042a694d71ff55f1e45997c69e4f4f747939420aa0f52e4a5985b101d94c5e98b950712fd3d4e2c08f5312fd52cea599477132552feb5680af297e49241c893e0ae0326141019552a8a72674a299409092e5c02ac4c3652d7d48764c4944b224958167319604ad5725d44c9899b2d564874ac4923d2bea112c4c096f3264a261c85696cd2f1e5a7c4bf952f2d12495c23b93eea64b562490e96ab13364c94bc790f6a64b25d4b55899b243a562491e8a2d13265bcc992870f26b2492c4b490f70922446499b96eca23311dc79f56ed88962604b7995f52d3e25fca97902708922644b2092d7088a3eac731821125563f2c99c897d009603dc0fc96ecab13562488c93251336533c265921d2d5625d44c98a2d223a112c22289812de64d64aa396b52496263c99b9721099a261ca6784c923ea5564325974d1f963ebc8a982371cfe1ae435d9345274156264cd84cd130e4c94a6784c909964874b558975132625cc516978f2d3e25fcac493ef06122644b7d95d7204e40040528095266e25f487f8fc50a9e47c4bc555d7899a261cbc7969f12fe264ca67958927de0c244c88311131e12448f29473099647d411093c12bae50ac2da85b9218653dcb79935924963eac98681f903e2155cb6d9447256644eaac4c4cd130e5e3cb4f897f09ca124426484ff24ae448418483cf07a626440fc96fb2b1217f4b799446a233266c26484cb243a25d44c989692232140c27e943d091e124492093b72cae097aa1ec99b264a533c90e96ab12ea264c516911d287a112cb7993592a8e4f54b909774a2335aac4ba899327de4464a1ec477223944664ba89932d564fbc1848991133613344c393250992132c90e8a2d12d2123cbc784912d3e44644bf943d012a409cb7dd7212df605fc0c39361231626044be96f31f964ce2a1ed69f12fe4edc92089931f5643fc25391f12ee6097a992d21d2d56266c4ba8993145a25a44c29325091e5e3c24896532d3e)) (q (ReplayFast.packedGroup 6 0x4fac9e08987213e460437b97d92a59461ea3389932be647948c3897512de266c4ce92eb1efa109480093f5092e07e4a23946d2e8e261cba892aaa8cf4794a338f192f49519ea3384252c4d519eb799467225e07e4781512f933607c44c096f328ce4c2c1b591e5084a4eac2638991225e5b0c24f84a1133a07e49f892592c664d8498b9253266e3aecbad9262a25f5bcca3391e5130a44bcafa974703f24082897c98506d6266c8f2842503e2260489296f328ce4c2c84d897d2a5e5694897899d03f243f2897d163258244ba8c3c9932be64fb6b7981f920f13c5e8f28f1727da266a78bc49b23ca4fd478b96c3258252cc1b78363131e444c4c8918724994fb622593ed208e13248da51f5a3ea266aa63d72712fa02940c394c6ae8f5d1c4cd4f3d83f21ad479e86bd131207c47be8980a3bf477cb4f52f5a5ea5a7aa3bd4772d3d548ea91969eaa8b5514b4f531fa63e5a7aa6ed4dd251954eea6e953aaeb75d6cb4f4f6b9ed65a7aa8fd4dd2a3d46768ce969e9d773aecb4f54c9a9925a7ab00d6012d3d5906b20969ea4bb4974b4f5215a42a5a7a84ad09526e155a6ab4969ea6cb42549b2969e9cbb425472e969e9fab42547ea54eba9d65a7a8f8d1f12d3d3d5684a8f54a46348c4b4f5115a22a5a7abe1d0952f85413684a904c9d674254759504fa12a413abd1d0952f45531ea63969eaebb5374bae5771aee25a7abb5d76b2d3d451ea6e91469caf395cb4f5707ae0e5a7a893d1272d3d567ea6e959ea827504cb4f56a1ad425a7a8b7d4dd22dd58deb1b969ea5174a2cb4f5583ab065a7aa97d52f2d3d54b6a6e952cab3b5374ace55a5ab4a5a7aa88d4dd2a21526ea4d969ea6db42549b65347a68e5a7a8dfd4dd237d427e84f969ea2ef53748bb4f03a22a5a7a89cd1392d3d444e889969eaaeb20d4b4f541fa9ba507a88cc82f2d3d42f62ab969eabef20c4b4f553590665a7ab93c54d2d3d3a662f3969eabe3163cb4f55f38c025a7a88fc5dd2d3d5ba62ff969eaefb17dcb4f56158bfa5a7aa5fc57b2d3d5ab62c5969e9d6f15e4b4f53e58b125a7aa49c5cb2d3d4806a6e9200a7d353749f4535da9ba45dabe8d69f28e62624a3690ad23ca1c3c4c989832f2e4d641b59346a257012c8b35333a9ba4cccb4f55d5ad3e3fdc2ab95d4acb3264c74d9658a24b512c8925351a6a2261a9a5d4b328e6109449a9438a24b5a7cb7981f922495dee1ca8491223946e64c9805106325a1a870d4dd21c2264a924d69f06d6492278cc9691e3156c689a91f5247945fe7d591f9017603d2772d4cd2e76533c4c293b71dca45fa870c7c721c15ecea6e969f20024cdcbd9941eadbb4764bbf8ec123f13d1eb4f94b90c0247b49a35317a3ca08da83ec36b2209589e8f296b89e2f47942635095a9ba2d1ab4fc97f29bb53740f88980a9bb53744ce899b2d3e07e44c490951e2e589c77e96f3222a25bc38d907d262e26147a394732dba56c48dc84e52ef64d2a8dcc1f9212a589c4c496f329ba26744b793172d3e3bf483e8f170e36261488a899b1e8e51ccb6e95b1237244ac91e97d1132210f49ae949312fa5c84025949c9e8f5bccb4f8f4727ca264475b897d0c4e154c0f88ffa9d6f07e478b899b131258cca6e899d0e2a261c38d8985212a25bcb7993172d3e3bf483e9627222a3d1c025809d1d6e5ab4ad894bf1fee44747fd84452e425272ad8cf47133644d41d395b12c2a03da7a3d5f529ba26744cd969f1e8e07e44c490951e2e3bf44ba96f3222a1c6c38f8721262e5df44c296e9269651cc48297ad223e57ccaf8973b2b623a64b93898f2a0254d4afb974d217a1a5488c957501ed4d2ea6e899d0e2a261c38d89852d3e3bf44ba96f32efa48cc4cd96dd2696422c78190e7131e42bc4ab9535223a48f49ed94cd04c640648eb9241091a4bda7a3c1f92c4d55d60259574a06f1c6c81b577b93125dec88e54dd933653742668f4709965a7caa58efd2de607e484a96272c8e41f490e922d1d3241c2916c1f1133653742668f472a9648b4b7989872d3e3bf426584c92d565df40fc96e313d2425488a921d0c1617ec74c90a92e4a5c84313897d013a012c8a793db1d4a52749db8445091a4512b92c99b29ba13344c38f472a9648b40f881f92d565a7cb7190950c1617ec77e96f32efa132c90e8e992152441cbbb9724a153263cb79899b2d3e0e9cad890a91322453c930897d0aa6189c7de93eaae4b5c94ad395bb22315c96b79969f1dfa425488a977d23725c94a498ffb27d65ba488f90c121a148b60f88980add31094b7454dda9ba48b4aac8f17ad3e262477e964727e35bcc81054dda9ba26240a794dd27e22622a6ec1f929ba3c5c4be809d00963ad2a6ed6472c4e4254a6e89871e2e25f404e969f1dfa266c895899123265bcc025911520fa40849a595dd2fa2594cab3946f2dda39f47fd972122cd5776b4f8efd13360e94ad895dd2a8e2612a6ecf1712fa53740fc96472c4e425404e969f1dfa266cb79921b243a51b4025907d130a03b4ad890f72fa251ccb6c911aa9bb07e478b897d229f02740258eb5ac8e5a7c77e96f3243a41f407b4f1783e23c5c0fc96469e2f2604b79969f0c4e266c89589910aa64d749f6978f28e63bf4a1190291e6244347fd88db27ba164478b96dd247a0e744c98eb5226a453cbbe94dd210242f4be789992116) (q (ReplayFast.packedGroup 6 0x409c24793511cfa55229f4cdab1c3a266c5f78981130e397437b97ab27d2438489a8991089248f2878cd0b2e4e261c64192a122de437c9b594fb1fae3d247a0966321224ce4bd390f12f555a264ce9233133627641e883d91e8a43fcb9d923d08d65022ab8d4b313363bf44c189812de654bca259325215a264c1b389d9131e55c44be9727289a5a247898ffb2566511492986f7133a4fa49008f45226a149429197b12ec955c64c2804b281e459a789d6e92efa512c4c98367131e2764a59899b215a3bf44c096f32e4e4854a268ffb2d12192431e92b321be5b847de8f1321622644ab8899d1e8a5a0aab8c99b13260e641b3898f06a652ccb798efd130654bca3390ad130a4c94b39844928e64fbc76190ff266e5b02b44c9812de6513490a89931dfa260ca9790ad130a261c91b9689091e43fcaf2838b09aa55c476692e327dd494e4c096f3130654bca2292330e2a49649299027130e123c052926b12fa4b3c90a95e5289953264c9899b1dfa260c4c096f32a5e42b44c2896903f2532489294b92dd21cbc84d8e9b12fa5c9c90a944d1ff653ac9d591c513221d5ca8a86490c7a4accb708f1310025dac9ea96af22224f1476295fcaed744d41c597b328e154564c097271ff6513490a899b1306261c101923728e61244247963f2bca545489a84e72a7e5daca0f5515933652e49d589910eae2604b938f25289a3a6c4c98fb527aa5abc92b847725f65454ad8971528ee40c494f95fd278953ae4c9898f00aa5cf41c596b49e07263c2149014a26f260c9199259226e03448134f1b8156025499b8ecb2a393a7e4c18e9f1d423c6aa88d7272a215c1eb7995f3288940de81b81f92e0d40de81b90ad28ce266478194eb0e361c3ca679306a9d707e4a75947328ce266485697072882518c87e92332e8e52c4afa9641088a5804225838b072a51249668f872bca260281bd0ad03f241e2a75d0ad132657cc9f65307932652e49838993133a261ca5c9233224a519c4cc90ad1e7e53ac81b93d52eca4c54b6c96052486083484480f7239e118c02180511ca25b4a81bd125072a40dc07983c92db25b9a983c99d24664494a338999215a0c444c795b9215e4c1cb0c904b07960f3c1d98469266e03cc27c8491206d5c1e4c490ad20414b8e23b923caa0b390cb4383bd2a09473e919870f299e473a781c1f91e055916b2295f3132652e4971946713063d1c89291ed13225c1c0f889812de6427c77e91a906d603b42128eab098d4b8ea3389831dfa07c44c081f927e24494b2295f313260daca5c862712fa012cb4391d908ee11b4971871b21962612971d46713063bf40f8898103f24fc4919862712fa4494b2294b92be6264c1b5977f133a4b8c94a5645a8ce260c77e93eca06f48cc9db8985299e40dcb2250cb93260dac8658e7eaaeb55d4a9f51eda97257cc8f693aa9d23260c77e8f7ca8a7495c8a09452a5b3260c4c392d929265e5a811c1f9197636acb79896f25be38744ba8e0f291a408c4ce897728ce260ca5f95f12f4e4f944be8f53162a57cc6208bc103e210940f581fd1d2211848c691ab1f921204a3c8ed321da587caff92c125ba264469b82b92c26342c42c885110aa4a2ca368c5b217a5a84a5a8eb3130e3214999967b2e86585a8d5d3e512fa4634895845508c2116c0fe97711dfa57ccbb981f92de640048a091ab2c5e4eb4a6f8985132251b4a919535217a261ca2b92cb27d13a460f88bef03fa519c4c1977103d610947a98efd2de657cc0fc944719765dcc6d58e1d12ea383c811896f133a25dca5f95f12f4e4f944be8b152002310423f929521623a44871961f2a8a5c84314912d2d3a50747ae977f2872474c4c28e6d09061264b2192e929e23f84b508c8521295076a3389832ee225bc4ce93e5200257cca59941d226a54d44c894df1dd65e4c2588f76aa8b519c4c195f1297e3bf4af9977312de5bcc0fc9447252a438c0fe81eb03e23d4c5e08cbb1c3a25d47079023133a5e9c9f2897d20023104aa290112696507489a8e991ff64facb598363246a4224a678fc2a46b12c427e9234ad67519c4c19771084a3d4c8008efd2b2a50e48e980f12d66120c27e96432b765adc4c38f3b28ad4d2e0f88bef03fa07ac212946713063d4c77e96f32be607e4a238cbb1b5638744ba8e0f204625bc4ce94bf2be25e9c9f2897d162a400462094b326964704b3b8f5d2efe5654a1c94231e86590c4c28e6d09061b2c4c38c851fc24ba45d58fa3212955165f784251b5625f458a89911a6e54d485e9029283a4fa47fd8fa129661bdc46d967b1eba5dfcaca9439130e32144c28c5b1cda120c7d1954520c5587e2128481031a51e487694391322263ca5995352c3d4b2e08b811325955d0e83a8bb317922f94ba18c5322e64df498797a1189e43bc9b597bf22024ddc9bf93811a0a51fc9d18bef20a253fc7c68cf519fe345469891b32f86479495150519eaa41448f2d3a51fc22bec0608afca8cf5bcca3389932be647948c38981133607e494d90791e06511c8a49233130e112cb21919f27ea5a44a438ee4a537461c4c09467132657cc8f28efd215a4c9494d8985288a261c38a8f171339461e4cd91871dfa519c4c991e52aee25f4b939271200247849ae964f2fb149c6a3389932be64c94a2290ad130a3bf48f292712ade519495b97212a5e) (ReplayFast.packedGroup 6 0x500c24d913522323ea44c296b5213a545ca5c964b22723df2b5fd6bf13255d8e4cc97631326263cb7990db2b4a25f483a92531e320d9c98591252efd494ebb189931332263c83a89812de640047be83111e320d9c985961520195d8e4cc90752be625d49f6552fa0ea4c94a9795f327d93e467c8923eaa5f436c4c096f32b4a25f4992912500960294a97907513264c2c4cd978f206e2614bb18236ae0b519c4cc96f303f2445286dc98321b64c96a338f191331436e4c196f321b6261481b899aa1b741d486d898328ce266483a96f3264a07e488a5325a64a2604b7989832a5e449483a899b206e5c14929972712fa0294813925903f24fc2929d4b313260d9c4c7898328ce41d4a8089812de640dc929952f133251247928ffb2bc248dc4c3864b2e9957864c98367131e0d7c4c194732bc2123cb6c8e9f256640c487f89871f9a4bec1c58203217653a4b819314ae0b264c1af899d1e8a43fc92b8f3f099611b4b82532593065bcc992903713354c964c096f3130654bc8929467133241d49928991217a5124792957100ae0154025898f12fa58dc3ab921513264c2c74d81f9204241e4919977d2dd2266c85a93d52d5e4bec23b9031247a4f1493596e1130d42d64be898f2c6e264c98589910eae260485e8f252892266489a9471256240047d490b5283e51dc8188f6f1e3a430c802557193025bcc9928991217a260c89290752ae240048bb899326165cf40fc90211d3a41d44c096f3217a40048bb89932616260c4cd838b1e363ed2992d3251ea207e4b798983224a519c4cc907520f24454a5c899301de0c248644f51ade6260ca33899920ea037c0fc91152756266a992d12520ea55c499290db01e54c96b79898328ce266483a80d503f244549d5899aaae3449486d80eca0eb41d4ab8899b264a3d448568efd24a657cca645075aae238740fc8cbb215a317477e8c4317de26149448bc120ea5d14629917328962c54abe948f1d662ecc5e48be522d6313c8779383261e4ddc9c393811306519c70689812de654bc9928f5126a225f4b939215289a3fec74595e517aa2f7c9488c4b273e4e14bdf91011a0a51fc9d19759131e342c7db96cd130e320c950958321be53ec9d29685267233ecbe18d311a223f8c696931120d64e6c9c894ae9f6f5d644c781f9197642b462e8efd18862fbc4c29289178241d4ba28c5322e6512c58a957d291e3acc5d98bc917ca45ac62790ef27064c3c9bb938727022604b798f51264a260ca97899b2ae24d444be944d242a3a2caf28bd517be4a44625939f270a5efc682947f1c3a519c70695f32e0e20147db9637246646fc2249135247a4cb4935898721e23ef442f8daaaeb32604b798efd28964c948568985130654bc4cd957126a225f4a2692151d165794b938ffb133a07e402a975928ba5c1cb1b91bf293a112489a84c92479517602a898328ce383470e899d133626149448bc1162a310c65d8bef1302264c6d696cd22b63974bd591c508f611c4a4e84c9247a0f34b82575980aa2604af2897d2e4e260ca338e0d1c3a26744cd898525122f0458a8c4319762fbc6869759132636b48ad96cd1cba5eac214916703d60c4423d8471293a06848d8945d201242fab66c993133a266c4c2898304060a0426682732d9a3a7cb1f9553222e495c8a3838b23e15d664c095e5130a260caf9970724665d6410184cd0df24b3abacc055130a2604b9389870dee480480090272eb208f48b351bfabe6260c8f091bf204e1bdc8744e8b93025bcc77e944b1ea24c948568985130654bc4cd957126a225f4a269215133a38740fc8cbb18ba310c5f79289178241d4ba28c5322e62c54abe948f1d662ecc5e48be522d6313c8779383261e4ddc9c3938128ce38342479237130e320c95095832d16437c9b594fb1fae4e9499c91011a0a5f0c698947f1fc64e8c988939b272244cc696906b295e01542109343036e264469b8e8b0342451468690bf2be65c1ca9a86f7237d42fe62e8bef20ea5d146299173162a2614abe948f1d662ecc5e48be522d6313c8779383261e320c9b5898125423f5c88094fb267234c44c3968b2b064e94be18fe326224e6c9c891331a5a41ac68092df291a26744c98dad22b642fc72e90432d2e4e749b68d2119e640ec7498e4f230a586ca8251459dfa260c4cd93430842512c02a848f2de654bc8568985088a4b148a282c32c6e264c8a693b701e2448c99b5637932254d4b1b54af933a263c6859685273a52bc83494ad26f6424480196a320b94246685898f25be52344ce97ab2086201484853519306012c052902701e208f48b35571933642b477e89852896260c4c096f32a5e4c947a894b32ae257ccb83925324664d444be80a5204e5a2488495d5131d4fa689a923ca213012c8b3823f1eee5baca4e900f22262642807c2b5201d57564c096f31dfa42b4a258f51264a260ca9795712e0e266caf9925303f232ec621898525122f0458a899d28ce38349a8897d014a409c10382032d1257541b0910928925604b9d93e8a6a32604b799727289a48544cd93251dfa42b47a895712be6494c4ce9707296638744c194671c1a2614944952f1782512c58a8c4303f232ec5f796891b564d444c3916f0dee437c7a48f4124025e9c8008e5d27d2409cbd5973b279a42429a8d233130a260c10192370df2)))) (q (q (ReplayFast.packedGroup 6 0x3fee7fd86a71e4a266ca3995a512fa22cc79f8f9112021f144c8844922d13cfe459930b1e7e50bca5995a92146534c9ea83b31f6224041ca8f9522fe5092a24d4bf28e626044cd9449217a59048b48990a89343cc83a94bf21b651cc4cd91252de64c2c8e2898f28923c947fd86a70d6e48fc2249168a01b1f144c7836721625bcc985912520195d8e48189992c8a266a879d569297e51cc4b997d2aad352fca3997d31e3252fca39898113365bccab490f3217a59048b48990aad341d4b79930b224a55a48e2898eaad32604a5f90db28e641d4b79930b2ad2197c35b86a70c3e266cb2291252ec63874ad2897d298248fc7b797ab2eb62614a978d0b06220d9cb5a90a3226a4274a9295aaaa5f54bc6208bef1302436cb7995a512fa52fca3997d3224a41d498597210c3e1a9c35b865f247e5d6c4c2928b1d664f84ba28c5326ee316c8b9938722b634dc4c8899b2c8a240c5e08dad1f52111421e95e52a362f545d98be3179245ac5ef8c4f252243bc6259383273e3f3c9c28fd929064464ad58feb1f623214b08948903f232ea88cc981297e436ca3997d32de6266cad2897d224a41d498597210c3e1a9c35b865f247e5d6ca5987f91246446487a909c9f5326148929075297e436c4cd964512065bccad2897d1f5256ac48994b321eb2614025912b0c76509487a80c923b13ea64cd94731fd63ec44c38fa9099a4ac489a917aaeb7266c025975b229a49427b7d23f20ea26047be94bf21b651ccbe9899b2c8a240cb7995a512fa3dbca808feb1f62261c7d484cd256244d487b4f6fa616449402594b3146a248c7b7922b21e948fe83a89811efa52fc86d94732fa6266cb2296f3261656944be899d247e22ac484950129663dbc9ea847722393dbeb229125226a0e2c958941f22ca3dbc4c2871b25f148fe83a89812de64c2c89294bf21b651ccbe9899b120656944be804b1f6248fc7d38fa925f6471c9588985226a4fbcbad8ec324a153064cd844922d155a64c094bf28e65bccab48ffaaec7383470789312c8952fea5f899920ea5d8c4c995f312ea4fb2bb1d4bf13323c64bb150a393024eac85193d5289244d4a605763a0ea5d8caf993ecaec75bcc83a90db2ec652fc83e95a512fa012cb7d923113223b5498a899aa27344e47935315a616264418493152966476c95a83532b7242bc4be844924b64ec423f81f903d607f474a90ff23f24084ae8899d077a463498055d1aba23c22918d763297e266483a96fb2966476c45894d913020d4c1af95b9215e5bcc985912521b656944be804b2a5e42f44cd923128923c944c3936320624cf4ae8890b130a494485d8fc7071613540fc93ed2272408497d942123aa4c54add96b728ad4cf6857804b130e267426696f326164494bbb904b23f2577c99e56fba0ea2604a5f89992de64c2cbb195b9224a436cad2897d00965bec4c890bd24c2266ca248f252f8a3ec488c89151216493abe2c9091226493e4ce898522c6493a88cc991217a3ea4958913522324f5489c92fb1ef941f698595b913322604459907d2f8a5bec4c890bd0f8a3e4448056fb86125beaa5fd4bf13355e9624b841725a1539eb0a90f4a97f52fcb2294e72a5e2604b7990db2b4a25f483a842500960dac78c92d12f4a120c240924928424f747be90e52b7606dc31494b90e8e58548f681eb1dde4764b6e89911d82093c1c591631d8a42f44c2902f23de5124be894992d6e39d4af282952b8a515a924c9812c8a3c64bd284810906109496890af06d65bcc86d95a512fa012c83a90011ea63d1c924934701e2599ca23976f1d822674b2195952472261490f90bd1ff618a49a286a52e9e50942cf80bb2ab644e290fc987099a25f4025899106120e6490f93ef1f565adc7318e6128ae45f4ad09586a9cf52fc4c096f321b641d4af994e712ea25bc4cd899d1efa5f4c1b5924909024d1ca23976f07aa4a5486d91ab130152febb190db20ea2604b7989932be6539c4b7899b1efa52fcaf881f92ee6511c97a84492cd25374235899123824a54a9a9254a5eb264caf9907513023df4811899aaec75d8c97a95eb29cf59144cd55eb932657cc6d5898f06de10b4a978c4113025bcc86d95a512fa41d45f7897512ee25bc70795eb29ce266c70e899d0906120424c84972f5640447be92392d42264469b8f532be207e44c28c5b295242f458a95db25d232eca368eb31ff64e944c38c850c522f047d18f54a5eb5d8c4c7836f085a2604b7990db2b4a25f402792f5202a0c448d882af20e63c6475f886110ca4ee2839d64513353afe4c096f321b656944be898f2ec610b4027836f062246c41558ebf2d4241d497a901528923fecb9081b720e60abca018629055a5a740fc8bc11a6e26447928d0d2712267482a899aa71328bcb3393592c2a5a1a82accbb2a5e31045f78ff518a64ddca548eb320aa2f8c8b58c4f27124e1c9c089812c0610b4b5c95e506220dbc83a96f32472261462d97d129e243bc6428bb327062f249878bdf29064a44625939f273253ecb3e871b0a124d64ac4567d990a54bc6208bef29523acc82a8be322d6313c877936b2f7e3fd4629938927064c3c8ad8e1d1c1e36b4b7990db2b4a41d44bc97ab12f63d54b3e94a3254658449d386572d2a1c649ac9286a80718a44c8899b2c8a25cc47e896d11fe23d4b01899d2772) (ReplayFast.packedGroup 6 0x5272a9dc98127ca4c94b8392332be65e3cb799037130a519c4cc90db2bea10a402a953b13224d0cb9494c7060e4fec89088f726165ceca6693ff293a42bc9b0942d1dda50ea9fdd037130a3be48a08179293954ee2148dab13024f9499297072be63bf4b799037130a519c4cc90db2bea2364a9a953b1c3a54c485896bb22423be48a08189091e4fec96292792d824964ac0899c9df3533477c527997823bf462181f919762604b7993e5264a40dc4c29289224a2c54a338e0d17de062424793fb246e4964773ce5d2f5545067d7914124823b9c93c899c9df348cc77c84552c922672985d5f511f648f489a959eaf1f4f9499291252de65e3c4c7930b2be64fb2985c99326164712bc7d6f327ca4c9481b912528ce436cafa978f2b72264488a899326160e6418491dd22424fbc80b906d133a07e48108f1b24b2431c8135115a7ca4c94af993ecab734f94a3389992de656e40fc9114ab73436cbc793e5264a519cadc90af2de640dc4c291252bea264c9859705092242ec4c392d7298625f285dd3e5264a5bcc81b898521b657d485d81f92d2655a481052d793264c2c4c090bd2b72266496b94d9121252cc400899d1d365c54bb5924b1f555c169f293252de6264c98594672b725c140fc93f0ae0b26049f29325224a519c4c990db217a42bcb799037130a2664afa92332bce55a4b9e804b12fa447489a839528e25a4c80089872a7e5daaab4c38b2ad15e3e4c096f327ca4c9481b8985224a436cafa978f2e0a264cbbb930b13224674931973caeef4f9499294672b7242bcb799037224a264c98593ab20da26740fc9777227a579c4c3979521fd4f960fc898113063bf49f293dd12fa012c4cd93772c8a436cb79911513263c648929021261648cca098985238a263cadc90af262a236c46892511f8e412c484890b22723ec29eed3dd13054c564c9899106124c2c1cc91dd275625f40259314a827260c77e937713025bcc88a89931e324c2c4cd964527ca504c4be804b21fa26441cc93ab2d6a441498a898ea1fb26044cd93772c8a383470e96f313063bf487e92df291a44544c9899d22b63c648838c85130e4f94a09897d224a2c5498590791b5a32ec62090db2bea2fbc46c88db11a259c46f7967b122653dc5e095b923d24eac8b1898f1a1a4ad469b91652d6a0c4494392852d7e516462d839503fa58ecb4a96a1077a5e8a78ccf1926ed59c646d88d12ce153dea59836729ee263ab22cf192c894dde9f2899b13063bf44c096f31332591421281f926ee2614811836b25a248e44ce896f145e599c9ac93ab2c2a47148ef8991131e4d148ce9716a04726044c1899b1332591477e90db2bea264caf990231ef94dde4c08983133626640fc84252c8a4f9477e96f3282625f49bb91f5299e511ca5c8a232c2a395c96c899309ce13541b592ef23dd4dde4c093e5282625f402590db13362664b2288f91bde10947078e1d18824ddc4c18efd2de62fbc65d917112de28bcb3389931b5a4d64b0a8f4723da395c1b592d12efe477c8e2968701de5b747939797132234dc24184812372024c3308629131e342c1818251224e0e2c8b18bc11f6632140f588d12a322f5ca788c5b23de40f484e91751cea3b24a46968527023f846908e4b2902413a8b8ccbb13024f94a09897d00962664212899b2c8a5bcc4ce91712fa60dacb2d97d12f4a3a44a5c886929cd5e96642899d133210944c0836b2472316c6208bef2f4a266cbe98481130e3e8c7fa8c5322e64df4987937722ea4e04b2d84832d4252a475993e117c645ac62790ef26d65efc682947f22b6387470790db2c8a23e4bd593e5282625f402589831dfa5bcc8008f532be23d1c0788b1525d254dc9d2904d2bae2f7c9488c4b273e4e64a7d93471b5a487c7cf88db2cf64254b4a97a928a54d1e4c0898306d64d1c4c3899d2de63bf47a39537133612041ea91ab281145c686d899b133259144c089831dfa57d44c995f320463df29f2c99b13063bf44c090db2bea51cc9f2917113325f4c21289931cae408c7be51719e324f9686d94732bea44749f291712be6264c4c1899b2c8a449477e89812de659d4b8589852f5a07e4a20570b93260e644c8913513024284a0f838b2972260cb8591c524a25cd4077898f12fa52cc87f86270eae3efc72d92e127d648349548f311e161bec819910d294a56ac34f9034af5b436cafa97aca7cb45c4af989931306266cb22912521b63e04a3995f520024f9435b94930d565dc44be9227130a5d0488e8399072a264498f898513025bcc88f93eb2ee24004af989932972449477e9507238a4d1c07b96a72bbe263c87f80bb2b563cac8989363285248cca2b531fa97259144cc91251dfa533c98f899d1fb603daba0c99b07165d02913d5f3132652e44cd92272e6a51c4ba0d74122f545c64c18efd27d94f7631393e527b955a6b9d923ca97f4fbc27e95e6a1b75bcc86d94bf2ad2264caf99171132241d44ba899b1332112497a5075aad2264caf9907527d945c68b88980aad352fca3989812de6436cab495f32c8226448b8d0bd22e25d72b20c99b089245a2ab4d4bf28e626044cd9569217a59048b48990aad355a4879907513025bcc98594bf28e65f4c86d95a512fa4494a24975b13365914bb1804b08fa3fec4c783672d6a10a4781913523622644157900d2771)) (q (ReplayFast.packedGroup 6 0x7e465d923d2ad247d44c8830927564fbc80b8ecb21425cf499b82070362409a8fad1f5131e36b44c9898525122c5470689991302236446d88d1213652cc8ad96731f624a4c26a898722963fe2949d73d2bfa012c94994d6a2b72fbc4c0915b1339426e8fa898f1b5a264c4c29289162a2fbc4c0909b23de5abc762897d2bfa1d5ca6b88ab278a4a7c282915ba2b613347735569aad25474a9d8dad13265e3c5e08efd188607e465d89812de64f949929037130a4a248928b1528ce383486d95f517de38747e65569a4665474a9d89932f1e3bf44c096f327ca4c9481b912521b657d446c95691322261c18493ab0e2a4fbc8508f45133948cea8e898121b657d49f29325224a5bcc81b89852f1e3bf4a9d89931fee52e44ec9445246649e44c8839906124fbca65911322425cec46788d72ad2261c38a899d297e0ecc92b933709224554b5d82b105663ebc4be8fcb2f99532ea9d899324f226441cc830927de4f9499296f329725114a8e978f1dfa40dc86d95f5247a55a427f94caa4f326049f293252de652e4a22951d2a7636b44c9978f17823bf462181f9197640dc4c29289224a2c54a338e0d21b657d45f788d91c3a49e47e6d5692283261c38a899d2f56456c72e5279a1b6260470e88d927ca4c94b7994b9288a5474a9d8dad13265e3c77e9037130a57d489a83db079a54c48908d9d2d7649e48a0551daa76264c4c093e5264a436cafa96f32a3a264446c8fcd29725114a668ef9247a0f6c8904fcda1b62604a8e89911c3a23646f78d371f9a57d49f29467264a4494b799037130a5e3c77e953b13263fdc6d68bc1188607e465d8e0d133247144c78d0b2cde48f489a838b072a5cf4afe804b12fa1d5ca6b8fc51f2e2674a59965908aa39327e2c985264a4494a3389992ce652cc4008e9b2aba3f14bd989872e030a04b8054d792fa2604a6b910d2b2240a27e2c04b12fa1d5c992912528ce266474d955d1f564004a988fc52e6654fca0f872f29ae547c4848f70aa333674a8c83c91d3559beb37898525122c54abe948f1d662ecc5e48c5d17de260426884d309925cf44c38c8325422674ba9804b2b0653ec7ea897d26ca4eccb569574aa3b54ec4c9978f1dfa5bcc9f29325206e261489290db2bea0e6418493ef2a3a44aca5c93ab21423a84103973d0362409a895d3e5264a436cb799445299a444aa8ed53b13260e6418493ef27ca4c9486d95f52de602ac04a90a1275652e4a2294cd2a3942864c990ff1d9648f27fbcff72e4e42f4850897d13220294025818722560c2475c901f293a503c0d0819d27ae393c76d553baf1e3bf44c096f327ca4c9481b89852a76497ca9a95f32e4e3ae44be92412f2157cea9d978f2a6a0e6492f93e5264a5c1c77e96f3206e436cafa95f32ad3261410192332ad248f4bbd926b276e49caaf9d53b2f1e54d41cc925f27ca4c94b8395f32de640dc4c2946721b657d44c38715133a5a2c47b88fb2ad24d0c920972b21fe45bcbc8897ca2df26648b78fc50fea3eac99b942d092251f4bc353439332062424793432d9e51e44c7968f12fa2014be394011eb645bab45d78f03f232ec4c096f327ca4c9481b89852512449458a957d291e3acc5d98bc117923bf46218bef18ba4a84a7d8c83130e5a2cac193a52f863f8c988939b272244cc758974518a645cc5f2916b189e43bc9c1930f25a64e1c9c0936b1fae3414a3f91011a025ce4b8387152a7654d48458d3921b657d44ce830922421184231839924662614a338e0d1c3a55a491e97ab09f613fca7995e72cfe348c69090ff08365b7c16b935f276e586c0d09196a1170c2492f898127ca4c94b8395f32de640dc4c290db2bea23643d391212a625aec8a08189091e454aa9ad25f13024f9499297072be65bcc81b8985224a3bf4a33899921b657d44c888d92a6a55a4a9896bb211644848a08189091e454a845d53521620c441f183e1211657f484d955d20b621dc4be87632832567292fc98127ca4c94b8390db2bea533477c91131322236489083dd2479444eafa8399247954ee9f293252e0e57ccbc794671332436cafa8dab2a76263c4029113132234e492f948322ce533477c912121624fa49e754839bde07e465d89812de64f94992903718ba2fbc4c29289224a2c54abe948f1d663ac4ba28efd1886314c8b98bb317822f245f2916b189e43bc9c1930f25a64e1c9c08d0b2906263cb8395f328ce383486d95f50312123c75c841b2dbe403c91b897d130e320c95095832d161c548b7936b29f63f5c9d2899d25be3d04b318d012e724404be191592bb633ec6988fe32b263444b4c931126d234b49cd92e527225b1c7ee5167a4be54ec4c793e528ce26644029113132226049929707246657ccbc796f3206e261486d95f522ce5c840bc8187228225f4890972721623e849f5959f212e57dc7b592011d6e526c871960ea2cf5bcc9f29325206e261492094671332201488989912e0e48cc77e90db2bea459c895913712fa2674b9592c3247a26141d1838f2aa24ffa961c9812e4e4f949929707246657cc77e96f3206e2614b9d926b130e45bc7e293372585497ea9d898f27ca519c4cc8805222626444c093252e0e48ccaf996f3206e261486d95f511f6497c92e97c7212e3d7c89a90af12ae3d6491e899d1eee13344c3951112fa012c0c396eb201e) (q (ReplayFast.packedGroup 4 0x26049f2926321b65e3cafa927d23c1498e86d95f52f1e264c931899128e645a2931d3e52f1e3cf4a3989812de64c9481b898521b657d493194b928ce49f4a9892b6a8cf26049f293251326498c0ae946729722f0465d96f3288a436c46c8dad2f1e387479e8c43206e26149449125162a38345f79140a4c7436c4c9978f28e657d4931898127ca4c948929467238a263c86d88d1217a264cb799037130a2664b9e9293115644743d293ab29665cb288ed0db2f1e51ccafa911d13024f94992912528ce47144c789992de640dc4c28993217a436c4689293115657f4b9e978f1e7a51cc1ca9135200a52cc7a68e9b2aba5dac80089872e665c8491b5135a26a26049f29325224a519c8e2898f2de640dc4c289932e7a012c4be8757133242f486d88d1252622ac7bd978f1e7a51cc499892529c65d2c8588f9321fe02540d896c0a1ff264c1ca91352de640dc4c2912521fe51c49018fab1c8654c41db872f286d5e3e4c096f327ca4c9481b89852512449458a94671c1a436cafa8bef2f1e07e477e8cbb18862f04a9d89931b5a3fdc91991c5131e387491e913507320e2c1ca89912e7a57f4a8c88d911a24a4c7e2899d2f563d14b808e5ca47b38744c093e5264a4494a9d94672466471486d95f52de640dc4c2978f1dfa264c7fb8bc11886) (ReplayFast.packedGroup 1 0x4f940fc8988a7cb07c44cd898127ca4c9486d96f3206e2614bc794731f023cf493197072bea55dcb1992b722a625f44c3972126c25c9c7e59130abeb)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000100001000000000100020000000000001102020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000100001000000000100020000000000001102020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000100001000000000100020000000000001102020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 49, 56, 60, 113, 128, 168, 188, 252] 0x1000000000000000100001000000000100020000000000001102020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
