import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc157b2f4)) (leaf 0x15224444885)) (.fork (.fork (leaf 0xca15424845) (leaf 0x118e2a26c)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xed5d3254)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x15369f28e)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd8daa248)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13d8ca)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x101dfc260)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x15787e)) (leaf 0x1722dc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xced96242)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124e42482)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xf75e725a)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x16c6d129c)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x12781e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x13be70280)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10ce12422)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 68 [66, 72, 84] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 11 5 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xc7d8830e)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11ee3646a)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x12c828)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15e6b5294)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xdcdb2362)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x133e604be)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x107607262)) (leaf 0x1f23846c899)) (.fork (leaf 0x1f21e43a869) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd45a1246)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a64d276)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xfbdf03de)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x153876)) (leaf 0xe21a428849)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xe75c738c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x112e1e26a)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xbb56f2dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 6 6 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 31 5 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 49 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 12 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 28 2 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xc3d802fe)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11c63126e)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xf05d93b0)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1576a7290)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xdadae24a)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xb215424819) (leaf 0x130e5a4b2)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x105603262)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x2b7)) (leaf 0x1822fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xd1d9c336)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x128649276)) (leaf 0x1e23b468871))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf95eb3d4)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x173ee02a0)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x128820)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xea19431825) (leaf 0x14267d284)) (leaf 0x1fe3ec6f87f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10f617268)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 5 5 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 12 2 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 36 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(start h 3 (by decide))⟩,(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xcb58f240)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121e3c272)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf4de23c2)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1656c3298)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xdf5b724c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13766727e)) (leaf 0x1fa3ec7a8bd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10a60d264)) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd65a5246)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12c6514a0)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xfe5f525e)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x181efc5f6)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xea5cd252)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14d69328a)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11562326a)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3105209411021441004) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 19 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 10 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 28 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc257d23c)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0xca13422805) (leaf 0x11a62d26e)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12b826)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x1546a1540)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd9dac248)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12fe584ae)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x103e00260)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x158900)) (leaf 0x1822f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd0599244)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x126e46274)) (leaf 0x1e23bc76871))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf85e925a)) (leaf 0x1d234464849)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x16fed829e)) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe2dbe24e)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13f6774ec)) (leaf 0x1fa3745e87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10de14426)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 5 2 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [86, 88, 94, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 9 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xc958b240)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11fe3846e)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf3de03be)) (leaf 0x1822f45c8a1)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x161ebc296)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x12689c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x134e624c2)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x108e0a264)) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd55a3246)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12b64f278)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfcdf23e2)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x154878)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14585a)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x113e2043e)) (leaf 0x1d638c51863)) (.fork (leaf 0x14624c42883) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 7 2 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 35 2 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xc5d84306)) (leaf 0x19a24446885)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11de34466)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf15db3b4)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x15aeae55a)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xdbdb035e)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13e8cc)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x106605262)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x2bf)) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd2d9e33a)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xe214426849) (leaf 0x12964b276)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xfadee3da)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x152874)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xe5dc4386)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x145683286)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11161b268)) (leaf 0x1c2364688a1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 6 2 (by decide))⟩,(up h 70 [72, 66, 102] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 48 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(start h 7 (by decide))⟩,(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xccd92242)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x13a844)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf5de43c6)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x168eca29a)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xe05b924c)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1408d0)) (leaf 0x1fa3ec5e87d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x10be10266)) (leaf 0x1fa3846e89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xd7da8248)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12d6534a4)) (leaf 0x3ec3e07b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1005f925e)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1857032aa)) (leaf 0x1d232454889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12a8a4)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x15069928c)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x116e2626c)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12e23c43883) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 8 2 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 35 6 (by decide))⟩,(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x11e88c)) (leaf 0x19226444885)) (.fork (.fork (leaf 0xca12422805) (leaf 0x1378be)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xee5d5254)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x153ea053e)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xd95ab248)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12f6574ac)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x102dfe260)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x18c7112ae)) (leaf 0x1e23a4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x122814)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x125e44274)) (leaf 0x1fe3bc5786f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xf7de825a)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14f86e)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe1dbc24e)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13e6754e8)) (leaf 0x1fa3b46e8bd))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x10d613424)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1fa1f43d875) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 36 3 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 14 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x120810)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11f63746c)) (leaf 0x1fa3b47586d))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf35df258)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14b866)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xdd5b3364)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1346614c0)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1328b4)) (leaf 0x1c23644c859)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd4da2246)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x13c848)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfc5f13e0)) (leaf 0x1131cb)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x17def42a6)) (leaf 0xe21b42884d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14968b288)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11361f43c)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x14622c42883) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [117, 126, 54] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 12 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 10 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 21 6 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 28 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xc4581300)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11d633270)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xf0dda3b2)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x157ea8290)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xdb5af35c)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xf216424819) (leaf 0x13165b4b4)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x105e04262)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x2bb)) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd259d338)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128e4a276)) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfa5ed25c)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x176ee62a2)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe55c3250)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x143856)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110619268)) (leaf 0x1c237c688a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 12 3 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 36 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(start h 5 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 15 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x121812)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x122e3e272)) (leaf 0x3d83c0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf55e33c4)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x14d86a)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdfdb824c)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13866927e)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x133836)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x124898)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12ce524a2)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xff5f725e)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1558fa)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xeb5cf252)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1468dc)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x13683c)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 32 6 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc357f2fc)) (leaf 0x19222442809)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11b62f26e)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xefdd8256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1488e0)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12581a)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1306594b0)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1318b2)) (leaf 0x1c23646b8c9)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x2b3)) (leaf 0x1f23dc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd159b244)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13b8c6)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1508f0)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe3dc024e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1428d4)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10e615428)) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfe1ec3785f) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 68 [66, 100, 4] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(start h 1 (by decide))⟩,(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 9 4 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xca58d240)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x120e3a272)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf45e13c0)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x14c868)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13f8ce)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x10960b264)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xd5da4246)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12be5049e)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12f8ae)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1816fb2a8)) (leaf 0x1fe37c3f85f)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xe95cb252)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14c69128a)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x114621440)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14621441803) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 7 4 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 19 4 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 35 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc6d8630a)) (leaf 0x11e22c4380f)) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e635468)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x14a864)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xdc5b1360)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13365f4bc)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x106e06262)) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43b875) (leaf 0x2023fc7e8fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x123896)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xe214424811) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xfb5ef3dc)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x17a6ed2a4)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe6dc6250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13583a)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 6 4 (by decide))⟩,(up h 71 [69, 67, 7] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 31 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 12 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xcdd94242)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xba1442684b) (leaf 0x124641274)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x12d8aa)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14e86c)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xe0dba24c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13ae6e280)) (leaf 0x1fa3d4768bd))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x10c611420)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xd85a9248)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12de544a6)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1308b0)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x188f0a2ac)) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xecdd2254)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14785e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x117e2826c)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14e25c47887) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 35 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11e80c)) (leaf 0x15226444885)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x13783e)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xeddd4254)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x153ea028e)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xd8daa352)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12f65727a)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1025fd260)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1578fe)) (leaf 0x1822e4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xcf597242)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x125643274)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf75e73cc)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x16ced229c)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12789e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x13be704de)) (leaf 0x1fa3d45e87d))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x10d613266)) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 11 5 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [84, 88, 92, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc8589310)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11f637270)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x12c8a8)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x15eeb6294)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xdd5b324a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13466127c)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x10760740c)) (leaf 0x1f23846c859)) (.fork (leaf 0x1f21e43a859) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd45a1340)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12a64d498)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xfc5f125c)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1538f6)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x148e8a288)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11361f26a)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14621c42883) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 6 7 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 49 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 12 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 10 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 21 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 28 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0xc458123c)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x138840)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf0dda256)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1576a754c)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xdb5af24a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13165b27a)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x105603404)) (leaf 0x1c23646a8c9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x2b9)) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd259d244)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x128649490)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12e8ac)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x151872)) (leaf 0x620b414825)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1288a0)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x142e7e284)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10fe18268)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(inc h 5 6 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 36 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(start h 4 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 9 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xcbd90240)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12263d272)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf55e3258)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x165ec4298)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xdf5b736c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x137e6827e)) (leaf 0x1fa3ec768bd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10ae0e264)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd65a5348)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12ce52278)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x15587a)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xeadce252)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14685c)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x115623444)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3105208c11021441004) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 7 7 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc2d7e23c)) (leaf 0x15222442809)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11ae2e26e)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12b8a6)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x148860)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xd9dac356)) (leaf 0x1d22e4548a7)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x13065927a)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x131832)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x18ff182b0)) (leaf 0x1fa3b45e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xd0d9a244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13b846)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xf85e93d0)) (leaf 0x1d236464849)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x1706d929e)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe35bf24e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xd219431825) (leaf 0x142854)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10e615266)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 11 7 (by decide))⟩,(up h 84 [83, 92, 116] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [86, 94, 118, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 20 5 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xc9d8c240)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x139842)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xf45e1258)) (leaf 0x1822f45c841)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1626bd296)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xde5b524c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13f84e)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x108e0a412)) (leaf 0x1be36c698cb)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd55a3344)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12be50278)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1548f8)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xe8dca252)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x1458da)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11462126a)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x12621441803) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 19 4 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 13 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 16 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xc6585308)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e635270)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15b6af55c)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x13365f27c)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x106605408)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x63e)) (leaf 0x2023fc708df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x123816)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xe214426811) (leaf 0x12964b494)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xfb5ef25c)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x1528f4)) (leaf 0xfe1ec1f83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xe65c5250)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x145e84286)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x111e1c268)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 6 3 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 31 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 48 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(finish h)⟩,(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 27 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xcd593242)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x13a8c4)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12d82a)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x1696cb29a)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe05b9370)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13a66d280)) (leaf 0x2023f4768bd))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x10c611266)) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd7da834e)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12de54278)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x130830)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x15687c)) (leaf 0x1722dc4c897)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xec5d1254)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x150e9a28c)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11762726c)) (leaf 0x1d239c648a9)) (.fork (leaf 0x18e23c43883) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 11 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [75, 76, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 17 2 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc1d7c23c)) (leaf 0x13222442809)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x119e2c26e)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xeedd63aa)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1546a128e)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xd95ab354)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12fe5827a)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1035ff260)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x1ee1e43b867) (leaf 0x158880)) (leaf 0x1f23a45c8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x122894)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x126645274)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xf7de83ce)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14f8ee)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe25bd24e)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13ee764ea)) (leaf 0x1fa3b45e87d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10de14266)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 5 1 (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 46 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 11 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 59 [60, 51, 123] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 33 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x120890)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11fe38270)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf3de0258)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x14b8e6)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x12681c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x134e6227c)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x108609264)) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd4da2342)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13c8c8)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xfcdf225c)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x17e6f52a6)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x129822)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x149e8c288)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x113e2026a)) (leaf 0x1ca38c51863)) (.fork (leaf 0x11621441803) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xc4d82302)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0xce12423807) (leaf 0x11de34270)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xf15db256)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x157ea854e)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xdbdb024a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13e84c)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x105e04406)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x10c177) (leaf 0x2bd)) (leaf 0x1c2374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd2d9e244)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xe214427849) (leaf 0x128e4a492)) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfadee25c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x1776e72a2)) (leaf 0xe21b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xe5dc4250)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1438d6)) (leaf 0x1fe3bc6f87f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x110e1a268)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(start h 6 (by decide))⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 9 7 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [22, 24, 54, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x121892)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x12363f272)) (leaf 0x1131ed))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf5de4258)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14d8ea)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xdfdb836e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x140850)) (leaf 0x1fa3ec6e8bd))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1338b6)) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xd75a7248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12d653278)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xffdf825e)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x184f022aa)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12a824)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x14fe9828c)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11662526c)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x12e23c44887) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 32 7 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [125, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 11 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc3d8023c)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11be3026e)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf05d9256)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x156ea6290)) (leaf 0x70060)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12589a)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x130e5a27a)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x104e02262)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x2b5)) (leaf 0x1fe3dc5f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd1d9c244)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x127e48276)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf8dea3d2)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x1736df2a0)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xe45c124e)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xea19431845) (leaf 0x141e7c284)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x134838)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 5 5 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(start h 2 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 34 2 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xcad8e240)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12163b272)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf4de2258)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x14c8e8)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xdedb636a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x136e6627e)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x109e0c264)) (leaf 0x1fa3846e8db)) (.fork (leaf 0xfe1f43d86b) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xd5da4346)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xba15429845) (leaf 0x12c651278)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xfddf425e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x181efc2a8)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xe9dcc252)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14ce9228a)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x114e2226a)) (leaf 0x1da394718a5)) (.fork (leaf 0x3105209411822042804) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 7 5 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 13 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 22 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xc758730c)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xa212422809) (leaf 0x11ee36270)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xf25dd3b8)) (leaf 0x1822fc5e8b9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14a8e4)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xdcdb224a)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x133e6027c)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x106e0640a)) (leaf 0x1c236464859)) (.fork (leaf 0xf21d434859) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd3da0246)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x129e4c496)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xfbdf025c)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x17aeee2a4)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x144858)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1358ba)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(prev h 6 5 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 31 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 18 7 (by decide))⟩,(up h 96 [95, 94, 92] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 12 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 10 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xce595242)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xba13425845) (leaf 0x124e42274)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xf6de625a)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x14e8ec)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xe0dba372)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13b66f280)) (leaf 0x1fa3d46e8bd))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x10ce12266)) (leaf 0x1fa3744e85d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xd85a9350)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x13d84a)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1015fb260)) (leaf 0x1c234464851)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x188f0a612)) (leaf 0x1822f45089d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xecdd23a2)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1478de)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11862926c)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15222443885) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 11 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 17 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x327c4b64cd3999e22846698ba499c7020c0428703191e10f46538c90999f332c6678ce299a7333c669886e9997339c665884c999f332c667885099cf21144238ce580ca1bf421880690df5338e43588811106310c4324ccb9996331441e4ccb99962eac4164ccb998e332c40e4cc799c2331c4054ce19006201466dc04f0dfa106c02586fa99ab336466a88f499b3239c65288e899ab33546698ccf11c6234466f8cd9110a21b4437885b109e022c4224cd999a233546638ccb1756333c66288e319be23944668cdd1172227c66c880b103a336c416883d10a1337e46988d10e9621d266ec8d311a2229c3a788a899b7331c6658bab198a234c468889f11422234447888110d63364405881d105a20f44268845108e02d422586fc99b3223c44688d311a2200c40280b7089a1bf266accd119aa233a668c8c1193a230a66accd5199e334c45e88bf114e22a4668884f10de2e9444f8cd7911a1d344474ba5974a2212668c8a9114e21143a2884699a7333c6698854999f333c662883e999f333c5d5882e999f332c667881e99ab331c66a4ccb998e332c4064cc7998e32643fc4cc7998e333466187e30fca1f643ed87cb0f6e1ec439487b299ab33546658ccf19a633145d588a5174a2214451888f111a203440f882f107e2154437884f10a22114423883d105a20744058803100a02ec22786fc974b334c6638c991996333c5d58cc518862e9466488530fc621b43fc8887101a21a440f884f105e20fa669ccd3198a2102669ccd3175620c2669cccf19a62082667cccb199e2042665cccb19321fea665ccc719961fa2663cccd198e1f32666c7c5192e1f1a664ccc910e9335666a8cc51756334c6678c99199622244458875188621b45d28853108220c441088110ff61f9c664c7d90e5e1f6a5d2c875108a1d0c4234c4390ea216c3a3885c99ab33546678cd3198a2eac64c8cc710e221cc42d885d18861fec4088821106221044298855108a20fc417881f101a1fe45d287cd0fc602343ec4ba58f8a2e943e34c439996331c3f387e90fb61f3462187c699ab33546628bab19a6333c64c8ccb198e330c42b8859108a21044188821101e204440187fb0fce1fa43ec87cf001a1ec43db4ccf9932333c3fe4c998fe232643f94cd5998a33544214cc5906a328c41b4cd5975633544194bab904a326c4134cd599a633544114cd399a6333c409881510061ff43f88bab0fe5335666a8cd3102d335666a8cc51001335666a8cc90fdd335666a8ccd0fad335666a8cd10f8533565cc8b970f5d334e6628ccf0ffd33166648cc50fd933266668cc90fa933366688ccd0f8133465cb8b950f59333e6628ccb0fd533166648cc50fa533266668cc90f7d33365ca8b930f55332e6628cc70fa133166648cc50f7933265c98b910f51331e6628cc30f7533165c88b8f0f4d330e5c78b8d0f4932fe65f8b5699832d5465fc71116a532ce6598a36997b32cc51a4cbb996628ca65cccb3146132de6598a2e996b28b4659c707145532c60048773001532be0048771001532b6004876f001532ae002876b000d32a60028769000d329e0028767000d329600487510015328e002873f000d3286000873d0005327e000873b0005327600087390005326e00087370005326600087330005325e000872b0005325638987090e45324e38887070e41324638487130e3d323e38387110e39323630e800a9917186c0054c898c32002a643c6170015321630a800a9907184c0054c818bea002a63fc5f3001531f62f7800a98f717b40054c798bd6002a63bc00b0bd2002263ac00b0bce0022639c5ad000d31c62d5800698df162c0034c6d8b12001a635c585000d31a62c1800698cf16040034c658aea000a631c46300153186230800a98bf117c0054c5d88ba002a62dc45b00153166215800698af10a40034c55884e001a629c425000d31462118006989f10840034c4d800610740004c4b882a000a624c3fd0005311e1fd8002988b0fe40014c4387ee000a620c319001130fe18b8008987b0c540044c3b8626002261cc311001130de1878008986b0c340044c3385ce0022618c2e5001130be1718008985b0b840044c2b85be0022614c2dd0011309e16d8008984b0b640044c2385ae0022610c2d30011307e1688008983b0b3c0044c1b859a002260cc2cb0011305e1648008982b0b1c0044c1380120b140054c1185520012607c2a700093036152800498170a8c0024c0985420012603c29f0009301614e800498070a140024c01850600125ffc28100092ff613f800497f709f40024bf984f600125fbc27900092fd613b800497e709cc0024bf184e200125f7c26f00092fb6136800497d70014135800697d30014134800697cf0014133800697cb0014132800697c70014131800697c30014130800697bf09440004bdd849e00025edc24d00012f66125800097af09240004bd5848e00025e9c16100012f460af8000979f05740004bcd82b600025e5c0e700112f260728008978f038c0044bc581c200225e1c0df00112f060688000977f033c0004bbd80b600125ddc05900092ee602b8004976f01540024bb580a600125d9c05100012ec601d8000975f00e40004bad806e00025d5c03500012ea60198000974f00c40004ba5803a00025d1c01b00012e8600c8000973f005c0004b9d802a) (q (ReplayFast.packedGroup 6 0x3afe6e18d4e9d4301347504e5386ba05541b08c1901d6394a75ecd650cd6352275dc10f020e1c6275cca390a6e28ea75bca4b149a151c2a2871a9d6b01d403d87189d67392c70d4eb189c61c0a757ccab19213ab625e81850e053aae5b0838316c53aa65c18b849d4f2d846b28b629d3f0df474f4ea5839a1c125decbbd191d3a1e0308e869d47040c07f87189d430ce40a94e9f870e39ea74ec2170e313a6e082811119253a660a2818d1c093a5e0b580ef02a93a560b78e93865e0552740ce810e2d3a4607a804502ad3a3e1b08c2306b93a36484847912153a2e23a871a9d130c1418487150c1e1c2a743c02b01353a161f786fa9d0707640e981db0e2e1c0c740c66b1cf539fe38b8e211cf539f664c8ce09cc31bf40228e609cf71b7c38b4d8f8a7e363a73cc70102ee38ca73bca390a8628ea73aca4b149a084410d87189ce705dc6814e5b9cb63962738c705030202ac0e74e6f8e0a39146478181038d39b60a5814506c139ae37e8e05018e01b47224e69886610d46484e678cd61b82732c1510eae055a731ccdb009a3962730c06b1c09397e3348d969cbb05cc19781529cb71c343bb85729cb315bc3864e578db61c5a71bc77f0a6538ee71d8e369cab0d841ae8c391ca7308c6494e518e1e1be4727c57d0bb53936308860706c9392e28785170e0a05dc3814e498e0613943bd84dc9c8f06543804d5f8602357c3854e45815602bc6474e438e2a16846b286949c83042c0808c929c7f1c040bb81949c7b15542ae871a9c7707ac28887049c7307c471bc5190e0538d602680c298db1c3c2ef8c6d0bb538ce0778d029c631bf40628741018d388671086770e0538be120870c9c5b30cc6494e2b8232324a714c6a307821c5a713c7150c0e359434b4e2584861c32711c6970e2938866b2838b0e29387e06586fc9c3b1a4438a4e1b83621c0a70cc60b0c0e385e1d387149c2b072c3824e13856e0acc38785db0af21c32708c6ff01ea03e437d84030935383e38b86eb0cd6145c36f4d4586da351438a4e0d83fa0902705c5930b1a3242704c14f02ae2f2461b8c929c0f1c5430286909c0b030c37e4e038662053a700c7170d42143c37386de9bff08843854dfd83b207da6fdc63b0c7232526fcc1af0e0537de3208643192935ce2378d729beb15f42bf835c9be71c3c2ed879b0bc537c612c835c9bdf03c423586fe9bdb05bc197835c9bd7048c37f4de99b860d926f3c16f065e053a6f2c5a91bc70a643854cf78e2a1ba467b4de18e1614d4204860d0aee15326eccdd915b1375e6eb8b289bbf376456d4ddd9bb22b726edcdd71655376656a8ca915ad375e5928caf164d369e6d38aec9bab369c5774dd39b4e2bc26e8cb45069e2d1a6e7cd91096e33ea6e6c7150dde37243484dcb86ba0d8460b8dc29b93197c3308dc7831e1c026e2ccad05a9370e1a1833b192537060da87029b7f1c041b5818e9b371c5c1eb8d9b0686324a6dec1250dfd36ee113870a9b7315dc2ed4db78e1608943b082289b6b08943854db385220a2c6474bf58e2e2fd45fb83da9a0b1c1438184c31a0936c623c81130e0536be09a832502a136b60ab81bf1a0536ae2d785b3192136a638081771a05369e5748cab15d5369637f84031b47119c2524da186e6367e33287009b3b141409a87049a9b12a46a64c35986a30ec0aa4d9b87ae30e41ed4d998a0e14140c981770e09365e34a87149b2b1bec03380f5001d364e2e38c909b2305b425c86fe9b1f19742de85869b1b1b7438b4d8b808a1bea6c1ccad0c52360a6c4c7170db231cc36f4d87985a324a6c2c02708161bea6b6c58f1ad9360e2a085f09b031bfc1858d7f805604826b6c7170dc616546b64d7d8c660ccc3864d7b986e30ec1b24d7986ca1d941af4d7798de313c6484d758b8232426b9c477192935c621b84e29adf1c5c36585d10db935b664885c11ad71a7c36e4d698bf2180464a4d678afe1c3a6b2c6730cda1c0c1c887169ac715dc3864d6180c2063a6afc303060a1bfc207849a9abb019c04d4d5b8bba1c3a6acc3b50d5a1c5a6abc1551aab04bc09a8c929aa7168c2d0859b013600ac3854d51809a1c326a7c3dd0e2d35362558131192a32bc6494d4b83261c026a4c3db0e2d351e115870a9a8b198c1bc87009a872e2c5cd4ce999d22ad26a0cce9156534fe6748ab09a7b33a45574ba5974a25e269dcba512ed34e65d289749a6f2e944b94d35974a25c2699cba512dd335666a890699b333644794d3199b223c2697ccd911dd34b666c88ec9a5733644754cd199a22332694ccd11195349e66888c89a4b33444634d2399a22312669ccd31175348666988b8999f333c44e4d1f999e226a665cccb10cd3476665886499cf339c4254d1b99ce2122662ccc510753466662883897572eac4154d17975620a2663ccc71035338667088089a2b33844034c9999321fda689cc990fe9333666687ca9a2333343e44cc399861ee2687ccc30f6d34365c687a29a171c4c33c4d098e12158a683c71107293416388818698d31c3c2ed85dd18d21e646484d03832e1c02680c6fb001e1c940084cff83661c0a67ec1d3036533ee09486fe99f3180434b4cf78cd61a4a67ac08100c20a3404f4cf388e211ec64a4cf18cbe19840c94cef80f600840524ced86820d246494ceb8e0201840c94ce9955632845564ba592d6) (ReplayFast.packedGroup 6 0x375e4ac8d179a2e24fa6edc9431a2f345c4924ecb9252345e68b890c9e43244468bcd1711f534b668b88fe9a6323746984d2f91b634ba764cec91a5934ae46b8d2c9a2f345c6954ec99a2e2362694c8b71a513c7e45a8d289a4f22cc6934d259162349a755ceab1a49348e4568d249a2f345c6914eab915e345e68b88909993345c44a4ccb9996332268ecd1d1991345e68b88769e2f21ec68bcd1710bd39f668b8862999b333473e4f559eaa39f26a1cb871a853a9e5c48d429a231e7c6884f158f42344265fccbf1e2933066608ea6997f32fc78b4cc199823aaa791cf231e3d3b367668ec89e473c8c7904ecd9d9a3b2a791cf231bb53b367668dd69e472c6c7914ecd96323b32794cf291e493cae7958f269da33b447674f299e52374a795cf2b1ba93b467688da69e533ca45734f2b9e562b92768ced115c53ca67948ddc9e573cac6ef4ed19da23762794cac91e513cae5638f2a9da32b147684cb5942a32d2798cf311e353cce7998f2c9e6b3cd47974f479e8e3d0a7a4cf491da53d067a089e11e893d2e4dc8f4a974b2e9478e4d3b9a763cf269ccd391e7d34de69b8f509a6b34d47a94ed59daa25546994d2b91aa34aa691c8ab1a45331e6638ce69a2f345c68d4cc7998e331268bcd171a31331e6638baa9a2f345c40c8d150fba344a688cd111a1a1ed2763ce291d8d3f46778870a9def141c77b4f01833a3c02786c02b1e193b860ec8ee09e0f18b47834edf9dbe1bfa708c0ef1c21363e6538d8e9c6738cc3804ca19942094a7e7cc97003d3f36658831a9f97073c3824fc983921c127e3c3d70e2d327e64f84ac9f8b088c3854fc3874a1c527e0c6d90e2d3efe00886fa9f7b049c37f4fbb82421bfa7dcc4df0e053ede34987149f6b1a6438a4fb389ce1c0a7d8c4e50e053ebe27087029f5b177c3874fab8bca1c3a7d4c5e10e1d341e6b28d069f4f15c43864fa58ada1c327d1ccb10c3d3e86652846499c701cc6714c9d993a034a7cfcca9050d3e761ec87169f37071c3824f9987aa1c5a7cbc3df0e2d3e5665685f09f2706443804f9189461bfa7c7c3ab0e293e3624e86fe9f17129437f4f8989361bfa7c3c49f0dfd3e161fa86fa9f070fcc37d4f8189421bfa7bfc0c90df93df6122870c9ef7329c13a4d0b9aca342a7bcc0c50df93dde2ed870e9eeb003c37d4c9b9936107a7b9c5510e153dc62a7870a9edf15343854d4d827235327b6c17d09861c0a7b5c6ff094a3694205809a9ed303d40a74c1982a6053c09a812f1832324a7b3c6fd056638c27b2c56b0e193d8e0338025013535667148d590e093d8630185fb19293d7e0388081191d3d7665385869c4318f431f871a9acb35947104f5b8dfe0c0c0904f59995e0ba27abcc9f02c5333666687e09eab33343ef4ed59daa25fa7a9ced513013d4676a89829e9f273c4e94f4d939e27527a5c9cf13a13d264fa89f89e8f27d44fd4f4593ea27da769ced314113d0e7698a0a9e833b4c5034ed19da22b3a767cecf15ed3b367668b209d973b2c5984ec99d922ce2755ceab16b93a9e7538b649b4336845bb4f3f9daa261279eced5130d3cee4e789d69e73273c4ec4f37939e276a79ac9f513f93cce4fa89fe9e6327d45004f2f9da62832796ced3141d3cae7688ad09e533b445694f279d9e2be2792cecf15f53c8e7668b229e433b2c5994f1f9d922cea78eced513113c6e7698a109e3336845bc4cd999b2241278bceab16bd3c567538b6699ab335448f4f1386ba0d9412a8bd30e313c466018bf7013d35961c18d650e293c3e099803d1cc93c36012802f1b461bea785c7150b4213d434a4f0999b60134022870d0df614d42da856a9aa318bc3158d5102a13c1e317862b1aa2053a782c3e507c61c6a781c04d0672053a780c7050102068477fce4503953bf66a2836b0d213bee37e82ad015e032277cc701031e36fc6a286909def1c0437e85090a0a3a4438280f5008a06440df80ca9dbb1c3c3728edc9deb1c040368d4a9de70ea438a4ef18b3e1c3a777c6ff093a316c24d4eed8dfe181c775c4b709353ba633587169dcf35cc64a8467093d33f667e87029dcb181c308835c9dc7035c04f8bc103ed3b860e981db0e2e1c0c33586dc9dbf1a2c343849a9dbb17042ef4edb8e2e3b661d987049daf036c690c06101352f1e6df8bc71a95334e02f8c8e9b0711b46c14d0f81ea1bea661c3f10df5337e0f1851d0e0533463818c951ae613142724c998806101c37f80ef02d20482670c17703061c0c279866b19bb35cc2724cc9999221f266accd519b3336466e8ccb19ce33145d58cc719c2326466687df0fb2334446f88d11a3a023c42d4cdd99ba333c66888df19be21f266eccd111c234a446f8cdd116933266648c431a3a21fa664ccc9199a1f7c64c8ce1198e2eac6628ce718862182666cccd198634343d0879f1a1e1ec439387b299a333446698d1f111e223469088a70e9a22a276ac97b1b2225f2769ca051c76280a768cacb194e2b32767cecf0e1a1c3c2da8af49d9f3b3c37e8af5056a2bca767caf50b7e2bca766cb1d195a2c7a765cb2f1d122cb2764cb3519622cda6d0cb7316ea3684763c6a90e0936865ba8e2916e53aae5ac8eab0e2a36845ad4eab96b219845ad4ea796c22d8c7538e219c421c5a753cea71d561c52762cc931b860bbc1af4ec382fe0642760c42d1921))) (q (ReplayFast.packedGroup 6 0x415e382817f025e3a9282ac6210c4e35ca829c3310e19315e7dc8c571f61414651c81ff1475413e49e813712753a2e2398e8aa09b3a246fa8ee498df1c0c3388c6f1f71412e37e8e451efd41262878e4b0e0a07ac67f50479b8633b4707504583f63712821c16f03ed37be6f780f90e0131ee63d8e1c9ef707e47bd50419c2616843874e0d8e1a0964706503f85da09641b1503d8e1e35d480d503b8e1e35d47d44d639ac61c2a81cc7171c723f1a5dac70f203615dc6378c689b831b541a787169c7f1c0438183bb02ee38fc681837506ee39046e08cff176a300c64750378fb200b43ed4ead93163ab44c65035968e33b45a25033950229fc81085570e35406e80d870ea063242c0868908a05f08046e24e9d841e3a7280bc133202d35d62e28d749c5702240438c8e9b6336c4715502d994a37da814c0eb205240ae6148c92a05303ac6c38cfea04f3de409e8fcaa04b024470d4e0d8e1a01247065023911e02c444650219502158453f501f949a0864525501d8122386c6188dc0a0373ea43cb8d5a9c1b38343865019978638aa62dc7170e2a1bd43358e0f0c96388a62ecc5d18b63ec262fcc5f1f71405e01e815099871bec66187771f0940563358eb0a02735cc7c650118e16101429a8f6ea01f05e46814e4782f2391a760c42f1d81403617582f71925402e76d87029c432d1c6fb8b449fb3336c02680451fb13fee077814e9fb33a1429a870c9baf1c542d38e069ba7300c6e04fd58dfe100c7764fd38a7e3242764c2131c89333617f82f519253c867908ccd1a4a34bc4808ec91a5624ac6ed8d351fa634c4481891712623364694891d12662e944a68f271faa374c4a48f25133e266c6eb89b1135e26b47978f391e763d3478e8f331e5a3d247ec8f451da632dc5238a451486297452c8a5514ee29cc5378d1b15222a347fd4c6398c20f9463183e31e0a388464f4ff38dfe05ac0aa8ff31f7940261048dc49d7708146e24ea39d463aec6494bdb97b62e8c38c500798720d92802ca810ab629fa7feca5f14b63f747fe50038cce388a800c30706b93ffe7228fca9ffb29dc5398a8f15163fee6738fdf9a662afc55e8fdf1a262c4468c4edb8a1a145c76d4ff9882e1c6a7fbc3af07723fd638b850f0e093fce5e48c9305de30b41b24dcf9b221bfc6e787311f793fc637f802b060e3eea7f7c2970b461c526facdf51fdb097c3854feb8e1a16d42bd8f649af735ec18f81549e7f3cfc5444cc794d62a227f0ca6b150534b651f8a509a2f345c52b4cb9947e295a78dcf1b19713d067a08cb8996b3d0465a4f4d93523d327a5c9a91e953b5676a89909baf375c4cb4ecb924e25026edc927128d375647e890e9a5723f448a4eab9d5634aa691cd231a553d467a88f3f9e7e3cf679e8d179a2e3d0e7a18f1b9e36369e6d38dd51ba7374c6ebcdd71bb63b2c790cf211d9234b277bc50b1ded3b267648eab99923aaa666cccd1fc13d567aa8cc69a3b3d5468e4ccb9eaa332a7f4cf551fc13d467aa8f509e7f3d5479f4f3d9eaa3cf268bcf551a2d3d0e7aa8f429e373d5478d4da79eaa369a6eacf551ba9374e7aa8dd29baf3d546eb4ddb9eaa376a765cf551d953c867aa8f209a5b3d546964ec99eaa3b22755cf551d5539f67aa8e7c9e2f3d5478b4cc99eaa33227f3c6470ac93f9632384829fc7191c31b4ccf83e60e5a665cccb199d3f8666588969a3b34747f04e7d9cfa224a78bcf171125331e66388929fc3331c44c4cc9998e33225d5cbab16fd3c6678c8b7c9a1b2eac5be4cbf969632fa791cf231685346668c8b429e533ca46864cc5998a34327efcf29160d33a654a8ce89a372a5468d4fdd9526346a7edca6314f53f665308a7a9e63298c53e4cb39966292278ecf1d14913cde79b8f309bb337647984f2f9e6e3cba7ebcdd91e5d3f564d189b29e3f26844d94ba592a22e92767c9511d9d335666a89389a53335449b4d1f9a3e34a2667cccf1e3d3f4e68f8f1e9cfb39f443c4cc7998e21e278bccc71e2d34565c08b849a231ec46884f158f623c52766cecd16813cae7958d149a1b3cac5844d139e562c0a768ced1160134567688b04998f331c4304ccb998e332a73eccc71cf93c665b88f1897572dbc78c4da196da368265fcb51197d33065a78cc09e472c5c7914d19962a3c8a794cac31e5133165608f2899d32aa46744d1b954e33a26a0caa51a81339e5518d409a7f2a8469f4d33953e34fa69eca9d1a793d4e54d8d3c9ea33d445424f3f9e7e29b27a8cf3f14d13cf679e8a529e7f3cf45274d179a2e290279ecd17147932ce5148cb29e3b289c6594cbd944a32f27a2ca23197932ee5108cba9da7287c65d4cb9943a32e265bca1b19713d0e7a18cb6996b285c65b4d179a2e32d27a1cd1714313cc64f98f309e5f27c47984f3393de3cca79ac9ed1e693cb64f58f349e8f27a47a34f4993ce3d1a78dcf1b1e913d064f18f489a2f345c7a04f1b9a2e279279bc9cd1e6d37664e58f369e73272479c4ddf938e3ce279dc9c51e7537764e18f3a9e9b27047a64f4f937e3d326d3cda71e9d3d2e4dd8f4e9a2f345c7a54da7937a345e68b89a69bab26ac68bcd17131d374e68b8992974b259c5d24ecf92d22e9269dc9651a753c9e4b18d3a9a73258469c4f2592be34e269bc95d1a6d34d64ad8d369baf375c69a4ed592ae34d268bcd171da9) (q (ReplayFast.packedGroup 6 0x37c26facc011f8937c62088403228f1bec7bac1fd1ee9403e075900e99bf33cc7c84e259c4a1d747be4c798ad2159c7c14f699f0631447424e839d063da463c50638e1e115c7bb4f698c5e07dc3168f070c4244f47b48def0dfe1bec27c8403096e43142829062a2931bfc2338fd4a0031c3c22b912a98f31e2c63c81f6a1972f2c7c94e8f9d1e432c1b04e5386c20cec7294c7998f21c5c0ec9000a26f0d843b08364a00314143824c79866a3a0c63c9001066a44dc38784571ed21bec8a4870319be3ea42e285c11d82451c37d8403089239a46f886bd1eb937c629f85390e1a1c2c180910899bf0cd489b91490e061c3c22b8cdf0b4a165c2ce870b060237c41ae8e17221237d46b2870d1f5a3b743188d751cd2315c7588d73098e12ec0308e330dfd45260e985050e09451e37f8303225744ac1ae4c858b4a16747e1914586021c2a89bc4f909da1bfc38180ef060607740ef814f1f7a0d741b28041007a042489b50018e1e115c7b486fb0b4213f48008fa90dfe17142e08403225a3b04224870f08ae16847d485c1228a1c0c3358e690cba1a6a8a2c1d30a0a1c1263cc70f066a3a0c38a85a109fa400437f8c7903c20f4c3818e4d19ed31e674183350e2a400463c86fea0031c3c2d080ef029e115c0268df30e1a2f542bd90010e1531e63878e830e2a168427e8c7919be4514381866b190a3c2c6b986af0cba42228a2c1d30a0a1c12808c70b0aee4042844c71718ae42228a1c6fb1d82363c66183e9192145066528dc2a27f1c54788828d1c2d44f60778f06a277379404d51399c461e546cb513797ae1c6289ac0e9201d44ce0778f02a263435c7c8870b1d124422897c0eb1a0532166418c851c1d31ee7af907099bf38e466f4c7998f231ea894cd7309823ec2893c4091edd441e15682b11ebd41c6834809f0b463782741c78b1d0544b6744912ca17b13cc67b4e35856638d2741c0610d663a0c38a81f70a5614c428385050a5e149438290bd0df607dc6be907101f203bc6be81d30e06076437f90b71f163e2482a847708de3a2463c8c9506ba320c883829b225541c668181b702a93a0e35986bd00c207dc29585310a0e141429785250e0a076477081d31d0642f438b870319061b4c37d8d7d20e21bfc89390b722523a24347912d9dca44ae3878df51eed44a67c48c7d2109449e37f87031c46365c63c8d691bca35cc62e8f6aa1c70bf48715125864a04d40a95123836e340a890c5431ec9447e07b911d81d6370a88dc12f01d6055a88cc70f1f5a1e4c7d450d78dfe435c7c85063a0c61c0a88bce8f06c20bdc8655115a0be37fa889c35d06be0cac18f902aa22311b42a08f94973f2e7c38c510f9d3a36d2723c0eb1c8d44361788c1986fa385a83bc2f105f641dc60c510b8e0613cc33f8fb0a20b1804882510984b20cc41ae4df18c42188c312870d060237c2883ce7f1d06385a879c70f161643ca816d02d19d94416279866b0cb61a6a87ac33721e9440e526875f1495440651c820b147543fe02e8d031772027a87ec90b212e24226a6c93d1a9a24ea87dc1511b5e04bc64950f995fa2bfc87bc2bf0572323a86acdc71f8637bc86a50f585f60dbc07b9044a1e742347fe50f190b6020c42e50ef95021d8c53f4d838bfe360a876c133007e054a875cf1507d63442874ca390a7a28ea873cfc50eba36d2872ca8114fe08bc1168718a1c70bcc64950e18e0203bc6e350b5805642d286fc1bb1c3d43762fb85ff1929436e5268215149543667b1870aa1af1de47c550d59d123e02869ca5514dd338e21b8ce2a1a30dc47bd50cf9e2a0fb46884d47847a08fc6a350cd9c8a431a7c0c6ff1f021e047c450cb9876324a851c181214543268358366a18f387c39a8f7ea18b1bfc7c58f890bfe35ca861cf8b0f0a3e1a860ce451f3542fe01e80ad1c3d42f683281b71d2142ee84e85b50b7238d438650b9852a1c2a85bc4091b0a1c2c85ac295013542ce15582af191d41be353869d20dd42c60ec8716a15f3c3404d50ad9802323a610c07d1746323c5f78db6a0bf00a482f4bdd8e16095c1b1906b17ba30846a34c7198e2170c5408afd1ff942ae7af809ea15319ac7d850a790b610dc42e50a597e23912851c13b1a0542564d69094a1431c0c7af8e1b071e323a84fc70b20f31c342bb9078a0e341c474b509d8b761c3a830c7170d3a418284dc6a10d3a33843824d719ae21c0a7b4c0451ed142666f0870ca12f33cc6588db0a12b3d3c7a48cb69fbf32e453a8a9119ce34b45388a8d1fbd424e3378e229f6b38743c68fb4a12314e47ae508f805636cc04d508d95fa173457f508b810a323a844cd751b19337e66f87169d5f10f47578c8ea0f711fc83d50878ba63632842c6ff09e635cc82e508388121c2a840c6ff0c0e13cc82a905c9abb1bfc82e8f8d0df636146ae507f8e2a1c5c381866b1b2e388c6b685d30bf218046c6907d8d3a3342666c02b199a3eea83dc47d192941e629a8f6497ab1c3c2bb859b1eed2ec67128e2f17622f5438c5077864a324a83ac04d20e716d43864d71898e35c2838c507036e38ca837c71703b21c12836c70f0b36393a835c345067a324a834c09f0e5a028a833c0810516027a832c06701ea340a831c1d30e0941866418e80a0bf008438c505d8dfe3e443ba8f8ca0b711b46b950598df600940fe80491b29) (ReplayFast.packedGroup 6 0x2ff66e18ebf17fa3e72669c3931c893bd677a8cd2988316943874c378e1a30dc6208e24a3c30ec438b4d879b0e370c3b28364a0f732c483d4e4f9c9e1c3a8efce411d363ec261fcfcb187e38528eecea518223f2a8edca67220629928ecc6090e15475e84b90c29ff7364425984b70dfe01347fd51d58dfa0184149904aa3a705ac0778e029cd71bf473590b3055e017c86651d18dfe12dc7c451cf9e220a34779509fa13e1bea8b5d16b0e053fd61d883bb1fe945ae21e8eb09fab3f548b551cd991236328e5cc8f1ebe021480a50a98222042c85450878cd6421a8e4c0732029471e6c28f88a38b15e412f8e8e9a033f1c7ce838d1a0145c68b88f7699b3336449a517999b224ca665cccb22f1338e42d885d21e2338c38151c381ba115437e515b9aca456a610c06f184138fe1dc8e3ea053307c8144bc397861c02642c5a1190943fe87f8700a093145c8244bb5989e2ed2666cccd0dfd373e25b8dcea35b46b438b4d619ac21c0289ad1350e01403e8078700a29313f48a44e479c8e1c02868c28f21a142de20190b6a21b443438a5065a0ca1c027eac4fd1fa935463168d50a2c719848b14cfb99f61bfa863d0c70df9433e86786fa99af0cbc66b51c1876e0f2a861d0c30dfd46fe1c28c92a37b1bdc70e51bb852a38628dccec70d9546a65378a712352299a8d6c1e9235946de7638d4ea36b3e743ac8f969b27170c6c94eb9a2023ae43864d9f8c1a1c2c12c825f0e1e1c3422985b71eed35fe37f80ef1afd306e7048c1b029d2f3e5e78d9ea3671c5430684fb1c3946c638b8e391a9145968b28714a35f262c7b6898ca19b433437e4bf981362fe4051518b8e0605dc8c551ad8702353a8d5c5351ed146a653291031a59469e7638ebea34b0d3438c4c5f8e0619ac62f9014a15342a438151a3a08e1c0a8d0cd411a322af48cfcd331a7e43bc5435015a02a1c0a8bac71522ea3f0a5dbcbb7191d459e8b38714a33b24ac4968921206237528cdcc31185a353a8ccc6fd1c0a387c1588e4497ef3f0c5fb8f8ea32f09647be4c0b9b36302c75f519584b20c041b34fdd9fba2a3c6738abf151634cc55e8f29150e3d4c55d8f2b1e46464e5858b10a3232af455d8f2922d9463e660918d961e3b367668b48a2f7216c039885c9a5f34bc8bd4c1985d630628c5cf5f1c35459e1809166a31324f4253893a9a332afc7948d131a31461e8788f54a30b163c2ca8c90a0a3036c7415101a202414437d51839e523cac68ccb111a314606778859b1c2d45fe38785b908a63dda756c98b131a3ab425f87049f6b3ed438a4fb38e063ecc3c78faea2fb11cc23a8e3d1ae534c63188d72974b2d346e88cbe9e4336c4484516983a607da5e1c70302f2340c5e18cfe9b0f0d7c1ae83291b852f265e48d86a2c73a241d08e1ca2ef055c8bb814ea2d7026c6c28eec9be31c0407a8df0a2db45b48b591629fbf45ac8b68fdea1e745b48b590f29ffb45ac8b68ffc98e345b48b58c70a06f40dc8b6916922d63c82795d16d1e553d468b490371ea13cf681b91691e793d0e81b91691e85369e81b91691b4d34a66948ba49d9f34a47674f55a2d23d5268ed1691a3939f68b48e7c9e2f45a478b4cc9a2d23322695d0371a553aae8b48eaa9997332c6984fe9a2d23fa279fd03722d23cfa662d16d19893c6e81b91691e35345e81b91691a2d3ca68b68f289e4745ac7914dd5a06e375268cd16b1a313b368b58ecc9a2745b46894ed1a2da3b428bdd037120145e681b890299b3336448e4df19be21c028bbcc371796324a88bc331009a054c70180eb222e0d727adc409081a3d6a8bac2971fa136e638785b51b7145ce27e8f6d02ee392c381866b1cd23ac25e7c66106e61c526c2cd85005a1bfa815cc39205533f627c84fb09ee13ac779870300c233ac0cf809e99e735cc6798cfca24f1c2c29a91269753053c0aa8ba9179e1c628b8ce890caa44aa62acd650cd6353a742c5590aa61c6a5e0cbc120bd3e1637d85c10b8a3b047c28e85089214fc62a8d74a2df0bb46494d1f8e2e19ac7e04d879876361a66bcdc3226d33561a182ef06c92eb6540855f14fd34061d78c929f7f3efc6808bad0e313aee17c8eba9fc33d4c69e90ef1fc138365e28c92a0a7414c7064f6d83063db43824d2999b234a4491892119aa24243aa890a999745a466588a9114e335c68f50ef952e43bc54c516d95be45b43858ae11fde1c3a8b6cadf1de22b828b5cb3f1afa2cf266cccd9206f23dc6f788f8a2d31f6c8b4870b206e1bfc20987d8a2d31f6c01787d899ab246c66a4d1f9fd2347a874c90b08fa2422828d05121d21c2a8b3c2951c2d33ee7de873119f535368278d4d0e092ec603d80751ebe2fcc5d851658cd63c2a741ce8300c242ec387515582f645528b1cf2b1e462c445898b0d211a3b42715c85b1c562172741c16f1d05458651c82071475457e10280fd1b8945766b991589dff3bfc382515b89b6456684b8cfe98c331847c1515784be3dda5d3ce05174e3dfa864c257219145560388e1aa2a739147e451518cc21bfc7778d85013637941d18e1ca29f42e47e14d118136028c5fc8bb9191d3afe75f87169e2b3c541f38d10a29b03cc17f904498d73e147428c5518d635d26f8c06b1b8d343e02684031a1e37c28a5c62b0e1a013437f905509e23e347088df1881e1c2c20186fb00d6)))) (q (q (ReplayFast.packedGroup 6 0x408c82780f5124235545a690350d7a1bec7898b6b0d8e2dec7538d151a1a32fc91f8d092232172c2e285c108120e148468b0b1bde04b40998a13248229945f389b709d6145c29984af096a3c5475b88750b3a3b0422490911cd13c5642d874910b93ade7678ccb19b23ae49178ead129a3c9c4ce89b11fd234946978919125e25247928999135e3ce47998f45148e244c49589451a6a26544d68f3b1e5a3b4c52291031e3e3cbc6598fdb0df63d546918dd51d963b547a68f49196e290c52d8a73152233a48d08a6f14aa32e475b8cb51e2a369a790cf21121549067678ccb19b23ae4756922f0a0a277c28389a50a12254c382904f129a3c9c4ce89b11242142c4548fe91a4a34bc48c892f12923c944cc89af1e723ccc5098f45148e1c3c38b908d169a04bc81a8b6b0d8e2dec35d8ea71a2a343465f8b0b1e3e3cbc6598d55195e1bfc38086c50d6640fc80f8bc919da297448490491cae39ec79889130b8217142e4892b128a34d44ca89ad1e763cb47698a4514b2440c92089b71a163d3c33d8f491fc63f947f38cb71486295453a8a9119d246848d48cb51e963b547658dd51a46321c27c9186990f1c3c643859d230f21d48c34d09a386115c67a8e6a990f484c58586ff0a6636e47bb84af153215246738f871a322af46998a8b1502321c6848635189a31d424052418996136c86b8f870a5a15242a58df2a47f442438552398a1239dc6ce85050e0a04bc806923922121c2a91eca55247729bc8d052398a0e1c04284804d029e03bc37f87031d1a26d428287051cee04bc07b8d9d201a361c38b8b4d206a1aec3598f1316d61b1c5bd8ea71a2a343465f8d551242413c0968133134a254c362850b221229948bc8a1317cd45e606d8e82a343484c8d04be79d9e48bc6658cd91d5a3ae490989df129a3c9c4ce89b111521c148118fe91a4a34bc48c892f12923c944cc89af1e723ccc6ee8f2d197a291c489892b128a34d44ca89ad1e9e3d2465d8a4514be32dc5218a5b14f21c3c8468f1f1e5e32cc7988b0b14e62a446748be706c630ac5258a5522f12f9e767922f199633647568eb913be2534793899d136222a438290231fd234946978919125e25247928999135e3ce47998ddd1e5a32f452389131256251469a8995135a3d3c7a48cbb148a297c65b8a4314b629e4387908d1e3e3cbc6598f311616359c12a825b17ce167443a903110b6217491bc07900fe1c625f3cecf245e332c66c8ead1d72277c4a68f27133a26c4454870520463fa46928d2f123224bc4a48f25133226bc79c8f331bba3cb465e8a47122624ac4a28d35132a26b47a78f491976291452f8cb71486296c53c870f211a3c7c7978cb31e622c2c7bb90631f56470c43a85c11cd640c45f38ce29e2704bc7898703208e0d92789cd55025e04cc3808177070a0d741b2825b1792411c67f8df903ce01ec7894e77809a054a880c0ef1c053f866638fe0a063332c9178ead1d72484c48b892f12923c944cc89af1bba34746928d2f122624ac4a28d35132a26b47a78f351da6291438289df20463d247aa8cb71a46290c6ea8a5b1d9629cc76a8a911e9633a465a8cb922f329bc8d0ca8d2341462638281810e0a02ac70a4d2999ba1c0a8d7c76d07c1439e873870a9d9f336476791af0e0a34a48c48952a35f33648278ece99b3332c66c8917235e1c0c8bc9031124146be6658cd9122e45e474689229d5b3ab48d787009d733ae438591011cee1c32767c94d1d9d48d626284e8a46731dc63a86ff1ae6430a634c70f0b8a31a2918c14f02a62f147474ccb999648be46991c311a148b668e8d251a4e229c8118f54a2c316446484e779cee458437d522b88f23d62914d1c32075489e6b38f76a44b3a243039108a0a742742da9052a44716d436551bd8e2a166c8de52219906322c72c51918e1a2a5c5d69190991732346458e7aa43f2bf46c98afea43b0df438b521b9a72413c4a2510394be29dc53c8a65220629628c6cd131da22c448c64fa38e1e16746dc4c4b98963e8a90cc0eb01ee324c6e182eb06c9485e37e85050e0a01347355215863a0c9c6495191a42632e455f8a7523522a2c5438d331ea64642909cab91ace2ada908cd650cd6385a907cbff191d48362bb870aa4173edc6e684d1241337bc7c852079bde13246e3512f82fe44ba902ce030e1942f685e87149c131c3c3768faa98df31bc62b8c90a3cf1c5427791e69ef70a441578f7a9c7f1e4476d870523ca38fa60acc27029e305470452038c0a181c385802b0dfd3f5637f84fb1fa9480637f81691afd47fe52a8d3314ea2a2a66fccdf0dfd378e74486891f853bc67788de2a3fb1c5414a91e2a3f70e6c0d2809ea15b32ac85651f98af23dda8fbc70f0dd240f28fac7150dee47ce2d08e1ca277470c2218d85227539063818cff1c8236c47c84de5888a37928f8cd7b065e3fca89cd1390e2947be38b850d1c7246c45db8e14a1271c542fc90929d2736442588e92a3db0cbc89b4bb7981a2ffc5db51eb9c4613447c851e99b2205a429951cb8dfe05ac7f851c99ebe47248e54bc1a0d22f0404d51e78e2a19ac3758d96a3cb07ac71c87030a3a1c5a7f6c7050e2e0ecc74dd0571d7d35166a2836b1c4545067448d6922820d9a83dd07b1d3537966f2809e9acf359c7f64e03809a380a8f1c7150616385a712c02b0139) (q (ReplayFast.packedGroup 6 0x2f72888c6010c62444274cc17703d248e4838813b1d3201c48ee8bf1191d49de43a8be120ce494c4da92769e8f03547a35293877a3a9281ec0f52079497e2cd870b1de2354c0778e25060e00ac74b80d901aa3c3c1b1812b025a095c5d087189ef70cc4701804d207e03dc0758d2ea4e32fc409f8e04a507216c42e90a708724a0a932c17703d2499491c4f998e2e01147308e911c3e2fc405581bb1f3149960a08ea4980f2a5c60392649d5f216c42e90a722f63abc21e927119223dec3868a9724bd4a46509850513be141c4d2850912a6413c66c8f2722ba26c48118fe9115234949178ccb124224bc4a48f251d4e26bc79c8f331e8a33cc6ee8f2d1da6454452f8e8d122624ac4a28d351fc626b47a78f49196e342c52d8a791d9e3cbc78e8f31251a1bec82e84d109b214cc42e845108b23d546918dd51d963b547a58cb5230e2bf457f85d5057e485c386928fa2fa396a946c0f525163e4a6fac70b04b23dec866828b1bea0282945c0451c3e06fc73252898c56415438691479f2241747c68def0df636140239146a50f0964717528599ce35048778a8aa50710ec039903324e23462606cd9101ea40f28c1c25906620d8a7f0d1491e7a345c5388a8d233e3f846d8909123053dd60128f74982330146a48c1118123dfa602cc05181a3dfa8fcc5b523f145568aa8702a503470c93fc7910a6549f6387842d085e3b042c8903aa4f716d42bc9062a1cb1c3454c90e51a3138b602690e71b5e38b293cc62b1aa21c340df90c6a4ef36f481852759a4a48ba939cd0d1d5149c687c8ca7243d49be5379212a4db141473c87049f3343dc7cc526b82ae06fc0664dad9b5a387a934cef10b36439a933c717030206dc87b8d48a1a7434c909526594fe3462931cefb211d463e5d58f2b1da2463c6d05261825a3d5a92fd0051a3136f642d8eaf90ba02147574deb8dfe37ac3a98dbca4bb42747184e079c0e1c5292dc57d218e387c386862b1e1130066008e44a4b31c3c6ba8dab2231495e8188cbea4ab0a341498e4498d331a46ad4eaf90b62174853917b1d5d494e87c8ca3243d494624a802324a1490e0229242a42b48546f45251a24e1bea699cd331b61493e6918dd4a49b16bc34f86caa4533de470f909d2451492e84e8f78976f2edc70d52498e1e16848fb50959fc642546854fcf87120a2470b4bbb97763f3a620cc410b42385a923cfc917963852922ccbf14aa29bc789524381da04bc7324c7594b6461a626c37d06fe35548a95187997229d48d48a9119d246828c7cb11231d321e7a990909bb7377479d89b7135a3a347f18dd51bb634d291dced322a13f7e7ef8cb923b629d491d4fe79a6a3f8a7f2cebf1e3f0df46494f51996e342a7eec75b1f2d34be6aa8c93063e054a7a3c0a71c3d3cd66ed8d351fc626b47a78f351da6454468c8d0b196e3d247a389dd1e96413c7658ed4a07b01140a751618e1e1a7c8b0903ca3231c5430391f49d733ae48c851a99d7246a2917d22f1a5d484e9098fdc9fbf3ae49098fdea1e7484c8794c71a42631c281bd22f1d72484c81b4ead9d723ab49178f509e7b3ab49178eb91e793d0e756922f1e85369e756922f1b4d3aae9178eaa9a4748bc6914cb39d7232ca79fceb91d5a48bc79f4d2d9d7234b2662d21319893c6e756922f1e35345e756922f1a2d32e675c8cb89e3b3ae478e4ed59d5a3b52767cecf1d5a3c7a7f1cead1329342e75c8a42a123484c55d4cd999b22532665cccb12312f9e66c894e9d4f3ab44cc515d9d5a26728a8ceb9148933ce75c8a469b63484c55e5149a4262afa8ffcccb122d30565398a5524772a4491d4c89991235ca6e7cd91096e373c60a8fba9ffb3eb46368c73192134669098a5f14b629e45478ce719d234647fe8abd23b647fa6f2d1c31bc9309e0bb92398e02018468150818e1636cc82f90e6a36746cc2cd87149dd73bac37f4ef59dea352a66fce3b0a653fee0bb8cea9d670e2467a8081238614cc71d8eb29ba7374c67f4e078b36381a8bcc6bb0a121af428585070a0a39dc3808705009a04cc6ce812d029e37bc07780f701ea355437d91791ff6337c381908124721c5266fc7050e023fec66f87170c4232bc3138c950dfe05dc61384f92292369438a8db1070a33cc824853308ae1c3a613c7050e0205dc7fd8cdf0e2e18846578627192a1bfc0308ceb184e41546d89151070a45746fc81bb010201c4753515180c21bfc38a84fb0c0e454471391c301b641242994c279ff61bfc613871509f6181c82e4c278e0a01840bb8ffb24720e141b8924103ce06ec8638f7901b20aac7af8df9184e2f2408a871904aa0da2920c0610e0a05dc67f8e1b23163c0460480af1ef1337e3808cdf06fa48e4381817703d2386c0308ceb010201c41b8923f9c8a3a9e8598f78a47318846578627192a1bfc82a84eb2466435c82e870b1d1201846c28295216e439c06c80d51d3946ee37f90d720ba46ec3854da58dfe13e46d24cdf8c4e188437f871509f6181c8408e2719be1c0c0bb81e919fd45e628485070e021af435d9179009a053c07b92390e1609649184f138e1e2c2c84691a0a47301340a780ef0dfe1c548d9859b0e1d45e628387010d7645e42848e771b3a141c380804d029e03dc07786ff24723c842828705025e40346c387170e1e1b1435d86b312a6142c45489a513be) (ReplayFast.packedGroup 6 0x487a613cc270e01304e382870b0e0201843818ffb1cf205dc80792391bde03dc9498c1305da0e3467f91db203230cc5f68bf31f1636146da4c158e16299c86d8c14a5871c04077806d06e2371a960c69d1c1d4afe38785970e023db46818def1f0e330c2378477099a316494d91611add36966d286fea4c33a740b39260a12b3b3c66c8f2722ba26c47978f1d199624bc4a48f251d4e26bc79c8f331e8a33cc6ee8f2d1da6454452f8f3114ee346c609901f1e4229644898a7312562a44789894514de34d484a8a54a3b71c140bb91daa57b17fc95dc46d1f11475e6f780f51c221bec2ff840323ad4ae66be86caa56f1c3c2d08c44a50f1c340268331250d3cd654b8f349b4b11bc6d24ff9867e324a6c7c5991b1d311637d84491986406c62285cb0b923fe47c252b58e2a13f43808e3b1c9640928c8c71509fe4642817c70100c201148179064a56717fc84b502f8372387a69bcd371fc5328674483031dd543d602690f51ef630a469752738e1a2da494785790bb22e9485e92729a8f470c06d8532a51f1c34947905c99530a2c6544df58e02392c67551838a0a1c14306870b0c0e3a24030804d2306431c12c92171bea38147a38167015a0a2c82f82bb041a351c65052678382080c9334dd59d1a47fc4978be7129234ec8ae89b11bbe3ccc7a28cf314be29dc7678fd719663cc47f48d25245e244c4958945099e35cc42e8cb1175a3d546918dd51d9634dc7f189ad1e9e3d2465b8d0b14b634645399253242629bc52a901f19260cac81752b194261414285870513be22a481192a0a39b1c5c33591cd1a3d4a9e9538700a55f3db472590149f0f37bc0778f8698d71bec387901b0b9617247fc8c6a9ad70704933528d80d64a32734c717086639a46ba8d6aa55b3db40cd8d289e2f1c3c2d0927a99cf339c8a44e499e8a33ca8f4c79123d143ae87586faa0f741ec72450d180da4342621ce45187e324a874ccd91e4e45744d88ddf1e663d146798fe91a4a48bc665892f12923c9475389af1bba3cb4769915114be29dc7aa8d231a5624ac4a28d351fc626b47a78f49196e342c52d8a7315224a147678fd719663f6c68d90cf21d23f8273ece7d18863c5a717c7170d561c5c28d8e80a11f39c4647514d86de4532877c0e902fe340a674d1c308a6419c8254d1b9a3633a48778a8e97c72f8c5f28063211d3d4e8538c9110b610f442e502599d640945e78e42a33f32e48d48a75151a2a1c8cf8f531b6242448c65229a16e1bea654c085014149268188d19200a338a634c6ff0c0e4212888cda91369376e14a8f62a1b33bc42cd90d8a4371c5470e8e111b9146760bb915aa45b03ac07b9035197e03d437d89df12a61c148278cd91e4e45744d8922d245e332c497894920463d546918d2b233a486c75389af1e723ccc7a28cf31bb63cb4769915114be29dc7678f2f1e3a3f6c92b903122223c84386831f026a39da92bc9df0e0a413c66c8f2722ba26c468e8d25245e332c8118f551a4634ac49889491e4a3a9c4d78f391e663d14679919d1bb63cb4769915114be29dc7678f2f1e3a3f6c07b80eb206a495a672c7150e1e1684672842d085e31a481d92491ace42746d5870d195219a402683311f6e48a4717860d1c8a07e4385527ba4f61c3a91fc70b009a36bc8738c93042648fa8c1ce890c1a460c38552ab9bde430a954c65b22214a9e0778d60a4ff115c93f52a5852a495492d870aa5474a6c36552a199b23c9c8ae89b11d9e377c79b8f1d23fe3fa4692922f122624c44a48f251d4e26bc6ee8f2d1da6454452f8f311256251469a8fe3135a3d3c7a48cb71a16296c68c8a79230e32d47a58ed51d9637546918f552542216a603ccd91e4e45744d88ecf1bbe3cdc78e91ff20463fa44548d25245e244c49889491e4a3a9c4d78ddd1e5a3b4c8a88a5f1e6224ac4a28d351fc626b47a78f49196e342c52d8a79230e32d47a58ed51d9637546918f5510b621748bd80851c8a323c7bc82ab180d4a8642e8439087640ca94fccd91e4e45744d88ecf1bbe3cdc78e8e8d23fe24c44a48f251d4e26bc6ee8f2d1da6454452f8f3112423e2c495847508e625148198d35212a346294ec69d0c421b2a94dc6230c62325294cc1531d4a4a5e6be91b8a3b7462c8ee813f2481302667a8e4502ee412c70f8c09027e14147cd4dff9b0a10246ff516d9d12047c7754f29809a44948148f7a9d733d546918dd51d963b5454b84fb14263d2c65a8cb914ea46a45489285151a467c8a48eb91b62400c794916d219e42447f08f5323b63cfa94ad18d1981400e64a8d69200549c675292711dfd2f7605681331f952eee306859b0d352f467fd8700a07f407c86d8d2f1aaa391401e81d1181f079473a4f7da0ce412a7b3ce5d016e3f2a92bd0fd24ad30de38080f706ea371a750c70b0e1a0acc0268f031d42096461b8f6701ee03ac5d78f7d1926303c176903f20d62f245e8904718561c6482f8703210201ec5dd4e5f8e2a32448c28e5e9f5711b437d520d8e1e3bc414a920d1f553aee07d8eba9dbf354c89d8edea25f44bc38050a18c1210247c051558e021c0c0bb81e91ff6386c67f915506e23c041df90a0a52735549498c929eaf1c2c38b817703d2403c04d923920e233bc0148c1f00e201d40d581ad1822323c5f88e05174e052c09f8ea51eae0ef438c8c9305da))) (q (q (ReplayFast.packedGroup 6 0xdbc6e34d5f9abe1c342da87030e02409438281771b52352c1b891971e4233d472291fb0e02142c2948f571c3e0e7c778814b028a44aa604c7030e0a05dc7358c3f201947ee38087050e0605dc6a5837119ea391437f8da901ea1bec85b80f71bde3e247c58e891cd647ec2858f5718120a547af870b1bf2180c84b4f218dfe13e422b85330a1638ec74c4d5f8a0a357a8c3ce3b1d7d357e54b87030e02409480789b712421bfc5a68b7b1a862694767870513be05dc811904f1b523f5c6a58fe901ee40d46af887501b643c406a80d914263d545858f1d1a4e332c4a48cd91362377c7998e4917c213ec5b591550e2e34548468d0d197e1424285895311523c9469189af12563a646ee894503ca3cb47f3923b135a297c7a78f311e923d4452d8d1914f2461c5408a7f196a3d2c76a8ecb249e242c4848f21022e08ec11a87189d331c041b887051d321c0a8aac703070245525f0c70106e21c143818d470a1638ec74cd1db07320e248cece451cd5357e38080f50df637bc37f84f908063e2c06d8def1abe1c041b880f70e061c140bb91c30a66142c71d919d0e2e39ac72283891d3139ae381870502ee3f2c61f8141027640a41b2519d8e064a4c1c0811919fd4566381839d25524562812c5050e0640945e78bd10e09409681286ff233a14148d9870b0e021c0c7359067242d39ae382804d23661c2c380871509f6115c72191f5244a05bc28585331cd638ec5f09240a33b141481287030e0a46748cbc16f22d1467637f91b314ce26dc4d28ecf0e021c0c38a84fb0e1a4674807919701ee03d437d92a91a9a248487e91ff129233644d88ddf1bb2277c7998cb310ea43c468e870520463d5469389131256251469c89af1bba3cb465e8fdb206a2da45a68b7b1a86284c285923b14be29dc68d8c130e2e34546868cbf13be26dc4d2870101ee1c5437f870d01ea1bec9548d4d12421c0c87e91ff129221d48788d1d0e0a408c7aa8d27122624ac4a28d39135e37747968a13247622a49278ecb1a6e26b47a78f491ea2296c284895316163ae2609c7050e0607a46095197984e1414382519d8e021bfc38a84fb0e06115c2d091f51b2e1804282870502ee46746134ea59cca387c09781c51d7d409637f871509f62da438089b70e0624845a68b7b1a86269406d90f10a12351c509850b2502403c4a98b0b1b3238ec454870513be2f3c0bb9023209e309c8d99065204a3fa407b870b14ce304c37d887524ea40d438b8d15211a343465f922d24ae42540a3814502764aa46498fcb1d4a1c3461e80b9232d34ee1b3814706bd46766f780f501ee1bec2018f8b233a337c8ad50279d12470c05b80bf1f96409c0a1912aa1231c542778e069e47114c93c4cc5998a3c8a69ecd3d2121336666c8d3a97cf2f9c69d4f2799b23c9a695cbe71e4d332e665892ea3ff47fc4974eab9d5634aa691cd231a553c6e78d8d0a9e833d046854d419a82452269fcd3f1b6132f665e8cf2997732ec8a84d3b9a764572793cf2722b934e669c8ea69e4b3c947534d279a4e48ba91fd23f0df934d65e78d34a4834904381528ba5161bf292dd25b0df949e693c86fc9a13114c68451ef8a2e47ba8cec1d323394a3694687009dcf3b9c37f5003a0061c5276fd1c31dbd4a4e9498704a2c31e748b04dcf8966373a680cd010e2d494601592509deb3bd43804bfd97fa1c5a8eac28d23a930865ce8c20a053062c81452bda57a1bfa78bc6f51e2d43be87787009ce739cc38050d98b424362850d0a10dfd49ee378927a9bb7470c6ed4f479e8e1bf27e7cfcf0e29485e2859216a35f46bc6a751058dc644126c7c42f1b1d434615790d09d770cac75d4bdd97ba1c12936c50724d945e66be9178a36b46d438b4de3979e378a60ccc190e2938d671a86fc9a6b1c5437f8e071aa61c2c8b18d7e9a4b277c38290231fd2349491789131256251469a8fe3135a3d3c7a48cb71a1647fc4978be7129234ec8ae89b11bbe3ccc7a28cf31e4a3a9c4d78ddd1e5a3b4c8a88a5f14ee3b3c7eb8f1d1fb649228aad1550e09318e37d862b0af216d494e86cb1f5a172c2e486cf0cb2125c86e8cc318c6106464d4e999c76145c8ed507f8e2e1c0c28b871509f641fc74c85329e03417c04e4dd3817a3e6a77fc1771c76143c77f8ea52092374c6188d54a09338ec8248f011c353c4e585870514ce30545398e4515223c4c5378a55203e35546978fcb007a303a7abc0611b320dc428287050a1642ae60490aa9d3319ac27d91e71c4635b42438c56a0fb4934365907d23093fee382870b0e2e1c0403090671ff607a40bb9069242e304483280710e1a36cc37d8e991ead4986269838d1f16361404d809d01b203540d592611eb1487e4ef89a51d9e254c382904f19b23c9c8ae89b11e5e3c748118fe91a4a48bc6658913126225247928ea7135e3ce47998f4519e63f6c49589451a6a3f8c4d68f3b1e5a3b4c8a88a5f14ee346c3808c27136a3d3c7a48cb71a16296c5398a91250a429c6de8f53243e2fc45f9837b23424a1c537900514aa346480f8a971fc3013419890faa50b277c66c8f2722ba26c438290231fd234949178ccb122624c44a48f251d4e26bc79c8f331e8a33cc49589451a6a3f8c4d68f3b1e5a3b4c8a88a5f14ee3d3c7a48cb71a16296c5398a91250a3b3c7978f1d1fb6346c8188fe121d6) (ReplayFast.packedGroup 6 0x2f448328d4719e237bc37d919720e2424c8f385331c6e069c040913b24e23e2c763846f254547ee81292970a2e1c1437f84eb08ae47ec0e98532a52f1c0438281770e2a1bfc38b81e900c2309c8078cf101ee46cc6e192930e160e3489b92971d7d47ee380870502ee1c5437f902509d61684030921b1a0633c47449001029605040a69298a04b14148124e998aee449a812c6ff204a12c438187011d32018480791fb1b221c140bb8f290e1a013419891171cee095412d8d2f21da04b417583851d6a35e45e48df89e531c0437f902509621c0c74c8f290e0a05dc83286fb17a20dc40308da91bde455438b900f23f61e0c6c8852d176e3bc47938f010e1614d42bb8409200e3a241758f711f0e34bc6408cdb1e12318494d50078e0a46041c483851c8a324c6aa831f200e3e6a780c7010e061c145e8837100c236a480791fb06023f3c8b391131c8a0e1412b8e6b1a5e079c0f281a5007a3c02793c6ff204a3a6479487031b2212c438091550e2e01843828da917a214b45db89df136e26944a9904f1e4e26c46ef8f33124221d48788d1d20463d546938ccb12923c944d78ddd1e5a32f40bb90650df642346a18d1523f6403c81a8783169a2dec1d092a90d1e166c34290fd0e16299c489910912562a5c4a28fe7135a3d3c7a48cbb14be29dc8558f8722b2074c71d8a131ada3d4428590eb14b622a45398d171e7a2c2c8798a9114de331c78c8ce7151a34fc6439294a157166c53389df136e269437f90250962254c382904f1e4e26c46ef8f3312423a6479488750e0643c468e90231eaa349c66589491e4a26bc6ee8f2d197a1c0403091fb21fa244c49589451fce26b47a78f491976297c53b8bd1074236443859109152e3bc40bb90650df6455438b908d06e2350c68a8da9201e40d45a68b7b216e361406d80d91616027450980811ebe3d448798e451956296c78c8e6b230a29cc66081e521d62a442858ce711523d0c8cf8a8114fe08e41198eb4976f16d45db870100c2403c9138db90e15489e1809167244e444a5dbc5b50e021c140bb90650df62f441b880611b520e8c1d0839d1bc22edc8e1845321552ede380870517a20dc45e780611b5205dc80791fb225635f418f814b02821b2c64992991eae3b1c0f381e501b23e6c7d480af015a39142e68f5f1d3a3e7a794c70100c212c43c184b5095e364479485050e061c0480791fb08ae1c140bb8da91a9637bc07a83710df6100c5db927d188a1c340268d8705d634ba622c5b5188949f6382859d0e160c047e78c411c8a0e146978d551926052c7cd8c39226d311637d8c451f52170493e4bb786e21c0c38281770e2e0e046e181e91f8e2edc6044f2989621e0c25a84af1b2214142d087030e0247ec22b870502ee36a46a58def01ea0e8437d84031e521c5c6c3870d1b1e4ade37d92b7085a47da6c3c701009a0cc473b8d7919b2449484e85b9205206ec7184f298e021c0c3828da901ea1bec0bb8d4b074233c480791fb1e52361c84c4e998e0201842828e989ff341ac38c83471ff1336666c8d6720c53a6674c8b690e2a1c0437f9025096236444db870316f6350c382817719ca21d48788bd1184e403c678906501ee46cc37d870b14ce41a479487171a2a343467a9109212a4aa43864cf58ec20bb467a8d2f192641ac01e8041067e3ad284ad08d0e0a465c5099109152e43ce4ef89a512a61c14827892120463fa47aa8d270dfe1c0407b90fd122624ac4a28fe7135a3d3c7a48f511996252479289af1bba3cb491d9035169a32fc79389b11bbe3ccc7248ecf1fae3c747ed8177161643cc84a925714fe34bc6aa8c93115230f46e94ce58e021c1485d8bd10e2a168422b87831b222f3c8b191b323ea390c6cb870b244a1c348008d7d06561b2c7638ce50d9a406a672c7050e2e07a474d4e998a0a3a62916cd7d226d3a665b487150e021bfc81284b112a636444db870312422d345bd8d43134a1c144ef81772046413c7f4900f1a06352c67880f7236640d43858a671d3221d487880db1eaa284c5858d271e521c5c68a908d1a1a48b465f88a9212a03046974f298e0203dc381870502ee07a46e18f29226e1c340a581410b6a4a6274cc7010e061c140bb84b10e2a33c48d9870b1a0603d437d8def1a96403c8e18783096a12bc6c885a123ea390c2019163244a1c342da8e990a16339495b4e998e0203dc381870502ee1c5c0f490271cd63afc0e2929899b30134198923099eb0d7c73682ed1a5d2f86176835ea04f030481351a7a236053c6be832b234e1b2a812c70100c24092790cd551cc93dd67ba86faa04b1c0c3809025179e3662906cef1241a17548934d5f979e3a243448f8ea04b14148128d5f1e421c0c3808be119ea485a5f0d0251abe3c848aa8717211a1c0c3828bd11a8634540268da910ea403c8fd90350dfe2d345bd80db01aa03645f08a13161613ec5b58d0d197e277c4db89a50e0a413c490870321e234748118f551a4e332c4a48cd91362377c7998e490dfe13ec7678fd719661c040bb90650df62f441b88da91bde47ec284850b12a622a474c8c071e4a348c0f2890b121243f44d7892b0916045c0d18ddd128a459c7968fe70e16299491d89ad0a763f6c7a78f951e9218c47a890e49e43141438087030e0a05dc6d48d4b1e42036c8cb4d5f8a0a357a8fdc70101ee)) (q (ReplayFast.packedGroup 6 0x31ce7048e5b0b82305e8be8c6ea43f284c95c845311521c048fa8061238642ec43a8705209e4a5c4da8b690e2a1bfc81284eb1d1a24845bd8d430e2e3aa46868ba50a12254c93b921f0eb607bc0f68c1713be4a5c4da89a512421bfc8128e8d23fe1c14827894917ce26c46ef8f3320463fa44549275122624ac4a28d39135e37747968cbd2476297c4a98fe7135a3d3c7a48f5114b629e438b8b6916f6350c7548d0d174a3b3c7eb8cb31e621c0403090bb0e2a13ac8d990931c3a365c3858a671d1218049128d6514e61c3454b8c73194a03ac88d8c951e1e01045d68e7521a531ce4a9871711521c040308705209e408c4ef89a51b8644dc7cb835f1afa0c7c6028d670d96324c7048b0b203e31cc52a8ce314de484c5d68c9521d23e6477b527793be26948ff894917ce26c46ef8f330e0a408c7f48453115249d4489892b128a34e44d78ddd1e5a32f491d8a5f1fce26b47a78f491ea2296c53c8ecf1fae32cc79891c30e02018443a859b0b2a174c3858a6715fe2c2c81892771ea6485c655870d152e349290fc6ff204a13ac28489530e2e2da45bd8d431d5234345d28a132572114c454870123ea01848e190bb10ea1c148279297136a1c54490922d182f2f3c32d865d0d7a3bdc60b8fb725232c2c9484c1793be2694746870520463fa493a8913125625147f389ad1e9e3d247a891ff12922f9c4d88ddf1e6634e44d78ddd1e5a32f47678fd7196648ec52f8f310e020184306870b14ce2c2c902522d8e2e1c5427591b3212638746cb870b244a35943868e9b23723b1c6e1922d0d954ae638080610e0a1c5437f92b9195a03dc1958dc71b92340c60b91b306ba1c2c12c870d0b6a487c06d90511bfa07dc36587171c76426a90fc7150dfe1c048fa8061257203dc6e491b30e160cac6e38c1706ba359c12c870d0b6a3ddc2ca8b0b14ce21d494b8b69204a13ac746892116f6350c509850b0a6641fc45485170a123aa481e8d0d243e2e9295cc7050e0247d4030912f252e1c5437f902509d64ae406d90511bfa07dc85d87171c7619ac8988ef11ada027c62b8d7108ee33c467c907ca2631c5427591e719ee1ac48238ee0a57347d443a9297136a1bfc81284eb1426142c29988a91c76145c28492b8a2e7487c902ceaf25094ae64ef89a512421bfc74691ff0e0a413c4a48be71362377c7998e491d9e3f5c65989531e4a26bc6ee8f2d2476297c79890231fd249d4489892b128a3f9c4d68f4f1e923d4452d8a791a361c5c5b48b7b1a863aa46868ba50e02018438a92b91de2166c2ca870b14ce29cc5489053235e2f3c32d86871d86370c7bd91370e1a2a5c18f8c9317c2407c6b3825704ba29547d68b0b14de3abc90991a1250a2eb457e925301ea011474890850586080c0968fbea35f1c5c5b48b7b1a863aa46868ba51d1a424c8d750538e0a413c2d790531ea62c2c94251af92a61c048d780eb237248128d7c70b0e2e370c8d791370ec20c7c5f051b9994a415c94d91b8a35f299c38587170e0a413c38089a51b8644dc1af8d7d063e359c3658c931f5a2c2c7638ffd235e46247ce90a7185e43dc9428203004a36da95cc7170e0a1c0438a86ff25722f3c35f8ec31b863b847db84d118aa3e4482e8def0df63e4c0e08e909dc33a24306835f2163455c38552b98e2a38746cb92251aca1c3474d85b51d8e4ae489651f58e0a1c0438a86ff204a13ac2d08061243618048fa90b101b61974678867d1bfa07dc38b8e3b255a41bc77085c122e547d637f871508ae1684380902509d6018490d92250e1a16d4896832b0e0a44bc29985091c76145c8fa9131179e37c437d50b18e0a459485891f4a2631c5c38a85a10e0a1c0466c91310e1a0ef46f08f0b17c13b0e38080eb1d852f866e18be1192544c674d90571aca3edc74491131e17359c83151f58e2a1684275916523ea390c74492250e1a16d48008d7d06561b2c7638e9aa52f141438a86ff204a13ac380870502ee4a5c6c8816f0a163c2c0308c2717a2403c6788def01ee05148d9870b22623bc49308d4720ce387c8528e04a4c31c1437f84eb1c76145c8f58bdd0e2e3a246e19261252544c6380870502ee3c2c030871519e246cc61380f7201e13ac2858d9723ce359426b87171a8e370c7fd4f0b8e2a13ac380845700c23c2c2995297a04a1c1494b91310e193c2e26b8cf11e1544c638086ff009a0cc489884b11c06446c0a980f71d1e096438591b3179e2f42898c6ff0e2a4894380817709d601846138cf11bde388c26d9130a44b1834912870aa52f16d4380870502ee2da438a86ff204a13ac4908b4d16f6350c4d29297095e12d46728061184e41948078cf11bde03dc81a91b30e16299c93287171a2a4234335851723ce34347118d6d197e124c243922521d62a5c78a8e4d200633b42e98d1e9e2b21d425889530e0a413c81189df1e2a3a3418f8c930a1614bc80f88a914262c2c81b500389d61c543358e230a2e1bec95485b51c9a41348238fad0d3a17242e590031e0a48d46278cc2a4cb1c043828c2701ee01848078dc3226e35f48dc926499cb4a5c2da87010e0a05dc38a902500c23394678916499cb1bfc81284eb0e021c542d0806119ca12c438281770e2e07a46a58d0319e2458c8fa9001204e050494c52978b6a1c0438281770e2a1bfc81284eb252e145c8fd8061184e) (ReplayFast.packedGroup 6 0x166c34388750e16299c75780f71d762c2c8b94eaf8e021c140308ec30dfe46e475782ed192632c46b990851f221bec6f780451e413abe380870500c23b0c4ef89a512421bfc74691ff209e25245f389b11bbe3ccc72490231fd222a493a89131256251469c89af1bba3cb491d8a5f12a63f9c4d68f4f1e923d4452d8a791d9e3f5c6598f3106ce432412c870d152e2c2c90f8eaf01ea01148188dd51cca3d1c929905d04063efa6c5cbcf0dfe13ac0b785331c76284c3ab817102ce1c1438087151b160d441a58353237203dc7878b9f1f6e134482e80610df640246dd8bd50e192e7e380870501ee2f3c6e289df136a269449086ff1d1a47fc827894917ce26c46ef8f331c92408c7f488a924ea244c49589451a7226bc6ee8f2d2476297c4a98fe7135a3d3c7a48f511d9e3f5c6598f310c1a17e43858a671d76411410086fb0e1a2a5c9298b9f10ea2c2c8b94b9f9b4a32545d68b0b1a31362e38087150dfe42c47db84d118aa3e4482e8def0df601140358e6503823e4a858ce890c1a42c41b351b98e0a1c046e1834301d605fc0978ec31e4202ec7e54fe18dfe4ae40b787150a12254c81284eb0a6638ec38b8b6916f6350c7548d0d174a142c4548a130eae05c40b38705209e4a5c4da8e8d124226948d9870b14ce3f842d08fef0b2a21d482991b905f2362c38080f71d1a21d40b78a131152299c3858b0b22e5443e61080a0a2e71c0403089df134a1c1482790231fd249d4489892b128a254c7f389ad1e9e3d247a891ff12922f9c4d88ddf1e6639247678fd7196634e44d78ddd1e5a48ec52f8f3122e5487e4ef870520463fa493a8913125625147f389ad1e9e3d247a891ff12922f9c4d88ddf1e6639247678fd7196634e44d78ddd1e5a48ec52f8f311ace3eb45858c711ea64a126c5c9df134a3a348ff894917ce26c46ef8f331c921c148118fe924ea244c49589451a7226bc6ee8f2d2476297c7f389ad1e9e3d247a88a5b14f23b3c7eb8cb31e621c048af837b1b7a494c5859030a3731c2c37f90930e2e2da45bd8d431d5234345d287051d1a24848dc8e8905da47ac7118def09a23c8482e8d8aa3731c2c38287012372013412c8367243e370a8dcc70100c2299c38589df134a47fc382904f12922f9c4d88ddf1e6639248118fe9115249d4489892b128a34e44d78ddd1e5a48ec52f89531fce26b47a78f491ea2296c53c8ecf1fae32cc798870d152e46e46e183671ace3eb45858c711ea64a1481880f5008a00949298f0f1e423d1c101910e9fc31bfc8d9870b204a13ac84992b902de1c5428485331c761454289871716d22dec6a18ea91a1a2e942858a130eae05c40b39297136a365c70e8d650ce213542688e890c023f845cf909d0b6a1c340fd9286973f1c0445487170a12254c07b80610e0a3c3c533870b209e408c4ef89a522ae0d9c1a58dbb0df62e7c02690451cca0dec7d48d6b1a052e7e42e89210dfe3a348ff89491fd249d4489892b128a34e44d78ddd1e5a48ec7f389ad1e9e3d247a88a5b14e62f9c4d88ddf1e66392452f8a791d9e3f5c6598f3109d61c3454b8b9f10ea3d549278ecb1daa3d2c65a8cb914de484c5d68c9508ce3e2c1ff840120652e7e37f84eb1b4a100c94d8c9508921b2c3528ec09b771c2c0228025040a3d1c6dd8b9f00253f8674487170e0a1c0481286ff1d363b1c7f085b50e1a013412c8367208e487e1a180eb1e413f8674487010d96455c1b39141208e0d0c31180eb1fc21c3295cd2b90a621c0403092b9238642ec22c8451252e1c5437f902509d6487c65680f7065647d42848e03029e40f466d86fb2242166c2e985d90e1644dc91e86870d7a4a3a91ec5170e2a19ac275909320fe41f41a786b31ccd4486386871509d6479c67b8bcf0d7a3a2482691211b8947d694b89b512421bfc8128705209e4ae48fa8b690e2a2dec6a187171d5234345d2927724793bde82e86faa4ef284c746850912a649da91ed21f06561c0407b92b923ea21d438a86ff247a2f3c2848e03029e40f435e870d19b61bec6f082f906ba37142a18feaa47b1c5c5b48b7b1a863aa46868ba513be4a5c4da89a512421bfc8128e8d23fe1c14827894917ce26c46ef8f3320463fa422988a924ea244c49589451a7226bc6ee8f2d197a3b3c7eb8cb3142648ec52f8f310e0201848e190bb0e2a13ac8d98e1d1b2e1c2c53392251c9a3b948268d6514ee1c3454b834d161609747048d1b0a12254c787903d1fce26b47a78f491ea2296c5398a9121a607bc1e88e7515fa48f2869c9df134a47fc4a48be71362377c799870520463fa44549275122624ac4a28d39135e37747968cbd1d9e3f5c659923b14be3cc47f389ad1e9e3d247a88c710e2e1c040308c111a4a338c57e9285079a0afc6539189191d487e509870100c24ae48e190bb08b2114438292970e2a1bfc81284eb243e19ac28b850921a63bdc849907f1c463e6430083d320fa44c66be8e4c9def1c542cd870b2572174c4a9870123ea01848e190bb08b21144382904f252e26d437f902509d63a344908b7b1a862f3c32d86bd0d621a1c7618ef7208e363437d8f7b24ee49ca7ccc7150b361c2c28b866b09d6424c7118601244a41f43868d7d0d6646e48239136a1a7145c38a866b09d6479c8828cf7179e197435e86b11d1248947618ef7208e0d7c38686fb1ace))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0e6c884b10e2e1c045e780611d8645cc385928306621c342da8bd4a50736441b08d670d7e3dda8b9d173063e0cc4195870d25062f828b9c701226e37f407b82f91c060d748d7c70d250716d48ab4dfd868644746ab5093a5721c1438b8d912126284c06d8dfca1271c0438a89df252e26d44d286ff257212c44a98705209e24848128e8d20463fa44549275122624ac4a28fe7135a3d3c7a490930b42018443a85a30b2a46cc533870b09d61c5c5b48b7b1a863aa46868ba51b22414c941911f063e0cc41958a97235e3a9490f8be101d62c2c8b9511f9616447a941c9a51242409437f8e8d252e26d438a89df257212c44a98705209e408c7f49275122624ac4a28fe7135a3d3c7a490930b4221d42ca871716d22dec6a18ea91a1a2e948d98a670e16414c7a885a323fe25245f389b11bbe3ccc79289af1bba3cb465e8ecf1fae32cc65d8a5f1e6212d42578d910e0213ac06a80d91616447c198832b0e1a2a5c8d792a1250607b4929928501ea0114921802504063c3c6978e9d1b6d447e6c88701181a44dc88f9172a127277c94b89b5134a248437f90251d1a47fc382904f12922f9c4d88ddf1e664ae425889531e4a26bc6ee8f2d197a32ec52f91b314ce29dc38584eb21263b3c7eb8cb31e621c5c5b48b7b1a863aa46868ba51b221c0438a8e1d0c0248943868a970b6a44b48ab8ee1063e0cac5f0834d245a3294075911b0a5e07bc64a8f0f0082284c73a8bad1ea2296452a8a7324dd4ae63828701252e1c5437f902509d64ae40b381710eae05bc2858fe10cd6145c29985092386114422c8061217642fc6418bcf0cb61af43588ec3251a1bec8c1859b0ba61764343870b1b1a399c9479085069e0964658836705f245ba8c1c7050dfe409427592b902de3f8428b853323861c542858509252e059c0b887570e02115c03090bb217e320c5e7928d0d621af432e865b10ea254c33588a91426413c4da8b691d1a24845a68b7b1a86269467b860d14ce460c68a8d8d211234342e0846f16163d4c7109285197d460e306870b1d121c148e1928d0df61c0422b80612176116422885170cd613ac8c1834f07a646e473380f7208a17542e0870d182e396a8c1ce890e02018485d85170cd613ac1b391831ace31cc3864c8389d6145c299845723861c5433591b32126479c711870b0b46174c7448601247a41f41b386b304b2095c733870d19064a6c6b98c5f1e1a48dc0504fe1a52e26d449086ff204a1c1482792b902de1c545b48b7b1a861c5c7548d0d174a3f8422b927718e23f8438b8b6916f6350c7548d0d174a409495c9297136a1c5c0b785090e2a197432d8bcf23861c0422b8061217621d437f84eb0a16284c38292050c1a3edc35e9290a40b1c148e1928d12a61c0403088a9209e1bfc7468921134a2c2c533870b13be1c148118fe924ea244c49589451fce26b47a78f491ea247fc4a48be71362377c7998e491d9e3f5c6598d39135e3774796923b14be3cc49024c719fc2115c38b8b6916f6350c7548d0d174a4a5c4da89210dfe4094382904f257205bc38a92770dfe46cc81284eb1fc2115c38b8b6916f6350c7548d0d174a1c5495c9297136a24846cb8e1d18e2142438080f71d12277c4d28e8d23fe1c14827894917ce26c46ef8f3302de284c7248ecf1fae32cc8118fe90a1622a493a89131256251469c89af1bba3cb491d8a5f1e62299c53b8d1b0e1601848e1871702e2059c4a98f0f1fce26b47a78f491ea2296c5398a91182207bc75290df1cea013452a870d152e29bc6738a8d242634cc5d68d69219e39f49278ecb1daa3d2c65a8d2d198e321c7959193198930464a9870101ee3594533870b2386018485d887502de142c4548a130eae059c382904f1d1a30448af8bdf009a04f43868a971ce23f1c585870100c2304445489a51a4a434c57f4fc794ce1c2c38b83671f8e359c7048b0b21ee329c8b94bdf9e1e1c2c38080611e8e387c73280ab038a06fc6d98ebd18aa3e4c5ef8353183a44528afc70101ee0184022915f004a387c732837b015607146478db31d7a2ffc0504c718dfe40942758d971aca387484991b31fc2470c22b871716d22dec6a18ea91a1a2e9438a92b90a164a5c4da89210a123a24533870b0e02018485d88750e2e05bc509875702e2059c3828c7103de401407581452192381470f80ab015e02b46d9905f221e1c62802c7010e0a0184752871703de1d6c533816f1426277c4d28e8d23fe413c4a490231fd222a493a89131256251469c89af1bba3cb491d89531fce26b47a78f491ea2296c5398be71362377c7998e4914be29dc3858ecf1fae32cc798875702e2059c7878e7514aa29bc86f804d0e1a2a5c9099005175a35a48a08d6706a638247cb8b0b0572338a752c0f5008a437e86f8e6498e3254c744870100c242ec38b88a90e0a413c81189df134a304474d8ec70d96362c638804d04b23a9488e836698e33a347f49275122624ac4a28fe7135a3d3c7a48f5123fe25245f389b11bbe3ccc7248ecf1fae32cc69c89af1bba3cb491d8a5f1e621c3454b8623253645046b38e09161631c4671cce321d1362e38080f5008a3a927f0c71716d22dec6a18ea91a1a2e9437f902509d61c5495c816f0a1622a4509875702e2059c3809297136a3a3449085331c7614247f08bcf0cb6197435f8d8b0b42) (q (ReplayFast.packedGroup 6 0x13ac2998d471aba465c7418ed721763d8c23b8d850df64aec83e4ddba04a43fc28b870100c23f5c89785d31bb633b48498d1ea1ff1c5c2cd870b06021c042d0868d0d1e01842d185950dfe44bc7eb90931bb643fc6c8836506be35f418f8d6719260df41d68371232a12c47bd9072a32b1c5c7d686cb1d8e3ff47cb8ca321ed43fe380871700c2424c7eb912f0dfe409427590ff1a8e47948ca8d7d063e0cc47f2870d1c52488a8cac71706021bfc3808367232a359c38685b51f5a40e46f883ad0df60df49548c931962421281cc71706e20e7481c90f71946364a87fc7010e2e01848498fd7225e027c04d90b11b0a14cc7c491e51bde371c87f8371073a40e4605920e9bb7166c3858301204a14b4380859b0e1616846ed86fb00c244ec6f291c31fae44bc34786850b461bfc2758d5d1f123bbc23c84771bde11b464a85231b52371c68190ff19620dc41ce8d7119263d648569184a28b142481291450dfe4a5c5dd90cb220b12d42578d910e0213ac0308517220a19ac382912f1fae362c6c48ee10d362f3c32e8cf11b9237c47b68ce1213605dc6f79015221632c48e690471892121480685c11af235dc635870c9dc31c1438080611fae44bc6c88517220a3a2430692250e161c342da8ee1225a455c823906b063e426c7638c931a96340c6158347074605047e28f9b177e02b482f4d898e0a1c0427580611b163f5c8978d910a2e441433590bb1b121a6c5e78cf11be2338484d86fb196241846459047201a0d7c6bc8d671cb5362638080610e0a42ec6c58fd7225e364428b91050cd61a24249848f0c1a4894770912d0e161c34676904720d60c7c6c48d1f21361a7464985c51a96340c6b4850b068e0e8c07a81410296450c85f8bc12531432e37f902509d62eec8a28517252e1c146a386ff204a13ac28b853302de1c042858061220a19ac85d91971d0607dc86586cb20de3a9434d909b1ad235cc37d8d4b18ba0e8c7b54bbba28a4a5c380870500c244bc296870108ae01847eb91c32176409433586ff09d648a434d8bbb215e1c2c34e86cb208e35f43118e5ea28b4a5c37f87010e0a1c5c8a2852d00c2362e6c884b11c421c342588d91225e45cc6dc870a9c431c040268331224a48647015145a52e1bfc81284eb0e021c142858509228a470c22b806124523f5c63b869b1aca388437d902f1b15388638287170e0201848498fd7225e1bfc82e90b708f23e246f7846d1b8e388484283a322c63994658809b009a324c3868f591bc208741b3814906bd31de38287170a121c0422b806121263f5c89791c32176148c22c84510a161bfc2758e890bf2183434190af0e1631dc65882951bb641a4649809b0df60df46c28ffb075a0dc47c590ff1a0638847b68d711cca3ac47d8916b19b60134624808508e61c3471e8c8f25363e946558fd29f171bfc6f78d3b1f16087491551458a124a5c37f902509d61c043828061228a3bdc6d590890d35388638087051fae340c0e081b71d3542266b28d47225e3f5c8f284d11d7e3e4482e8def0df6340c02281c11cc936ae94b87010dfe018428487170e0a1834385912f212645cc77087570b6a397e8ca870c9def409494b91450e021bfc27580610a12142c38290bb1ded424e8978fd71b853bde38086ff00c21c5c8978fd71b863b8434d8d65216214cc8f284d11b163bda858c16f1d1d3b86770875721613f5e38080f706de371a8a2c70100c21c5c3828bcf0d7e3b0c3448bcf0dfe1c046e48df1240e3ddc07b86fb1f02359c6e18409228a34ea865c70100c248a2857d1c309d618343008d690e1635cc14a90aea4531bfc5e786891b9237c46f792291f013a3e0ec81f6a52f141494b4e538e020d7472982f91d1e03ac86552b99d8645ca94bd2970a5a4ae294bc9df252e26d44d289210dfe409474691ff0e0a413c4a48be71362377c79992b90962254c79289af1bba3cb465e8d911d9e3f5c65990231fd22da438a84eb169a2dec6a187012126423433585171cbe2f3c32d865d1b56345468690890b42166c6b688750e16299c8538c571fb63d542378d731a4e3884645869d122632fc5408e8112562c2c285852f1bee22a45098f7b249e3cd2844c7150cba19ac67b84870d6242226d5c5170e2a19ac25884b51b221c042758dab0b361c2c0308ec3247a35f418f83310656324c3868be1195e16d46b38edd1f5a46142e486d10dae172c6378cd122fa3a2c6258e58a47b12c46c88701181a44dc37d8dfd01ee0be4701814f1f2637141ae870d19b633842a186231fd536ae380871519ee01843068ec322e61c2a72fc5170e2a19ac6c884eb23ce388c2ca858f090e180462b8e5f1b5635d4926852f247a44c2849c50b0e2e1bfc4909025252e26d495c8b6916f6350c7548d0d174a424c29787150cba2f3c4ef89a51d1a47fc382904f12922f9c4d88ddf1e6612c44a98f25135e37747968cbd1d9e3f5c65990231fd222a493a8913125625147f389ad1e9e3d2465d8a5f1e621c5c25a84af1b221c045098f5114b629e494185a10b3621d43858a6700c2414c88f8a731d860c7c198832b17c2324c3868a971ace095c12e901f243e2c2c7d68a5501ea011474892a114de3c3c7a3812d15fa484c38c85cf192e40ca941cbcf0e2e12c46c887010e2a018476191732506370c07b832b1c0630343868de10df5) (ReplayFast.packedGroup 6 0x41448e185d70efa176422985d310ea026c4548b0b1b0a49d486a891306e224ac4a28fe7135a3cec7968cbd1ec61c2c53285931b7a3d549278ecb1daa3d347a48cbb220640c465f8d0d1a2a30646498d5519620ef48a98e891aba3e246b98def1e4231f478451538e0a385c89f83cf22a540c64ef89a523fe1c14827894917ce26c479289af1e723ccc8118fe924ea244c49589451fce26b479d8f2d197a3b3c7978cb31fb621d48e187010a62284c81889b51eae36a27b1c09b013e1c0438290bf0e2a3f5c897916706023d8c6b281ad1e221bec8668e451c3e3f04864c1670eae05148648d0320be3db403c8eb09f83336c38687151fae1c14380912f1cda3f046c68ced24423b1c89b8d7d0296050c7b28d031f921504956505193be269449086ff204a3a348ff8705209e25245f389b112a63c944d78f391e66408c7f4851709d635bc28588a924ea244c49589451fce26b479d8f2d197a2d34380912f252e1c547eb903516f62dac6a18fef0a6605bc7368d151a1a32fc7678f2f196642346a39051217642fc8cb81f7136a075c0ea8ea51e9e1bec7a490b71976435452f8bcf06e23cc492686cb21ea1c2c2ce85932206382c43a8dbd161643ac7a18f1b18e943d637d8701217644bc7f7871522ce0c046b2911321ea359c12b870d18da417c5e08ec1014a165c21f91611ae23ac46818c591bde330a6b7c6ff204a1c147f7929709d636442588d6f0e2e39b638a8e210e1a44bc7eb8c19212639b26b7c52d1add3fbe7f78fd09cdb1c046498d551a5e32c418f8e9102aa39b489b83650df6359c3858e89081234c26b7d2970e2a3f5c3828701225e409428b86ff096236442758d6f21763bc4642859d088210fc2238bcf0e1641f48b38d6521ea1c3493e8fb91d62121c7b69065257d49f638a8701190a0dc493e87049de3248481286ff1d1a4a5c25784b1096a42347788d6f0e021c1485d92b10e1616342c9809b1b0a21d489787151fae40d46c88b6b169a2dec6a1850b0a5e22a45099259214e32fc6868d151c4230643868c931aaa34bc18f8e9102aa336c37d8def235534c67848d311f0d4ac604f88750e0a1c0489787151fae40d44ef89a523fe413c4a48be71362254c79289af1e723ccc6c88b6b169a2dec6a19167060243d40d68b0b1f861c3454b89b5179e377483e8f2d1a2a32f46868cbf0a5e4ac26b7cef1252e1c547eb8705225e1bfc2588d911ade2f3c35e8fc306020bac3858d2f0f263c226b7c9df134a248437f90251d1a47fc382904f12922f9c4d884b112a63c944d78f391e66036c5098e491d9e3cbc65990231fd2145c275850b115249d4489892b128a3f9c4d68f3b1e5a48ec52f8f3116163bc4380912f252e1c547eb9035211a12d46c88b6b169a2dec6a18d6f223221d4642859d0b2e16441b8870b22ce0c0483e911321ea34546b3870d152e343476e8fad197e32442e485cb1a323d447a48f4f136a49f60bb927d1b5134666518a5f14ce29dc68d8d6514b6346460a8a8114fe40846478e8b046e46fc62b4d6f8d8a1adc2da870d009a38846978d6f05d6484288cd0250dfe142c45480db14263bc43828701225e4a5c38a8fd7206a12d425884af1b222dac7468921169a2dec6a190a7197e343468a8e21183241f43868c931aaa34bc385831f1d22055466d859322321bec6f78d750a6a10247b450a793be26948ff8705209e25245f389b112a63c944d78f391e6639247678f2f1966408c7f49275122624ac4a28fe7135a3cec796923b14be3cc45858ef10e2a3f5c380912f211a36447e7870b14ca164c88191191aea172c8538eb7206203d48884fcf93be26948ff8705209e25245f389b112a63c944d78f391e66392438a87012046459c18090f51f861c3454b8371254226d41c281771f9e06a46215297a52e1c048a285a100c2166c533870b10ea168c49086ff204a3a348ff84eb169a1c148118fe913be2dec6a189a51d9e1a14347868d060214244a9904f225e3f5c87f8d2b129240d4846851713623c9479789af1e723ccc6598ddb2576364425784b522121c3454b85b520fa35b468a90a71eaa349c489892b128a3f9c4d68f3b1e5a32f47ed8f7b01b6284c2858b0b247622a452f924f14ee3b2c68d8ed51e9a3d247a88a5b14e62a44673901f19da411c68f85cb1b4e03d483280251b5235c404e4da78d3a269449086ff1d1a47fc4a48f25135e3fa48538f551a4e244c49589451fce26b479d8f2d2476493c7658ed51e9a3d247a88a5b16f61c0437d90eb2552369c84d8d73196a340c7ef8f87197e0ffc78c9033233e330280fd109152e269449086ff1d1a47fc69589b1209e252479289af1e723ccc7f490a71eaa349c489892b128a3f9c4d68f3b1e5a32f491d8a5f14ee493c7658ed51e9a3d247a88a5b14e62a446738ecf1e5e32cc7ed8d1b16161c348469035169a1c041b2835f063e359c6498fad203e17242e58a5514de2a348d08d33197e344c78c8b1119823b345878ed1190e2a1c66390211a5a3a2c65a8c571b4e05dc83290ea9ef7166c38591090e1a145c2d085a30dfe13ac380809b1ec6361437d92a91ef60d94823909b0d3a340c6b98f869ef735f418f8d6f19261a746578ee6a0fb0c04849836506be35f46b38fad0da21b2a95dcddb204a16842d1859b0e161a3487f85170e021a3c34280610dfe))) (q (ReplayFast.packedGroup 6 0x42742dc85b5174e38148ea8f7f0e1a010c04f809b014e35e45ce8ff8995f1c04079836f1ac131e685a870b02d6142463c87011fae43bc18180ef1af6324c65791010e1a15dc7198f6d1cf2142c9458dad0df63c247ad8d7d25363fcc1b28cd508de119c2758c290e2e3ecc7ec9181176931e63808fd721de0c0c0778d7b192632bc38591010e1a15dc719845308a211649458dad0df6336c7848f5b0a6a35f494d8fa71fe60d9474b8cd508de119c63c8ced185230b409b8717230204ac28b8f7324a2319464f8f049cd31c043828d6f21de05ac73491230b6a1c3428491009cd305ac38083031fde16842cb8c8518820dbc6b28e691832370c649831f06c939a627687010e2e145c734926d1931448e6b7912309da115c0b587010e0a43bc7e587170a2e14cc2849101220a358c7bb4fcb88ae1c048778509220245cc3868db90e1544163808d6f060603bc6bd9227220a3332891cd6f224616d4386870102ea142488051239ade05d438283032246165c6208d6501b63f2a7aec3bd1f9140ee380870502ee38347394fcb89da1c040fb916903b238ec7348c999d623db4719512381b605d4380830303ee448c37d8c9902ea115c0fb81d90e2e448c37d8fcb09da1124219903b02ea1c040fb91230df63d745e790e09ebb14247ae91010a7e1c327e5c42d085e40ea891c5091d231c0474880f5224538363828389070a391461f8e0d1f9535be38080611add3a6617b8e989adf35bc94b87150dfe409479c8e2120b53a661808e98a22f359c7bb4e219fae1c14380912f052a4954146870b1b721c3402683311c42364425891171d32359c895917f2495388602684eb0e021c1490b85091a8e479428b850b0e2e3de471090b3214639c282dcf39252e1c547eb8705225e35bc37f905b1cda364425891090e2a1c043858e991f463f32736d05b1e724a5c38a8fd70e0a1c048978d6f0dfe4094275908306e22f646a38e6ca2130c0470b9109235e444a736c6ff204a13ac284853302de39b438b850b0e02420c5e787151fae44bc85d8e8303ee33643658ea50e1a1a7437d8da5244e1c2c7b09010a0b73ce494b87151fae1c14380912f206a35bc5b586ff204a3a342758921169a2dec6a1887520b6364425784b1096a39b438b8d15211a343465f92b101b6284c2858b0b11523f3c3858e991b723f3670b870d009a35e46148d2ea563409438286ff09d64a5c82d84b11b2239b438b908d096a12bc79c87151fae1c048978d6f1d1a248485d92b10e163a647e687009d331c2c74482eb201a355418f8e771d221c3474c86faa0b74a5c38a8fd70e0a1c0489786ff204a13ac841837117b2351c82d4bd98e0a479428b87171832324c6aa83bd253d416e94b87150e021c14812908306e23ce47eb912f1ade1bfc275905b0e2e30648588c931aaa14cc1de91e5253d416e04d8d850e0242ec38a902521062f3c89786ff09d6145c299850b02de3a0c0fb92270d9640bc385869d0df63f347448d5d20b63e227e6d13f242e36e43864f398a5a1c146b792970e2a40946d185091e71368e22991c30dfe13ac14a92550e16431c70f870d008a15dc37d8f09224e42dc31186311ec235cc6d14f3988a61c0438291c3217e115c94b87151fae44bc37f902509d6420c04f809b06e22e7479c87171832424c7368c931aaa059c0b88757077a4a7c7e681ef0e322f641188f971e2239ba79cd2970e2a1c04382902521060dc422b91c30136027c4ef89a512421bfc74691ff209e25245f389b120463fa422988a924ea244c49589451a7226bc79c8f3312a63f9c4d68f3b1e5a32f47678f2f196642fc7eb912f206a2dac2758b4d16f6350c28b8531142648ec52f8f3119ba1c2c533830122ce29dc89f9211035a346c72289b51c3e3d3c7a48f5114b629cc54890c91cda444c68a821d1a1a292c92250c9a1921c0266ec7010dfe409494b87150e0a420c8e185311426145c22b809b1b0a0dc44a9845908a63f5c897903516d63a342758921169a2dec6a18cdd1cda34546868cbf25423a24175900d1f12355418f8def02a94a86846809f13be26948ff8705209e25245f389b120463fa44549275122624ac4a28d39135e3ce47998fe7135a3cec7968cbd10ea44bc89f8e172226391486681ad1ace387c3868a97136a3c245858d7d0d664a841b286451cfd337604d8d850e2a1c0484183711fae44bc37f875719ba3a24175900d1aba3e246aa8cb11bde05446b980451f55337604f8701227e385c9088e45219a06b470f870d028a15dc6818f091eda188c3188cdc9adf35bc03087009adf35bc7f7929716d61c5437f902509d61c043828b7b1a8644bc7eb90510e2e3aa460c90931a1a324c6aa8ba519620ef48d6908306e24a7c71c81d90a66284c2848953180e39b294fc7051f922ff472250838e2a1bfc6f88fc321aa1bec1809082980f277c4d289210dfe3a348ff8705209e25245f389b1136a377c7998e491fde1c5427590231fd21c048e1877d08a6114422c85d3013621d44548aff1616361493a90d512260dc46038045009a051437d870d152e148c68192a1253e3db4239846708da3e347d88c7f1929414628490250a2e42343828701225e4a5c38a8fd7206a35bc4d289210dfe3a348ff904f12922f9c4d88fef16d613ac5a690231fd2277c5bd8d4312a63c944d78f391e66) (q (ReplayFast.packedGroup 6 0x37bc6e383711fba025c701870d1e2e2f626afc0db03ed36966b786ff096e35ec38084f10e0a115c71d853303b207d428487171d2242ec37d84031b4a4af46af9207179e4a7486e90129af71c0403087050e0235ec38181771b221bfc6b78d031a9637bc5e78c1f21861c5430391f309f63bb47138f911c3a388c6c28fef2276027404d8cdf0a162ecc7208cff22b604ec07a8147028a476c61f8bcd0c4e3e548ee86fb17e215045d851f38e2a13fc8f950c38e021c146bd870302ee340c6a58c1f0dfe0dc486184fb22aa3bd409d8f9b0e0a35bc380862b0e1a01346848e3b0d8a1acc1ac86490ca239fc7bb8fef1c2d3bd686186ff0e0a35ec38184fb0e0205dc6a583711a06307c5e7813b028a3bd47cdce0d23ba462a77acd7b0e0a1c0438181771ade142c77a8e311f36427471486ca9deb495477a838906b2385a861c7010e0a35ec38181771a960dc46818c1f1b221bfc6b7813b01ea1bec8eb91550e2e430c85b91c301b6337c7598ffea18737bc382870302ee364437f8f8925661824734870b1c763d5e14a8d471ead475e382870302ee1bfc22b91d71cd2337e0e98cdea5671bfc7c492b3218535ee38080611b221bfc6b78d7b0e2a181c279920b20aa4a247c8870b1bde3724703520b8e021c146b78d911af61c5437f84f30c0e14249058def1a0637247038e231c4e1c2c3358f0f2386351c2688f8d20ba451c6c286fb0e1a01142bc85b51b2a39949338fac9e1f1bfc6bd871509e635bc30387010e0a3c3c6c8920b1bde372471190bb1eea1b2c2858ec706aa05bc8178c54a4171c143808d6f1b2235ec38a8f0f225e1bfc27986071f223e246c28f751766351c06a850b23ca145c90591eb1fde166c5e7865b1b9233c43858df11ae603dc0a281810df632c4649835b06b2059c6ff8fc5042630bc74e8c0b015a323c5f78e309eeb361437f871509e6181c04d8bf91fde373407a81450df6102438582911c8a142c70f4f0f8dfe35ec38a84f31ade181c6c887010b42486a6bdcd910dfe35bc38087051af613ac787862b20aa18b4310870d009a44bc7eb8f7520b2351c8f285170e2e435c6f78d031aa236bc0e08fe4a1af1bfc380870521ae3e443858607052a43448b98e18a0b3361437f90bb216e026c82c8fef0e16368c7284f758dfe43147c68def0c12437438584671ee93c3e37f87051af613ac6c88d6f0e023c3c5e78d4b1b8e05fc6f792291766351c06a91e50a2e1c5c7eb8df124f21bec6c284090e160a5404e8fc9077a324c178837d075948a67878bcf1b8e37bc6c886ff1ade48a46f886fb216e428485c90d49e1f1bfc3828d7b09d636446b78701225e3f5c2848f0f1766351c06a850b23ca145c38b90751bde03d40a292790df63614204870b052a02747e48e29077a1b2c649909d0b6a0bc47bc870d21a23b248734fc98e160a5409d87051f9202b41ad835906aa059c7e28bdb1f3941d67eb87050e0244bc6b78d031b8e0dc483a4f0f82de1bfc38287011ade36446bd84eb0a123f5c89790bb0d96142c952809b1b0a47446f78da91a063db48178f0f0a2e1a746c886ff06b24a2c90886fb257a34a2817cdef1a061bfc2758e3b037240bc2998e1f218e1bec22884590e1a4af42338579251e43746468e62a3a31bfc8e890c51c3232c494e921d192535ee6c886ff1ade1c0438284f108ae05bc284853323ca145c8978fd71af6100c68786fb0e1a03d46f8862b1a062f3c1b890749af705bc37f85090e0a13c46c884570a66145c38b8fd70e0244bc8f28d6f24f237bc6818dc703020dc46bd8d5122961b140e0864d189a352487b8fac9af71c041b88bcf1ade41d638283571b3a38a40e086cb20ea054293cc5170e2e1bfc8628f811dda32c43048c930e160a548864fdd8a161bfc6b787051fba41548618def24f2340a7eec7052176145c8f2850b1ade3c3c3658bcf24524a9486a4f0f8e021c147eb912f1ade3b1c787920706e23672626cc4d0e09367638b8fe51b3a4a7a787c717218a32c47f25173a21a3d761bf8c931aaa39147ae50b3830242ca77ac701015e06e472283711de9357e38b90c523a218e494e906f1cfe357a6b7c70100c235ba63cc0610e0135be6b7870518f239e4381516981b645a2734c7031c1a33fa63ccc791ade1c0473485b50e1a14248804e8f81b63a3a734c7051ade39a463c91730e0243bc38a850901de39e47878dc91fba3fbc6a980db0b36035406c870b060e38940158ff11af604ac83f8ba11d8a0cac1ae836517ae4692762cec504ae3a8a7eec7011c66060438a80ef1b92438427790ef22c6479c6cb8d651fba0cac1bd835d1d2e359c6b58e089fbb1c5c6bd8dc31d8a3f741b28d671afa38247bb90f723862f8c5f8926b1e121c2a8b9c7150e02115c2d090ef0a124404077870d1b92459438b91731b721c2a7eec7171b863f746cd4c7982d635ba734cd6f0e0205ac73485b50e1a14248804e699cd21c146b78c7901b203548e18701195e05ac87783030a1244040778e7925864384719870d1e1e35ec5e78f6d1926489c7f791df0e2e424c60c8ec519aa0df42ca8d671afa46528efcfef1926145c90891df0e1646046188fbd09d6351c2448fb0a3bf333401584eb23be04aa913c3031eee36e46b3870b06be3b1414a92271c4a3fe438b84ef00fe4aba63cc701195e05ac877830318f2) (ReplayFast.packedGroup 6 0x14cc6a392010a16496c3854deb8e0a1c046bd91fd00c235bc9538e87238647bc0b58d34a3df114c8e192a70e02018474490b506e247bc385920324b644fc72251fd8e0235ec74391fd01de35bc6eb91cb0e1547f622b8e871d1235ec6b787010e0a47f429991e50a2e142c284871701de4b0c0308caf21de38cc6f5906318823d761be8f5ca0c71c1438081812586418c6a44deba13a16d485d870d012a01346d78deb1c62324c0e1919a9a931c5c3658d491d8e31326a4c7170d963b1c6a490f71f51418e32686c520c547f638080611d0e3a2438087051ade35ec28580ef1c6605a47dd802b01b6357c38581b924b53a1e38080611d0e35ec3808d6f0c0e1c54304870b1d121c1487791fd1afa18ac89e862d0c9a1c3408e811b21a24534681850b0d8a060491f8fef1eed47f638087051af635bc303871521de3a1c304870b23fa14cc8f285170a121c5c07792c321c23f5c5e78d9d0e1a01346d78c93052a44328fece871af61c046b786070e2a1824385802b01b647f414a90b5014a45d460192170e1945d66bd87011ade181c38a848d1d1215e42da90631fde165c8ba8c411bc60dbc1b88d6520761b2c2928c571ff934b60b4913ca0771c140e9903a9d0f35bc304870b0c0e1c546bd870123860a5422b8e86a36f389c8db86caa1b71c2c53390db1a5a331a6bdc6ff1ade1c043828d7b1b4a1c5430384b709f644bc381817700c2309c6788def1c4e38747118eed1fde44ec66f86ff0c0e13ec25b8def1f221c14381817700c203dc07a85090df63f54720915b187e4aa405b91250e1944be6d287150dfe35ec6b7860709f612dc8978f0720aa4822897c7050e0235ec6d286ff1ade1c5430384b700c244bc27d902f1abe3ed45e78dc90cb637c46f780f70df63bb48508c6908021c2c6588c93243614cc28b85150d7e1c5c6e182ed1dbe0cc412c83689dbf1bfc3868579251d486e6d287150e021c146bd86ff1ade181c25b921b00c23ed46e48def179e37c437d90a114ce1c2c27d8eed1b0a10045e889b50cba196c8178d5f0a1622a4509904f10ea3a344908b7b1a8626948e184511dbe42ec04d8bf9217a0a4486687170a122c2c6de92729f6b1c043828d7b1b4a1bfc6b787150c0e12dc8178d5f00c213ec7038e271f6a388c284870b0cd63bac89d853323d613446f78775228e1bec38680450b6a469a775c6ff1ade369438a860709f6388c25b8eeb1f1a4af42688532a05f1c143808d6f0dfe35ec6d287150c0e12dc90d8061209e21d474684fb12422dec6a189a51c76351c85d902f179e33c432d865d17a237c490381b9136a1bec77690a11faa10043858a671fde0a4485e8b0b1b7a1c5c7478a130a1614cc28488a9218e1144939d27312a64a12817c7010e0a35ec6d286ff1ade1c5430384b72436018427d8e3b1a8e42ec7da8e230d963fbc86c866b0a16026c37d87171b0a3f54747902ea4371c5437f84fb0e021684030921a9b4b35ec6b78da50c5645e43864da59b4a147c3828d6f1b4a14a42858ca11fde0a5492a870b0afa3c2492e8e4e99431c1438080611ade1bfc25b8d7b19421c0c6d2852909f605dc6758c271bde142407a912f22aa1c5c1b8836f179e318c386804d224a324c1c2900d1c2d318e38285790b6a318c8fc86cb1f5a4a746338ec70d9e35d432c8c5318a2122c70c90dd1f420e2409b90c09b4b1c043828da519421c0c6138d6f0dfe12dc0bb8ceb1bde03d437d837106de455438b8d7b22d23acc72292b3255639a47068c3f203246ea959cdef0e0a1c0c0bb86ff096e3bac95986091cd21c2c71d8f56994335bc6bd8ca10c5645e43864ca19b4a32846c287050e02018437f84eb1ade12dc6bd92ab1abe4a4c6a58dc702fe37bc7eb8df123de1bec29990a10a2e14243858717052a38a47c890770e1a47e46c1868d210541de0269077224a3c7c1d64d838af216d46c1865919121b2a714ce890c0e3f0a949c7010e0a35ec6d286ff00c213ac65092ab1abe36146b784b7179e0dbc1b88509225e4a4c8f785330a2e380c3868d9d8b6a1b2c7638d9ca3df470c22992a501354a4e38287011b4a01846b786ff096e35ec2758ca125562f3c897837106de36146f7818b01ea1bec85b90a11a8e1c2c28b829506021c5c04e929306fa47bc71486cb0b6a1c3419882591b860da2955cd6f0e0a1c0403084b71c76351c85b86fb0a123a42650c70100c21bfc2758d6f19421c043828d7b1ade018437f84eb255647446af84b7179e0dbc1b88509225e43146f792bd0a66145c701870d0b6a1b2c7638d9ca57b37bc38087051ade1bfc03084eb1af64aac28484b72386114c2288459217636b4365804d008a1c3437d8579257a119c72d928f191a4372862c6ff09d612dc77590c524663bb430485ff19621c2c6498295221a386438b85171bf61a7474f52ab8dfe3c1c82a92aaa3a31c0403086ff09d635bc8e88ca19b8e37bc7758ca11dda18248a751d19ade1bfc382870100c212dc2758e3b1a8e35ec5e7836f0a123a4489790bb0df61b2c95e850b254a47446f7902f08ce340c0ec906f0e2e4ab486e86751dcd369638080610e0a35bc37f87011b4a1c0c25b84f902ee36a46a58c1f06e2475a6d2c70100c235bc37f87011b4a343c223927b0e19369637f87010e0a35ec6d28d5f0a1213c46b784b71fae44bc22b853324f2)))) (q (q (ReplayFast.packedGroup 6 0x35ec19791910e02018477e91c70796142c28286c31efe1c1470e869b1d860ee480692551aca0eb28e3d1910e0235ec0308d53055a0ac4688c7011dfa3be46a58d111bde471a6abd1910e0201846a98d571fde026c6c28f891bde309c28287049aaf35ec38091911dfa2f4428287049c7335ec38080610a1638d28c8cd5309f61bfa6b0c2b3065a0f2a6a9cd53254d43de38b87011c7646c48c490f72035354e6bd87011aa616846b084f51dfa2f3c1b5919122ca115c1ba8e430a121c5c38280ef1fda05ac1978e3903b2355c299865719a946462809190a36b16d48b85191a54e354c6b085a10e0235ec1ba80ef02d60cbc0aa9191236a2f2c715519188ae0dac5e7919109ea47a45e78dd70e1616848b18d7ea4070f1c2da912aa3e718348f94d618e0203bc6b09203078a35ea901c70101de1c0c9018c270e09480e6b092030e0614043808d7b247205ec03091351aa613f42d08efd22c60ddc1ba845723d20cbc89991f1207a053c6e5870d0922126466d8e86a4071c040778d5308ae16846bd84fd0e021c0c0308d61184e3be48b187052406181c8f48fba9aa71c040778d530e0235ec03085050e0a43bc6df8d611a0639cc5e7837506ee3db40c0870309de381c6a38edb1d7d381e70385050e0a1c040308e730e0635ec6818f6d1ac20dd46a990ef1b221e2419791b51d2e497c6ab81351b86308c8ef87169d7f1c0c27785171c763afc5fe8d65191e365c711913919563fbc744870b230a389401584371f5e12340b58fba9c0f354c06d85050e0a1c040308e730e0613bc6bd8d61179e36fc8e18e071ab238fc1d98c5b0a65381e3808d7b1ac22f3c6a985050e0a0184739870309de36fc703870b06ea43bc0b58ff10c0e12dc7138e231a8e19ac8c34d538e0203bc38080611af614143828dbf1ac2340c739870302d60cbc6bd85050e0a1c040308d53179e06041ba90ef236a4244385850b24c5479e5e7836b23cd46d62778bcf06d6458c8f38de90e2d37ce6b38df29b971c5c6e58dc31ace46d487b8d5a9c5701846814d7b8a0a35ea7f4cfe91a3a223c44680b31c5535be14a83011f853a1e7c2901a9af71c043828d7b1d0e35bc38a84ef0e06018473c4d6f9af635bc3828703184e03bc3804d6f9ade3a1c275913f0e0a35ec380913d09de496c6c0870b0afa35841b88caf06063eec7de850b216a024c2848e1718623c24790525b81de1c0289fc16b1af542d638087051d0e13b40308d7b216a1c2c2778d6f060644fc722925a9d0f1c046bd8e870e061c140308e789d0f35ec6b787010e0a3a1c93d806121de478c6be862b227a18b4696870d1b22013407792a71c6605946a890171b5e2f3c0c081b7038206fc79185330a2e142c3628f471c6242cc1558bf521c61c5471191bd1d7a1c2c5ff8e24a1c71c5c871837f2362385c5fd82bb20da4202791d1c31e45478e38287011af649ec03090ef1d0e35bc8f18d91096e12cc07792a7179e14b48bb87151b9a34d471191bd1fde036406a8d650cd61c2c38b802b1c4a333467d8dcf077a30d45d0804d007a353c7cb870d03da15e42da871905823eb28bbc70100c238cc7b680ef195e3604385857d1e12055c8bb81b703820bcc7de8fbb1862466c28b90a91c2e142c04992a4a3c71c143808d7b24f601848778e871ade478c38a850901de4a9c6e68dc91fde354c2cd8e231a8e1c2c335850b23ca00ac712816b1c060c1c8e5812b0e1a38b42bc91b71b8219628f1c70524f6478c28585091abe14cc8f285171af61c1438080610a124a9c5e792c301de32bc87790751b3a380c3864d5f9af61c0407780610e0a05a406d8d5f217636b485a8e9120f6336c84f51e39af61c14380927b00c235bc8e18453216a1c2c2be85090e020184077816b1e1236b293dcd7b1ade1c04382927b1fde16842ce877d0e2a1c2c18591e31f860dbc63c8d7d0c5644f43168d2d0e1a3644299804d01de145c90e90fa98f31c0493d85a10e2a35ec2ce870b061635bc63c8d91096e35fa63cd27b0b421c543808d7b1fde1674385830b1f860dc41b791e30efa1c1463c853323ca145c38b910d06fe31346aa83bf211d31e63808d7b0a1205a463c91010e1931e66bd87011ade49ec7f785a10e2a167438591e306163f0c1b78371179e35943be85970af216d4365852518f240ec7198f6d1d6210cc7fe527b8a1249ea859c7011c6642cc7bc527b9af61c046b7927b0e1a01348e9507b809a1c046bd80ef0e0a38cc0db833102b13a1e6bd8d6f0e021c147448e871b221254327865320f6018425980ef254e35fc7de8fbb179e1c2c9018e071e1247bc60d8c312302385c04990bb1eed41ee6bd8e871ade1c147448d91092a1c040778fbb1f7a01846bf8c2724060264681870b0e2a385c7b685fd195e3594290907a9d0f3a1c5e792a71af53a1e7438e891af635bc380870523fa01840778e331bd63fbc83192011abe14cc28b87171eba381c8e5870a9c5b3fbc84e85b50e1a013471692691c620dec6004f5da54e1c04382806121de3a2465783710d1e3d7470b50638e0201848e191ef1aa61c526f5c7050e0235ec0308d6f1c6603bc7438e891bd648046af85330a2e14248318d491c0e472c38550638c9a1b147bb4d499af64a9c38083710e0a32bc0308e33030235242da870d009a474a6afc1691abd48060308e3b0372) (q (ReplayFast.packedGroup 6 0x18429986b9182633a4381908723cd33a667485050e09304e380908b1aa61bfc8c887871c6e35ec0308e05174e3dfc19786b90a6611642288e390e1a398430083770c1a1c2c3038e891826479c33585d90bae174c370834f1c9a0d9c0b382570a0a1b1c3828e6319d2412c053917d20be32a47dc4e618e2e398485885050e0939868458d530dfe46443c38e371af6354c37f91910c1a1c041bb8e390e1a398437d80611c0a010466d8ba71efe0cbc38586071d12300c726836702ce095c28286c71fd61c142a1904b014e0a2c82f87191b6e2e8c0504c038e0235ec0308e0500822e9c6a986ff23221c5c1bb83750c1a1c2c1a58dc3069a0f14282870520ae412c0f78c0298271414609508b879235ea8bdc85b10ba45ec845510780c2441c83451918e0201846a986ff1af646446ab91c31c2a364425884b7065e388c8e28df50e2e39741e58edb1fee1c0c90c8e47186e370c72a91ed1ace1c2c2cd91b30d823dda72ec32f1b22470c380909d056602fc3868e5d029e2f545e280f719ae1c2a8e2cd7b1aa61bfc06d832f096e36443808061238a1b0c1e586b90a0a1c141d98bd11d860ee4381907f1d023f5c8068ced06c947166bd8d530dfe12c419784b71b22470c380909d05660ab415880bf0e1a39740a78bd5178a03dc3859231238a47b48ab8fad1876370c7f7859519261c5c6158c290b9a35d46518c8f23923e7a711cd530dfe385425b8d9123221c040308d7b179e0dac1ba91b31c461c2c6b291ed21e238ec74d850d0a1e1c5c5e18dc2a1e3464470a8d530dfe12dc2588d7b1b222f3c380836b23661c2c8f690f11bfa141438250f19af646446ab8e151aa61bfc06d84b1065e1ae425b8d91179e1c041b591b30e1647b45338efd0b2a2da41bb8375207a1bec5a689531616284c06c80d500c221d44908d43134a3b3c38189b721e2403c7f490351b8633b438b8d151cae42346ba90eb1992349c6658d2b1362377c79b8f1d0a0a1c144ef9023209e05dc7998eab129239244958f251fb625144d78fe71bba26b47968f4f24763d2452f8f5114ee296c68d8a731e262a4465f8bab1b420f142858cc1207e22a47508a55255229bc87e8a8d1e7e3ab46a08d3f1a7a463270acd57232238546bd4ff59c763b6c7fa918a9c2b036c94087051a8e1c041978e150d863a6c5e8900b07953a6e3828e3b06d60dd41bb8e231aca3fb428b8e4b0e0641247fa918a9c2b036c94087051a8e38ec3808061055a0ac405c8e151bea3b0c38b83b32312323c61b8bfc9c2b38ec5e7836b06ea0f0c7118e151aca392c74d51c98e02018415682b1220e1c0c33591c91eda35146a54d579aae14bc3808d57232201846a986ff1af633ac3818ef91fde166c86c8ed71aba1c2c37d8d85004200a423c8f891bde11a42368de71d2a371c6df8d03210a00f409e8143179e0dd45e5904319623b8c7118ba919263fe46b2820f05da3d6277ccceb0e061c046ab919100c2354c37f8d7b1dfa3be46a58def1f12361476b80a3177234443808061065e37c41e586fb081242dc3858cf723c236ca688c70100c20ab41588d1099d71c046ab919100c2354c6758fef1dae027c6c28f891bde48e40cc904299d71c046ab919100c2354c6bd8efd1df233ac6f78f891b0a028c0cc90429aaf464438080611aa61bfc6bd8e390e1a355c6c884b1096e0cbc81e86fb2362383c7f7859b0e1647b45d78cef0e0614143828dfd07960ecc6b687169bfb0cbc5e7836b06ea388c6fe8ee899df403c04d8cef186e41a401480751ff12ebe01e80cd175e3972707d1b11aa61bfc6ab84b10e0235ec6c8832f207a1bec25b8e390e1a46440308efd1bc20f2c8f68d5921764aa461c87031c1e394c29691569c1f1c0403087171c1e33dc7eb902c987347b461c832f201e30dc8348c9320d6395403d8075068e359c12e871922fe2e9a8d8cd530dfe355c25887011af63644197903d0df612dc71c870d2322018415682b118f61c0c8d8859b0e1647b492a90170a2e14143828cad1adb1c0c28b866b255235b462b846f1ae637dc9604cad896212dc6c887011bfa32b491e50179aae354c37f84b10e0235ec6c8832f055a018415891b1096e166c38591ed24aa3fbc38b8e5306960d3412e87610a0a1c146fe80f71b8a3e4c80b821f030202846478c2100ee1c6292ac3c91af546c684e8d530dfe355c25887011af63644197903d0df612dc71c870d2322018477e8de12362149c6fa91571ca61c5a8d8c7011af601848c882ad0562354c37f8d5709623644197903d0df638e43868c7b0e063bf46f091b10e0233dc14a8d4b013e471e7b691c8a363354c37f8d5709621c046bd8d91065e40f437d8e390e1a018425b8de123223bf484e87171ca614b48ab4c038516417c38c807d0141486638092191b7d355e2848d5697ff2ffc60191b09aaf38e48c8870100c2354c6bd832f1aae1c0c8e3925520ba0f2c76d90bb0a16398494d86faa0bb49548e38d570e0635ec71c91910e0201846a98bcf06d60dd47118d650cd614147f68e3b2176142c2998e6108a211642ec905d0df549568e38d531aae1c0c6bd8e3923221c04030909d055a0ac4282870524aa3b0c94686fb253638ec6fa8edb2312323c61b8bfca53714cc22884590bb2417637f905d08de11dc38692a925364a3a946c50b251949561e48d7aa38f) (ReplayFast.packedGroup 6 0x2f3c8f9870b22e23b9412c870d0b6212c425a84af181a4ada8b2d16301b6354c37f919109fe1c046bd836b179e3fb48b2916323864ad42994fed9af60cbc6a986ff2322168427f87011af63bf47f68d910e2e370c7264feda2c6036c8b191c31aa61bfc8c884ff179e1c046bd836b1c860dd429992811c763fb28b1d1910e0235ec6a986ff0b4213fc77e860722c6115c6f691e71b22124c24784b1096a12bc1979225200240f438685b1256d479e3808d7b232216846f691e70e06354c37f84ff08ae0dac5e78e4306ee141438291970a661c0c38281771fea41226f6d1910e02354c37f84ff0b4235ec77e860722c637b46c8832f244a40042da870c9bdb46443808d530dfe35ec22b836b179e47cc38584ff1c8616848b18efd06ea37b4299927f1c763fb26f6c32f0c0e37b40b78259236a1c328c8cd530dfe1c046bd91911d121e1c303860d0e16422c8e18e39248e397482687171bea351c6c884b1065e47b4912903d0e1a1bec90185051ada2f44382504d8e02397406d806107661c149408d91223a47b272ec32f0795491e71c908b2386354c37f91910c0e1e1c744870100c235ec84e92471b22121c2588e5d0e2e0cbc6fa904d22563eb42ca86810b823664637524785620ab405c80db0e0201846a392811c7637d43828717076646249238c8f186e2ff271cc7011af60dd48458d530dfe4644306870b0c02181c71c8d91096247b46e18717205a14143828e931c76392c28b8f670e0630ec8148c269d2746446a986ff244a1c346bd832f2116470c35c8e7b0d0216d48b84dc38e020dd40308dc301d63a4c5e58d029c7338e43808d7b06ee0dd484580db1aa61bfc8c886070f0e3a240308d47250238ec38290570a2e1c0c77f900f184e3fdc7fa8e6b19a6324a82bc705065e1c041bb83750e2e0ecc2859057253e2ff46e18e451c9a04f47184e39879235ea845cd530dfe4644306870b0c0e1c040308d7b211636448f68e39238e37d488e8716a38f38e46a986ff211612c43808d7b1b220cbc8c886070c1a1c2c8f684870c021e1c03091c7175e0f2c6ac91070e2e33bc381866b1d023ec48168f6d01ee3e4a677d1ed19de3fbc61c51078766141438251c79c72354c37f91911af6183438587870e02018415682b1238e35ec3808d530dfe4644306870b1c72422c6c8860723da018438b911d8e02371c61b911c9c73422c6c891911aa61bfc6bd832f1dca181c306870b23da1c0403083771c721c5c8838e3b1c96143c28b8c1317ba1c147be8702a20f354c37f91910c02181c8458d911af6183438584b123da1c041ba8e390e2e40b41978ee504ae4134243878700c2441c5d78f7f208641a45e98eb517821c0c7f791e69eff35ec38080612116354c37f84b123221e1c306870b090e3644197904d1c72180430391ed06ea1c5c8169107175e0ddc1b58bcf1dca3dfc382907f1efb18343858f7d19de3fbc6cf4f7f9af61c04030908b1aa61bfc25891910f0e183438584871b220cbc8268e390c02181c8f683750e2e40b48838baf06ee40f437d8ee504ba489438685f90a063dfc63d87030cd638bc8944c7b8e0201848078c7b20d202a403d8ff8a20f1c5c84e91070e06479c3358e811a3e165462b85d31ff938e66a986ff211646443808d7b06ea18343858d910c0e47b40308dc301d63a4c5e58d02a1171c046bd908b1c7237d46a986ff2322183438586070f0e3a24030832f192a0f2c6ac8e37208605bc6e38d4b186e41a40cc836501d6468a71bc7011af60f2c0308e370a0a3dfc38281c31a9532563808d7b211638e46fa8d530dfe4644306870b0f0e018415682b1238f1c046a591c720d144a63819129192938e68458d530dfe46446bd8e390e2e181c744870100c20cbc6d983cb0a163b6c70287031c8e371c61b8de89b671c0471d832f0e2e183438586071d12018415682b1220e1c0c76d850d23121c1482b850b1b66323c85f8bff17fa028407b8dc5043e3b941b381670696417c05382bd193938e638b908b1aa61bfc8c886071d121c040308d7b065e38e40b78dc7186e44741b24e399af60cbc38b908b1c720f2c2828ed89c73354c37f91910f0e38dc45485331c722a5c50987171ba2350c754908b0c1a299c3858607169a1c040308875124235ec4d28ecf055a0ac4883917b16161c0c4da8d1d1d1a49d48ff89131256252c5f389b11bbe3cdc78e85050e0a277c811904f07663ccc7aa89450a1231dc724924f1a72254c5b48fdb1d9626bc7f38ed51bba26b47a68f4b1e5a3d2465a8f41247632e48d48a5b14be29d45468a79152235046998d1b23322fa460a90db21f232fc643918ea3331c143809199191e39bc0c0813f1f2537a60a28de8982b2fa487c8c14a1171c046bd83771aa61bfc8c8860d0e16181c7448061211638ec680850f0a2e1c143818c2720ce4672680ce3b0e020ddc1ba80611a021c0c76d850d0e0a415c8c4850b1df63982680c7170e020ddc1ba900f20d2370c6808f5f0a163012609ce3b0e020ddc1ba82ad0786441c38185170a1a415c8c48e6197fa323a845cd7b065e1c041ba8d530dfe4644306870b0c02181c7448061211639846098ded208605bc834836507a640b45e98eb50e061ae47404eb58c1a1c2c12b825d232e3ad43828503174d304e730908b1af61c041bb8d530dfe4644306870b0f0e))) (q (q (ReplayFast.packedGroup 5 0x1c0a709c70100c2384c6bd832f0e02354c38a836b1f863fbc7c7903d1b8e2f1c7eb8d65079640ac69d86c9222d35966a987151fae1c046bd836b178e352c6e38e131f863fbc7c78d6517ee40f484e82ad0562445c6478d3b030244746768e010e09384e38080611c25470619191c09c274a9c25b87011af6354c38a836b1b8e37bc7eb8bc71a9637c437d903d1f863fbc7098bf71f1e43849538fef06d60a54149870b214215f43048703224e05ec1c2870d2386323a870c70100c21c046bd8d530e2a0dac87051c399260c848e052a78e0235ec6a9871506d64a9c37f503da07a470c3808d7b1aa61c541b591651c3e115c229845108b2018471a8dc71a963f5c8e78df10e1a37bc70286fb19b6052c85b85b523b235bc38585770a6a41e47d38f831ed21ad490a8e891ede3dc49068e0b19fa311c7c484af1d094856380871506d601845e38f8f06ca359490a8ced0e2e37d473d51d98e0235ec6a9871506d6115c71a870d00c2371c8e185b5207a37c437d90b71bde47647e18cfd22da34828ecc29523b2483270fc45723861c046bd8d530e2a0dac0308dc71a9605148e784531c0b381470f82ad05622ef28e7d1cf0e2938d66bd8701238601842298e34a07b459437f521586fa48528b2c7011af6354c38a836b254d354e6a986ff22ca12c43808d7b22ca36441978d530dfe40f472691910b42115c0308efd1d863a6425b90410e1a16d489550419af60cbc3808d530dfe40f472691651b2246442d0845700c23bf47618e99096e0d741b290410e2e35847818e77009a37cc6ac80f7038206f469790bb208e4072820d19122ca115c6a986ff0962410281ecefd0e02018481e8f851bde371a81ed1651aa612c437f4f85a3221c046a986ff09fe16847c2806122ca364477e8d7b065e40f437d840320821c5c912870d0b6a37848ab8dc701ee12dc9185225a2ca36446a986ff232213fc2d087011af648947818e1d01ee1b0425b8cd8a0831c046bd91651b220cbc81e86fb2322354c37f85a100c2393477e83b31ac20f2c3869041257237827c2c457232148c69188cdb1f0a406a726c5050e0945966bd832f22ca036c8b291910e02354c37f84ff0b4239340308efd02de49fc85d912ca2cb46446a986ff09fe39348b28efd1bea14ca726c4572321459638b8efd1aa61bfc8c884ff0e0235ec030916502de49fc88e8e4ca4ff1c047088dc6a2cb1c5c8b28efd1aa61bfc8c884ff0b421c046bd853324fe38ec38283b30d8635841e591890e1a0ab41588c8f21ee0dfc721516588ae464277ecd7b065e46442d08d530dfe13fc3808d7b1dfa459424784931b223fb48b191c306d6) (ReplayFast.packedGroup 3 0x3a2487092a7177205dc3818f8108120c043854bb98e0235ec6a9871506d6371c7098e89254e2ee427c8e1097731c145dc87011af6354c38a836b1b8e37bc6a58df10df6384c74490e1254e4a048e08ef317ca2fac64751c197721c046bd8d530e2a0dac6e38def178e352c6f886fb1c263a2487092a70526323c8e0900c9de71c547eb870106d62f1c6a58ef3184a324c19183cb075e36646828d07199e06225dcc7011af6354c38a836b1b8e37bc6a58df10df6384c74490e1254e0ab41588c8f09f23842647c7150e024a04647817b17721c0c7c084091b0a1c2c14a809ca5031c5414691cf1de6036c1c4928109d6)) (q (ReplayFast.packedGroup 2 0x354c38a836b1be21bec7098bc72022371c642900d06460ee41e54c858e2a32147444dc7a022371c6c88d530e2a3f5c3808d7b06d62f1c70982eb065e40346978d5507720f2c15682b10a0a02fc8e78e6ea02314143824e8985661c3474483012021371e3808d7b1aa61c541b58dc71bde352c6f886fb1c26) (ReplayFast.packedGroup 0 0x35ec28586fc9af7141c38786f30a121c0403087011af6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000002200000000000000100020001000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000002200000000000000100020001000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000002200000000000000100020001000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 96, 113, 128, 189, 193, 253] 0x2000000000000002200000000000000100020001000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
