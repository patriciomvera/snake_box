import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12b64f278)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe21b42682d) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x13225c4a889) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x173ee02a0)) (leaf 0x38c3986b0ce19031c61086)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1fa3b45e8ad))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x146685286)) (leaf 0x10f1bd)) (.fork (leaf 0xf21dc3a839) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844e891) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e238468851)) (.fork (leaf 0x15a2744888d) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x10315d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1622b454891) (leaf 0x13683c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x134e6227c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x73))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023846f8d1)) (.fork (leaf 0x1422744d88d) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x158900)) (leaf 0x1da3446688d)) (.fork (leaf 0x3105209411021441004) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x17a2c45688d) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1576a754c)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e2a4538a3) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1b235c64899)) (.fork (leaf 0x13a2644a885) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ea2d452835) (leaf 0x121e3c272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 35 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(inc h 55 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(inc h 37 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 47 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x12fe584ae)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1de1fc37867) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x181efc2a8)) (leaf 0x1d636c668cb)) (.fork (leaf 0x106181) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1d62b45582b) (leaf 0x106e0640a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14fe9828c)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1a22444788d) (leaf 0xc6585308))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13be704de)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xea1942a835) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0x1d638c51863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x19e32c6388f)) (.fork (leaf 0x15226444809) (leaf 0x11c888))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1101f7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x165ec4298)) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a453889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x123816))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x126e4648a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(prev h 36 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 59 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 63 0 2 (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 45 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 30 [14, 62, 94] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 51 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x12d6534a4)) (leaf 0x1f23045c8a9)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x17aeee2a4)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1021f43c871) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x114a27)) (.fork (leaf 0x1762b4558a3) (leaf 0x104e02262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1458da)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1f21e434839) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c62ac538a3) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1e22c454891) (leaf 0x13783e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x13866927e)) (leaf 0x1822f45d83d)) (.fork (leaf 0xfa1e43a855) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2bd)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x15226444887) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b45288d) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x15eeb6294)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1fa1f43685d) (leaf 0x15a29446885))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e2a453827) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c236464899)) (.fork (leaf 0x16a2744a885) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x124e42482)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 35 6 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 57 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 38 7 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(start h 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 49 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x13e8cc)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1e21c43786d) (leaf 0x5b036))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1762744d81b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x188f0a2ac)) (leaf 0x1a2334658c5)) (.fork (leaf 0x12622c41803) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1622b45582d) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x153ea028e)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x10a17b) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2a452885) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1a626c4b893) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x11ee3646a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x141e7c284)) (leaf 0x1fa3045e89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1be27c4b88f) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c2344668c9)) (.fork (leaf 0x19626c4788b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2bc5588f) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x16ced229c)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1622a452829) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e25c49817) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1722dc5a899) (leaf 0x12964b276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 61 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 46 6 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 41 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 53 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12c6514a0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1942682d) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0x104139) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1422644a889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1776e72a2)) (leaf 0x1d232462889)) (.fork (leaf 0x1021fc3c871) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x148e8a288)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1f21e43a839) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c230450899) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1131d1)) (.fork (leaf 0x19a27446885) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1822c456831) (leaf 0x11762726c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13666527e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x7f07e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2744d88d) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2b5)) (leaf 0x1da3346284d)) (.fork (leaf 0x12e23c43883) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1da2c45682d) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15b6af55c)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2bc548a7) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2644a885) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x16e2cc53897) (leaf 0x13a844)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 35 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 43 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 38 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(start h 2 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 48 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x130e5a4b2)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10c16f) (leaf 0x42004))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4981b) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1857032aa)) (leaf 0x1d63346584b)) (.fork (leaf 0x11621441803) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1d62ec5582b) (leaf 0x108609264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1478de)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1f23a454869)) (.fork (leaf 0x16a2b4548a5) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x1b235c69897)) (.fork (leaf 0x1a625c4a893) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea19431845) (leaf 0x110a1f)) (.fork (leaf 0x16e2cc51833) (leaf 0x11de34466)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x13f6774ec)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1d2394718a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15623c4688b) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1181f7)) (.fork (leaf 0x1622bc5388f) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1696cb29a)) (leaf 0x1111c5)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15229c44829) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6989b)) (.fork (leaf 0x13225c43817) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x128649276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 36 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 40 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 52 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x13d8ca)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xfe1c43784f) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x3605009912c25044018) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x17e6f52a6)) (leaf 0x3a06c0d019231862088)) (.fork (leaf 0x2022043e841) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1e23b474871)) (.fork (leaf 0x1d62ec568ab) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d69328a)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xfe1f43d85b) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c62ac51883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba354698c5)) (.fork (leaf 0x15e2444780f) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x11ae2e26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13a66d280)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ea1e43a835) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce39471863)) (.fork (leaf 0x17a2744a81d) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1922a444885) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1626bd296)) (leaf 0x1ca354668c5)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1131a7) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23644c859)) (.fork (leaf 0x13225c49887) (leaf 0xd259d244))) (.fork (.fork (leaf 0x10c169) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ee2dc53897) (leaf 0x125e44486)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 58 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 44 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 50 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 5 (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x133e6027c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1e21c437831) (leaf 0xc3))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x18bf102ae)) (leaf 0x1ba334658c5)) (.fork (leaf 0x18a2944a885) (leaf 0x11a884))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23d45a875)) (.fork (leaf 0x17a2b45588d) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x148860)) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13225449885) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea2f45a895) (leaf 0x11fe3846e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1438d6)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844f899) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2384688c9)) (.fork (leaf 0x15a2744688b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1622bc568a9) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1706d929e)) (leaf 0x1ce32463847)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1131ed)) (.fork (leaf 0x1622a444829) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x124818))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1f23045c8b7) (leaf 0x12a64d276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 62 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 92 [91, 96, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x12be5049e)) (leaf 0x1f23045c8b5)) (.fork (leaf 0x1da1c43682d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1422644b889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x151872)) (leaf 0x1131c7)) (.fork (leaf 0x1021fc3e871) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1448d8)) (leaf 0x1171bd)) (.fork (leaf 0x1f21e43b839) (leaf 0x720d414825))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e821) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1101d1)) (.fork (leaf 0x19a2b44888d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1622b454831) (leaf 0x11662526c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x13f84e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x7c078))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023846f8a1)) (.fork (leaf 0x17a2744d895) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x18ff1862e)) (leaf 0x1a23344684d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1141f5)) (.fork (leaf 0x1da2c45688d) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x157ea854e)) (leaf 0x400608be1782c050040)) (.fork (leaf 0x1fa2043e86d) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15229c51887) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0xce595242))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x122e3e272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 35 3 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(pinD h 56 0 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 47 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1306594b0)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x108a0f) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4988b) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1558fa)) (leaf 0x1b63346584b)) (.fork (leaf 0x10e21441803) (leaf 0x119802))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e23a458871)) (.fork (leaf 0x1762ac5182b) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x150e9a28c)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe1ec3583b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a22c44888f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762dc59833) (leaf 0x11d633270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13e6754e8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x105175) (leaf 0x9a11406805))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be33c6388f)) (.fork (leaf 0x11e23445883) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1141f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14d8ea)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22e4548a7) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be36c698cb)) (.fork (leaf 0x16e2644b887) (leaf 0xd3da0246))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x13b8c6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 36 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(conC h 3 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 45 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 40 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x12de544a6)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21bc3384f) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1538f6)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1021f438841) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23bc58871)) (.fork (leaf 0x15a2ac5182b) (leaf 0x105603404))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14c69128a)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x820f41c835))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1c629c51883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b634c49853)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1101b1) (leaf 0x119e2c26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1408d0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21d432835) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13a2544681d) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x63e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15226444885) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x105159) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14b8e6)) (leaf 0x19a32462845)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2a453827) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23846c899)) (.fork (leaf 0x1aa2d44a885) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17e2dc4b837) (leaf 0x125643484)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 35 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(finish h)⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13365f27c)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021c437831) (leaf 0x60040))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c4f85f)) (.fork (leaf 0x17627c4d81b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x15787e)) (leaf 0x1a23346588d)) (.fork (leaf 0x14a25446885) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1546a128e)) (leaf 0x1822fc58841)) (.fork (leaf 0x1021f43d875) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2a452825) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a62cc4b893) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ea2d459835) (leaf 0x11f63746c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x142e7e284)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c234466891)) (.fork (leaf 0x15a23445885) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a879)) (.fork (leaf 0x17e2bc5388f) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x14f8ee)) (leaf 0x1ae32463847)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1d22e4588a9) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16e25c43817) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x129e4c276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 37 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 66 [70, 74, 82] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 46 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 41 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x12ce524a2)) (leaf 0x1f22e45a839)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b22844c895) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1528f4)) (leaf 0x1d234464849)) (.fork (leaf 0x1021fc38841) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x149e8c288)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1f22043c839) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c629c528a3) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b635469853)) (.fork (leaf 0x19a2b446885) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1e2304588a9) (leaf 0x11862926c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13766727e)) (leaf 0x1822f45d89d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x400708de1b034050060)) (.fork (leaf 0x17a2844e895) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x2b9)) (leaf 0x1da3746684d)) (.fork (leaf 0x18e25c47887) (leaf 0x11b886))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x14a8e4)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x13225444885))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2a453887) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23646a899)) (.fork (leaf 0x13225442815) (leaf 0x122894))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1fa3745e87d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x124641274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 35 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 43 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 38 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(start h 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x13165b4b4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021c43786d) (leaf 0x4e01c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1b62744d88b) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1568fc)) (leaf 0x1d636c678cb)) (.fork (leaf 0x12621441803) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1622b45588d) (leaf 0x108e0a412))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x15369f28e)) (leaf 0x1171bf)) (.fork (leaf 0x10317b) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1131e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a625449883) (leaf 0x120890))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x10f1b3) (leaf 0x11e635468)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1428d4)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1da394718c5)) (.fork (leaf 0x1be27c4d88f) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c2344678c9)) (.fork (leaf 0x19623c45883) (leaf 0xbc571238))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1de2c45788f) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x14e8ec)) (leaf 0x1151c5)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1622a452889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b634c6589b)) (.fork (leaf 0x16e2644b817) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x128e4a276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 36 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 53 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x12f6574ac)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1548f8)) (leaf 0x1d633c668cb)) (.fork (leaf 0x20220438841) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x106605408))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1468dc)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1d2394648a9)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba35469895)) (.fork (leaf 0x19e2bc4780f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2d459833) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13b66f280)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfa1d42a835) (leaf 0x9211404805))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca38c51863)) (.fork (leaf 0x1ba2744681d) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1be3446788f)) (.fork (leaf 0x1922a448889) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x14c8e8)) (leaf 0x1ca33462885)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1fa3c47686d)) (.fork (leaf 0x15229c52889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13225c49817) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ee2dc53837) (leaf 0x126645488)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(prev h 36 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13466127c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe21b428831) (leaf 0x6604c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x18c711620)) (leaf 0x1da344668c5)) (.fork (leaf 0x18a25442805) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x156ea654a)) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec3685d) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a29442825) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b899)) (.fork (leaf 0x13a25449885) (leaf 0x121892))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ea2f45a835) (leaf 0x120e3a272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x145683286)) (leaf 0x3783f05e8ba1682b04e03c)) (.fork (leaf 0x106a0b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c234464851)) (.fork (leaf 0x19a2b44688b) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x2023e474879)) (.fork (leaf 0x1e22c4578a9) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1508f0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1181ed)) (.fork (leaf 0x1d22a444829) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x115197) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 37 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 62 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 47 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 42 5 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12be50278)) (leaf 0x1822e45a899)) (.fork (leaf 0x1da1c43684d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b22644b895) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x173ee05be)) (leaf 0x1101c7)) (.fork (leaf 0x1021fc3e879) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x144858)) (leaf 0x1121bd)) (.fork (leaf 0x1f22043c877) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1c23045089d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x19a2744888d) (leaf 0xc057923a))) (.fork (.fork (leaf 0x10615d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1368bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x134e624c2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c688a1)) (.fork (leaf 0x13a26c4a88d) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x18ff182b0)) (leaf 0x1da3446684d)) (.fork (leaf 0x3105208c11021441004) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1111f5)) (.fork (leaf 0x17a2c45682d) (leaf 0x10be10266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x157ea8290)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1fa2043e875) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2744c895) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x1ea2d44a835) (leaf 0x12263d272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 35 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(prev h 55 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 43 0 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(prev h 37 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(inc h 63 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 47 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13065927a)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6d85f)) (.fork (leaf 0x13e2744d81b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15587a)) (leaf 0x1b63346588b)) (.fork (leaf 0x14621c42883) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x10c151) (leaf 0x1e23a468871)) (.fork (leaf 0x1762bc5582b) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x15069928c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1f61f43d83b) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15229451885) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea35469895)) (.fork (leaf 0x1622844888f) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13de744e6)) (leaf 0x1fa2f45d83d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be33c6588f)) (.fork (leaf 0x19226444809) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14d86a)) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d22c4548a7) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13e2644b817) (leaf 0x123896))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x13b846)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 36 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 45 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12de54278)) (leaf 0x1f23045c899)) (.fork (leaf 0xfe1c437867) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x153876)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1021f43c841) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768e9)) (.fork (leaf 0x15a2ac5188b) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x14be9028a)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1f21e42c839) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1d239c648a9)) (.fork (leaf 0x1c62cc538a3) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2744680d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x1378be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x140850)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1e43a835) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2744a88d) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2bf)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1922a444887) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2944682d) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x14b866)) (leaf 0x19a32462885)) (.fork (leaf 0x1fa1f43683d) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ce2a453887) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c236464859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x125643274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 35 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 44 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x132e5e27c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe21bc34831) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1b62744d81b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x188f0a612)) (leaf 0x1da344668cb)) (.fork (leaf 0x18a23444885) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x153ea053e)) (leaf 0x1822fc5e841)) (.fork (leaf 0x10c17b) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a625c49883) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1ea2d459895) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14267d284)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e2384688cd)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2bc5588f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x14f86e)) (leaf 0x19e32463847)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1d22a452889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x12964b494)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 37 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 61 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 46 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x12ce52278)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1722844c895) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x152874)) (leaf 0x1d234464889)) (.fork (leaf 0x1021fc3c841) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x14968b288)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1f22043c869) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1822844c821) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0x13a2344280d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1822c454891) (leaf 0x117e2826c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x136e6627e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x1422744a88d) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x2b7)) (leaf 0x19a3144684d)) (.fork (leaf 0x14e25c47887) (leaf 0x11b806))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14a864)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2644a885) (leaf 0x122814))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x13a8c4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 35 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 43 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 38 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(start h 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x13165b27a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21bc36869) (leaf 0x4c018))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1762744d88b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x15687c)) (leaf 0x19a32c4584b)) (.fork (leaf 0x14624c42883) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17a2c4568ab) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x152e9e28e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x18220420821) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x15a2a452885) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a626c4a893) (leaf 0x120810))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x142854)) (leaf 0x1822f45689d)) (.fork (leaf 0xfe1e43b837) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1c2344678cd)) (.fork (leaf 0x19623c4688b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e2c45788f) (leaf 0x112e1e26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14e86c)) (leaf 0x1131c5)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1fa3745e89d))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1d22a453829) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x128649490)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 36 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 46 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c03803) (leaf 0x12f65727a)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfe1c43782f) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1151dd)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x154878)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021e438841) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762b45582b) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x14685c)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c62cc51883) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15e23c4380f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e2d459893) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x13ae6e280)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1d432835) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d639471863)) (.fork (leaf 0x1ba2744a81d) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1a233c6588f)) (.fork (leaf 0x15226448889) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x10f617268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x14c868)) (leaf 0x1aa33462885)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1622a4538a5) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f236464899)) (.fork (leaf 0x16e2644b893) (leaf 0xd259d338))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16e29c4b837) (leaf 0x126645274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 17, 65] (by decide)),(inc h 36 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 39 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x133e604be)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe21b434831) (leaf 0x64048))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023846f8dd)) (.fork (leaf 0x17626c4581b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x18c7112ae)) (leaf 0x1ba3346588d)) (.fork (leaf 0x14a25442805) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x156ea6290)) (leaf 0x2023045e8b1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ca2b452885) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23846c8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x121812))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x2023f47687d)) (.fork (leaf 0x17a2d44a835) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x144e82286)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1822844e899) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c234464891)) (.fork (leaf 0x19a2744688b) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1f23d474879)) (.fork (leaf 0x1822c4578a9) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1706d95b0)) (leaf 0x19231c43847)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x10914b) (leaf 0x1161ed)) (.fork (leaf 0x1d22c454829) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x110197) (leaf 0x124898))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1722dc54899) (leaf 0x12a64d498)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 37 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 62 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 66 [74, 82, 2] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 47 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 42 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 92 [91, 84, 76] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x12c651278)) (leaf 0x1722d454899)) (.fork (leaf 0xfa1b43282d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1c23746689d)) (.fork (leaf 0x1b22644b889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x176ee62a2)) (leaf 0x1a232462849)) (.fork (leaf 0x1021fc3e841) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x148689288)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1f21e43a869) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844c891) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1121d1)) (.fork (leaf 0x15a27446885) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1e2304588ad) (leaf 0x116e2626c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x13f8ce)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x7e07c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ba2744d895) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2b3)) (leaf 0x1da3346288d)) (.fork (leaf 0x12e23c44887) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1161f5)) (.fork (leaf 0x1622b44682d) (leaf 0x10c611420))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x15aeae55a)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1d43685d) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15229c51827) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a2644a815) (leaf 0xced96242))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x17e2dc59897) (leaf 0x12363f272)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 35 4 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 43 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(start h 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 48 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x130e5a27a)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x10a16f) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1762744d893) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x184f022aa)) (leaf 0x1d63346588b)) (.fork (leaf 0x14622c42883) (leaf 0x119882))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1e234458871)) (.fork (leaf 0x1762ac4582b) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x14785e)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1f23a464869)) (.fork (leaf 0x15a29451885) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x340580a012223044010) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xda19431825) (leaf 0x10f1fb)) (.fork (leaf 0x16e2cc51893) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13ee764ea)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1de37c6788f)) (.fork (leaf 0x13623c4688b) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1161f7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x168eca29a)) (leaf 0x10f1c5)) (.fork (leaf 0xfe1ec3785f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22a453889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae2644b887) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x127e48276)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 36 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 60 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 40 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 52 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x13d84a)) (leaf 0x1722a44c839)) (.fork (leaf 0x1de1c437867) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x17def42a6)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2022043e871) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762b45588b) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x14ce9228a)) (leaf 0x1822fc5b83f)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf21d41c835))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1c62cc558a3) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x11718d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x11a62d26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x139e6c280)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21d42a835) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1ba2f44e895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444885) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x161ebc296)) (leaf 0x19231442845)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f23846c859)) (.fork (leaf 0x13e2644b893) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x125e44274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 58 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 39 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 50 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13365f4bc)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21bc28831) (leaf 0x43))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x116a2b)) (.fork (leaf 0x17626c4981b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1578fe)) (leaf 0x1a23346584d)) (.fork (leaf 0x12a23442805) (leaf 0x11a804))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1546a1540)) (leaf 0x2023045f841)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ca2a452885) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13a2644a893) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x143856)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f89d) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x19a23445885) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x16fed829e)) (leaf 0x1ce32463887)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1121ed)) (.fork (leaf 0x1d22c454889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822e45b899) (leaf 0x129e4c496)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 66 [70, 74, 2] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 46 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x12d653278)) (leaf 0x1822e454899)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644a889) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x17a6ed2a4)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x2022043f871) (leaf 0x1fa3ec5e8bb))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x14585a)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xf21a42c839) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1c62ac528a3) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a2344280d) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1822c454831) (leaf 0x118e2a26c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x137e6827e)) (leaf 0x1fa3045e8bb)) (.fork (leaf 0xfa1e43a865) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1422744a81d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2bb)) (leaf 0x1da3344684d)) (.fork (leaf 0x13222443885) (leaf 0xb7567236))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1fe3e47b877)) (.fork (leaf 0x17a2b45282d) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x15e6b5294)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42e83d) (leaf 0x15229444885))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd0599244))) (.fork (.fork (leaf 0xf21c434829) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x17e2dc53897) (leaf 0x124e42274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 35 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 57 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(start h 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 49 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 62 [54, 46, 30] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x13e84c)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21bc36831) (leaf 0x5602c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c237c6785f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1887092ac)) (leaf 0x1d636c6588b)) (.fork (leaf 0x14621441803) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15369f53c)) (leaf 0x118a2f)) (.fork (leaf 0x104a07) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a2a452825) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be35c69897)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc958b240))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x17a2d459895) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x14167b284)) (leaf 0x1822f45683d)) (.fork (leaf 0xf21dc33837) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1da394718a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e2384688cf)) (.fork (leaf 0x15626c4788b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x11361f43c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x16c6d129c)) (leaf 0x1181c5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1da3345686d)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ae2644b817) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x128e4a492)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 46 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 41 4 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 53 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12fe5827a)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1de1fc3786b) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3846f8db)) (.fork (leaf 0x17627c4e89b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1816fb2a8)) (leaf 0x19e3346584b)) (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1e23b458871)) (.fork (leaf 0x15a2ac4582b) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14f69728c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea354698c5)) (.fork (leaf 0x12223c46889) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762d459833) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13be70280)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ea1f43a835) (leaf 0x11221404805))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de3446788f)) (.fork (leaf 0x1922a44c889) (leaf 0x11c808))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1656c3298)) (leaf 0x19a31442845)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a4538a5) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16e27c4c897) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x126e46274)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 36 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 45 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 39 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x1346614c0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1e21c436831) (leaf 0x70060))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1422744d895) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x158880)) (leaf 0x1a23346288d)) (.fork (leaf 0x3105209411822042804) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x17a2c4568a5) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1576a7290)) (leaf 0x1822c450841)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ca2d452885) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xccd92242))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1ea2d452895) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x145e84286)) (leaf 0x3783005e8ba1682b04e03c)) (.fork (leaf 0xf21dc3a869) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422744c821) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e238468891)) (.fork (leaf 0x19a24446885) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1736df2a0)) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1e23b4588ad))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1422644b895) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1f22e45b899) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(prev h 37 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 47 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 42 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 78, 30] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(inc h 55 6 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d408dcc290237163c617400d818200360068e7281833994060c0ff1ccd003600680c1801e030608c80c19cc2030672880c19bf20306060811b9c0e046e6f8811b9be6046e6f1811b9baa046e6e6811b8bfe30aa060c0fb01830034060c0f50183045c060c0f901830464060c00301833984060cdf90183398c060ce4b018304d4060ce3701833874060c11b01833644060cda30183030409ecdb3027b370c6eb41359ca204d672781359c4a04d66408e26818303d4060c117018303e4060c00301833944060ce4f01833874060ce1f0183382c060ce0d01833814060cdef0183046c060cd910183368c060cdb30183370c060cdd30183372c060cdcd0183030409ac63f1859046e706811b9c16046e728811b9c9e046e6c4811b9b16046e061811b8c8230b2006c0fb001b003472640fb9c7e03ee07d8e40801b003408dc1190237003c08dce3b023738f408dce250237389c08dc11b026b375409acdf3026b049409ace1d024f382c093cc7d1c1904966fc8e068237389c08dce250237372c08dcc771b99003e08c800f801e376a08cc1190237000c6e241198232046e07c8db48233045c08cc1191b49003607a800c822f03d408bc1171b2503d607a811b81ee35fa07ac0f50237007c08dc115023735a408dcd6b0237357c08dcd610237354408dcd3d023734dc08dcc5f1a710036006811b822e046e08c811b801e046e001811b81f2046e711811b9bf2046e703811b9c42046e706811b9c16046e6c9811b9b4a046e6da811b9b8a046e6ed811b9be6046e6ea811b9bae046e6e5811b9b9a046e6e1811b9b66046e6d1811b9b22046e6c4811b9b16046e064811b8c8630b2007c00f0237000c6e3400f801e046e07c8db6801f0464007c00f1b4d046608b81198236365a08bc117023303dc6c0411781ea045e0928d6e81eb007c07ac1191aa5007e6a5801f81ea3532006c00d003f37e4704400d803e003608d800d801e0036001800d81f2003607b800d823200366fa800d9bee00366f0800d9bc6003608b800d9b0200366cb800d9b4e00366db800d9b8e00366ec800d9bb600366e6800d9b8a00366da800d9b4a00366c9800d9afe003600681279aa6049e6b481279ac2049e3008c2a801b352c006c00d1a99045e09281178232045e6b681179ade045e6b081179aa6045e0278d4c803f045c00fc003003f03e400fc00f003f046c00fc0f7003f049400fc119003f045400fcddd003f377c00fcdcb003f371c00fcdb7003f369c00fcd95003f365c00fcd89003f360400fcd6d003f35bc00fcd5f003f355400fc01f024f34dc69e411b81ee046e09a8d8281ef35dc07bc0f71af1045e0018117822e3722001cdbb0007000c6de411781f2045e08b8db881f336ac07cc0f91b59045e0078117822e36a2007c141001f04d4007cd99001f366c007cd89001f360c007cd77001f003c6bc4117822e046e0a08d9c822f046c08bc1171b0d046e093811b823635d2093c13d024f049c6ae413d828a04f609e8d48828b454c0a2d1511a69050608b8141826a361208bc11b022f045c6b9411b824e046e08d8d5a824f04f4093c1271a8d04f68a8813da29e34ca09ac117026b04946b841178236045e08b8d588237049c08dc11b1a89049e8a78127a29a34c2092c117024b04646ab41178236045e08b8d428237453408dd14b1a5d046608b8119822a350208bd14b022f45246964115a29204568a38d2a822304448844113a20e044662091048017002c7e3410f80163f12086c00b1f85042e0058fc08213002c7df41079f7a002e61b8fba80130024005ccbd0015041600481059976002a003c009000f32e40054005800a001e65a800682070014081ccb3000d040600281019962001a07fc00901ff320c0054003800a000e63a800680030004001cc73000503f600080fd98e2000a07dc00101f731bc00140f9800203e6636800281ef000407bcc69000503d600080f598ce000a079cc4301e730e462a40f1988203c661b8c5281df30e4077cc4318a103b661b80ed9882313a075cabd0015039e55c800a81bb2adc00540db955e002a06cca850015034e541800a81a329fc00540cd94f6002a065ca730015031e535800a818b299400540bf94c6002a05ec00b017b298400440bb93de001a05cc9e9000d02de4f38006816b279400340b393ba001a058c9b5000d02ae4d78006814f26b400340a3934e001a050c9a3000d027e4ce8006812f001c04bc9930009023e003808f931e0012045c95d000502263ba8002810f1dac00140858ce6000a041c67100050206337800280ff16d4003407d8b66001a03dc5b1000d01e62d7800680ef16b400340678b52001a031c5a50005018600180618b3a000202fc00300bf166c000405d800601762cc800080b715b400140578ad6000a02ac5670005014e2a5800280a31524001404f8a8e000a026c3e30011012e1ee800880930f6c0044047876e0022022c3b50011010e1d8800880830024020c397001500fe004803f872a002a01cc00900730e4c005403786ae001201ac33f000900ce19d800480630cd4002402f86620012015c00500570ca40034029800a00a61928006804f045400440218226002200ec1110011006e08680088033041c004401781de000200ac0890009004e0428004802301fc002400f80920002006c0350001) (q (ReplayFast.packedGroup 6 0xcb62f68de280871114021c04308810cae743832b8da23a22194c6cd18990c26617830986120632193c3d1064f0f54193cc45064f2a9c61d43198a7e30a2174cb4d05b1076617481d998ba0762188c0f700e10c36616830d80d20c6216ccbf71891092646d8248859b3f24166c8df1f950a9e7f182a79fca0a9e16682a785b2312a122c245054f30bc153c86f186905f6188830c82ef05f40bbc1770889038e61680e3854e038e0718327812a02b2192c5db064b17ac0774323894e03b2190cb4d17f50c760c3831d991a063a18cc091054d0c5e5fc8c48862b2d2c12843138f1e30d2188cc3d0623334c4ac430f98920c3e5f9830f9a162fe2186c95518790c2e5f98c4885f7184c615427784ee0bea184cc2f0613318c0c4430795520c1e5508448860b2234182c895060b30cc182c1af18610c0e0348303823e0612180c55f06032a9437f40ad814a02b605680ec85fb311417ec9d505fb08345c2427784ee0bf64478c3284fb09f417ecc3505f7225c61840df80e6037a17ccc3f05f3293c17cc0a314950bde42482f1911a231a177cc3305df090411442e185c20bbe5ae8c3085db0c0c61e42eb827e03c2173c66b18590b965c982e589523122008c01105cb317401642e3970e3112170c20d05c311cc62240119852004600882e180260092074c0e918590b7e30d8c2a85bb1a2461f42db80220b6e00982db82b630aa16acb7f18890b4e1148c3285a30df4168c37705a330fc168ca4b05a325cc61e42cb82560b2e09782cb98520b162aa86fe857b312415ecc07057b2d3415ec89517ed0ab6159830285572714155c9b901dd0aa662282a9953e2dfa153c0df18590a9661782a588020612151c2e718750a8661682a18cce0a8666d866a853f2c2414fcb0b01e5088e3618222853b2ba43ad429b92f20a6e4be844085331e1c46042978636110214ac27308910a4e6228293965e0a4e6088b7e828331140a0cc0502810a4661d829191a60a462ac8291954a0a464b8890e850f0a1c83e4285850a435a147c28720fd0a36143908085170a1486c42898c5e1992143d077050f040c83c4285a1a60a1608290d484c7098c84a428384c6425a140c263213109fe879827f883a43d213cc007075d09ce2098273881a03c2138cc2d04e319f4138ca090cc909be61a826f8cf62302136cc3504db1a0c136cc1f118100d64b88a4a80673124019c033006b00d427d4147988a051e609814682c730cc0b1cc3102c71e940b1413b8da204ee09d8c3084d719ec135c871118109a60a8826987e6061a133c00704cf10241d7426593ea099650080ee84c7423c131c005212109862aa82618d461c2212fc68904bf203c460425b90da096e427825b985e096e0a88c32829b1c940a6425387960eba128cb851889093e245824f95522dfa126ca05049b2ba45e7424b945603ba124cb2d049328344d2424397ea312211fc069185108e6602823993aa2e1210fc9bb043d08de1fe8c2e843f312410fcbfd043f271c10f423595d608d62018c3c846702ac119c06701dd08c605580ee845f287c07742238d9e03ca10fc0ef043f287c10ecb8f17e9086e548821b953603ca10cc27702b9084e61f8213943e084e4fb8a50842325f461f420d96ae08365a7820d9862083623d8c48840b0df4102c377040b292c102c971187908065268c3e826730bc099c133030907fe24e81ff974231220fecc2f03fb06340fdc14903f7054407841f980e630f20fbc4fd18910536394814d829a07de07981f7820a03c20f8c5c90c2107b627d8c4882bf30d40afc15f1181079e4608c3483cb31140f2cb8503cb347c5c141d985e230ea0e9d14522a907268a191548003000482841c78002413a0e1c00120990706000904a81fb03f477d41bf81fa3be20dec0fd1ded06ee07e8ef4837303f477941ad81fa3bc2006c00d1d0903060608e708357030473741a9818239b20d3c0c11cd5068e0608e6881f703ec72541a181f639220cec0fb1c8d066e07d8e44832f03ec721400f801e38e20cac00f1c6d045e08b8e1a8327045c70c40f581ea37b20c8c0f51bd5046e08d8dd08307046c6e74003800637020c0c0031b7d03e607c8db082ff03e46d7407580ea3682038c0711b1d05ee0388d8c81ef03dc6be417981ee35ea00fc01f1aa105d600f8d4e822b045469f4173822a34f20b7d1471a5105ae6218ba482d3310c5af416798862d020b2cc391201058e62081c282c330fc0b0ca4b02c329340b0c09f02c3346c077415f8d1630aa0aec8c91869056e2aa815b8ac200b60168c2882b331040accc4502b32cc423141578126055e04881578c22055e2ab8c28829731140a5c80b028f2cbc5bf4145988a05163ff8141969a2e0209ecc39027b30a409ecc3d027b0b1c47041258d8e049636a80f28233104408cc41701e1000682280018002411a07eceed01fb03f4777400f822e003e70f800f801e049208bc0f5022f046408b400f8232003e0078df281eb046c07ac0f51ba5046607a81198232375a08dcdcb02373734049c093023730b408dc5c71855024e049811b9852046e2e68c2a822f37bc08bcdf91c0903d607a81178006370a07ac0f5022f03e46d940f580ea03d608b8da280eb01c403ac0f51b2101c66c480719b1601b60368071985a01c62c580718b2601c6614807180e230ba036c06d00eb) (ReplayFast.packedGroup 6 0x7e00f8310851b0fc418841c9a27e0722145d141039105be692816e850f349c0b7411182220e8a089c113066d044608883a48227044c19f4285850a0eb2141c28306b90a1614283ae85070a0c1af4285850e0a2a141c28305090a1e86483b08507431c1b0428185020eca131c263076906fe0df836285030a341404263850e0a0a0dfc1bf04c50a36146908c850f0a1c84541bf837e4222146c36705190a1e1b2828e837f06fc1434367a0d20eda1b2d067077106fe8328364820f3e9408341bd879e0ea20ddc3d1077506e61e983c2835b0f941f041a386d20d9a0cbc3df032f3dac1f141839e860f9a07ec0fd075506060df83da82ff06f41ee417b83760faa0bcc1b907d905d61b881759dae06b208dce53034503e671481968007000c08d407581f2060a001c075000503e60ba818080eb01d407c417582fe05d66cf817582f605d66b1817882df05d40b7c16f1a750d6e172835a88ff0e4c61d41d3a27a074e0e9847fa27211fe89b847fa26a11fe0e4847fa28211fe665913e848b091423fcc3310c511ee40b8c2a83f32b6c0fc4303860630ba165c12305950bde17b8c34849304041244253800e094a12fc25f186909a61348c2e88f301b42ca423984723112239c32715550d161a28c44863b0c74617422d845a30ca113c227186507be0f78c3088db13dc6244463918e30d2230c763185d117e4628c3488a3230c61a4187830e30ba227cbf1189111363338c2c804b0094614443d8fc630c221dcb81188910e65c48c44886f1fac61844318fd230c2217c7e5186110ae5278c3e8853294461f442792a630f2212c913187508961128c32884713d46244169841a05a20c6c18d185d062e0c58c2e831f063c6174185830a30ba210c4951889107e3328c2c882b198461644118a8a30a2207c5431851102e3088c2a81cb0394616433982020ce2070c0e11859101e5258c3e880b185c6154023804630a2201c90f18750ffe61683ff94120ffe3418666829b05540a641b183620ffe3d28c3083ff0b940ffc1ff18650fd660883f5965e2f3a170c1011349083610682e0877b04141de401f803e359a1f8c01f1ac90dc61b88f0087db0dc478143eb86e23c121b5c36b1eb90fa61b58f5e87cf0dac7ad436986d23e1a1f2c3691f110f8e1b48f8486cf0d9c7cb43e186ce3e621efc3671f290d961b2907086c70d8c850436186c2433a1afc35f21bd0d761ae90e6867f0cfc8874337866e445a1acc359224d0f761b88f0687b70dc478443d986d63d821ebc36b1ec50f561b58f6487a70da47c543d186d23e321e7c3691f1d0f0e1b38f9a87770d9c7ce43b986ca41ca1dbc36520e90ed61b190a287670d8c85243b186c243421d7c35f21c10eb61ae90e887570dc478543a986ce3e7a1d3c3592251003e0078e82874b0cfc88843a3866e4462006c00d1d3d0e8639083a18e2a03ca106c46d041b08346224059985e01660a7805980b20c721cfcc45073f27541cfc7ff17090e7620f839d884203c201bc037073b0e24076439b80da0e6e039839b80d20e6e61e839b98520e6e469839b940a25420fccc2f03f32b740fccad903f307e40c243998a4e0e662918c4c872f30bc1cbc073072f102c0c24229815a08a21cac45f072b114c5bf437b987e0dee5ff837a82671ac4099c6a9026730a4099cc2f026701a4099439393a630fa1c8caa107231e3437f438f8b6e03ba1c6c55518510e2e2ad838b8aa231321c3cc2b070f1c041c3c7cf0c350e0e036838380d20e0e332838399be198a1c0c223070303cc1c0c6a30e0506260c48c2e86ff2a841bfcaa908810df6090835486f7287c527437998920de624d8c32858b1fec16241958c4e065631780ee82e704ac61441358a8230a208acc31022b03cc08ac223022b1e9c3f440fb940a03ee5ff8bd281ef30bc07bc7110ec503060d780c1836e030661880c18ffa03065a680c184461fa2038cdf91c050036006800f8182003e007807181ea01c608d8071800601c607c807180ea01c603880f781ee03ee00f80fb9aca03ee6b080fb9abe03ee2b08c2a801f003c07dc11701f737e4701400f801e03ee72f80fb834203ee72e80fb826a38ca00fc01f01f7045407dc16f01f7349c07dcd2501f705cc07dcd3701f7316c69c400f81f6003e00781958326065670681959c1606560ca83799c4a0de663e8e2686e33bf41b8c3131dfd0dae615836b902e3d621b4c36906d730cc1b5cf8106d7218c7c143699f020da61228f8286cf30d41b3cf9306cf09dc7c84365a0d60d96080906c86c70d8c1b2cc3d06cb30fc1b2ca0521390d8e1b18365985a0d9684e836586f6426a1b1d09d06c7285c84d4361a1960d8600390cc86bf43741afc32721b50d76871835d801243921acd12306b344941acc35906b72e6c6194359a24a0d661729122867f442c19fc33f06b331141acc45922190cfe885833fa21a2cc219bd113066f445419bc33705c30b846244337866e0cfe19f8c4486af32140f44355836607a21a9c5b901dd0d4613981f6869301f407743479f920d1e46a8fca868b327424a43438fce30c21a0c00501dd0cfe889833f88da445219ec11f067b04c4139433ba26e44ea19bd113066f083488a4335986a0cd633d8c2a8667284c5e9422b845630ca198c61518550ba61748c48865f30bc197c12b065f01a40c7432d9bc2))) (q (ReplayFast.packedGroup 6 0x30ec151c31b0545137e61684df909a137e0ca82e689bb406426ed01709bb136426ec92509bb175c26ec5e101dd136e87a84db823243ca26cd01909b3405c26cc3ed09b3247c62643e987d230fa26bcc2909af153c26bc2df09af014409a41399d1204e609c8e8685d730a4175c06d05d701cc175c31905d7237c61e422f944e08ba04cc09d01330264076413b82760baa022c04501e105b6070816d82da08b2267cc3d099f01bc15640f788c203de07b84ce89273114249ca91092710ec249c0d90e0d0fc604983f181220fc61c6840a815f3834057c0af1c150fb680c83ed9256405a16bcfe505af0b5c7f143e988520fa668a8200855b0ab461e4391992607a2118c6ab04631abc118cc29046302440f4407b80f608c209acc29026b04d41c8ccd308210d765a6834286a7172c1a942a9877e0aa61e380f0853b43d414ec29f21e5069e2c6829c819b0b54066c0cd04a105e6622817993b60aa207ac5550721007e0d3801f803e03d619b80f5835203d673f80f581ea05e608d81799d5205e61b1817982f605e61f48179835605e674081799d2a05e67578179801e05e60d081799d3605e6758817981fa05e6765817986ce05e61f6817986ba05e6763817986ca05e679081799e3a05e60bc83f19e6e0fc679983f19e5e0fc61dd83f187620fc61d683f186be0fc61da83f183760fc61dc83f1876e0fc61f8849387a2124e1e784938786124e7ed84939fae124e7e984939fea124e7f884939fda124e8078493a016124e803849387ba124e8148493a04a124a26ac2bb04f1133e38c80f289970ae407644c18bb203ba25fd019097f249480b44b79fee12de7f984b7891612da25ec5e9189912de80784b7a01612de81384b7a046124e1ed849387b2124e82e8493a0b6124e24984b787ca12de85f83de86f3221c1bcc89506f112d62bb8c4c89670804259c0a702c10d3e1a784b393ae3112258c29b095f0c7c61d44ad985612b63fd84ad8abe0bea24ac58318990b1635b82c487ab400c81043a9a006406a0d1cfcf1fd101d603a8fee832f3f3c7f7410b832e042a083c1a3020d0e8e0cb810686bf3cac1d4418386be060a1b8cf2b030505d60ba8f1282f305e478c428d851a3afa1b5cea51d7d0d8e7528ec486c339ec746411b9cf63a4a07cc0f9023504261ea807580ea042608481a383460d861b5835f87460d761b8817982f20d761b1828d86c2069e1af81a786ba03d607a81a6840f11ec103419b93aa30fa07ac0f50335007e00f849480070a340014191851a0642038c28d00e112ae146849487ab0a341ea4075851a01d2084c28d0211068e14681a286d70a341b543a3851a0e8a1b8c28d06e105e6146817886c70a341b14361851a0d821afc28d06bd0d76146835c834f0a340d3419b851a066a147c28d051d0c46146831081eb0a3407a44a9915e2da2253c8af11dd128e51b85fc89432c44556449f9622262224ecb111209126658886d888fb2c4457c446597522e9a0e2c47d08c9045e25781c480e301c408b449580e238520c8c19109290a3e1478e1086230c4470840038006384224ac0031c2d03d600180f4874f0e9c8984111a1f604421f0d0fb07c10f9e87c83e0850b0a1487843df87be43c2140c28107cd124e14090b4800340b400043dda05a0f72245d02b07b912067fd901287e33fe480943d39ff64052005c00b1fbd0ed61e98fde837b0ed40de43bb876a0eea1d9c3b307750fb67928f3a87d73c8c79d43699e463cf207eced101f90cfe7688368801b003475b41a1801a3ad20c9c1930341045e08b833e87d3064c19f428f851e37fa001c0031bfd0c46001831087c744d489d416f9a6e05ba143cd37050d0a0e14190ee84c7098c1f143e784c642da1f2c263216106fe0df90ac87c706fc85940038006379a038c00300e10a3e001828e874f44841d34359a23e0d62088d10302210f868808110822743fc0894285a18a0a121efd0c305090a0683082808003410c00043dda08200020e3d03f038d0f6e81e81c6838740ec0e143d9a072070a0e0d03703810f5e81a81c087ab0f547f5407580ea3f421eac0751f99002e7dc800a87a73edc005410f9f6a043a1e8cfb3021d04367d8810c879f3ebc086410b9f5a042a1e1cfab021504261e18108820f3e9c084407580ea041a1e1c0751f5106f67bf81bc87773df40de41bb9ef206ea0dccf7703710ee67ba81b8835b3dcc0d643b79ee206b20d1c3b70345065e7b681a280eb01d40cb43b780ea3dba1dacf5707a90ece7aa83d487633d4c1eb43af9ea20f5a1d6cf4f07b10eae7a683d887533d2c1f443a59e920fa21b5c3a506d5060e7a2836a80eb01d40c143a59e8e01d603a8f2887473cb403ac0751e210dc603a8f1481fb3ba407e43699dd603f20c0cee703010d9e772818082ff3b8c0bf43659dc205fa0bdcedd02f505e61b2817882eb3b640bc407580ea05d21b2cedb00eb01d475e43639d8201d603a8ea286c33a9c03ac0751d150d7e747807580ea39e21aec0751cf906ae72d81aa835339640d441a786ba069a08dce55034d01d603a811a86bb01d472b41a19c6a068219fce3303410676718819c866f38bc0ce419b866e066a07cce2b033501d603a80f8866f38b403ac0751c1d03d603a8e1280e303d40384191832201c203ac0751bf90c46700807580ea3792147c0751bd1) (q (ReplayFast.packedGroup 6 0x61219fc561067f0e4c25b42638726098e2b08532803f150c00fc393003f152400fc561003d04261c9826281fb150c07ec5490211003600680fc8623003419f40038a92000a0c8c54903210a3e2a4828e83571524188411b8a86046a038c071035512ae2a484aa80eb150c03ac54900e90a061c98280850b158414243618a860d821efc56107bd0a0e2b0828287cb0e4c1f241bf872606fa146c549051b150c14641838a86060e2a48182820f1524083c543020d169e2a18e7e8b4b150c740400f801e3a6a025c04b0b4b00740784567985e159e200856780e6159e0c48567854a159e08e85678ace11022d1cc2b0b471fec26745a1825616863bf8c2e806b30fc01aca0500690d0e4098343824e0d0e0d78343860a0d0e6188343969a0d0e19283428b3f2cc42cfc4591889120e1068483890610ea201cc3b0807234c201444d985a11360ca844c8b3b31142cec9c30b3b1ffc2cecb5503c9166e193859b96460fca2ccc20d0b332d340fb44118fa60bea03ecc2900fb287c03eca2700fb0d4c03ec41100fb0c6403ec61d00fb236c03ec07d045d13ee61584fb902a133a26acc4909ab2d3422744cf9856133e2e084cf8aaa102a1d4d019075324a480b40838156020e04183a981de0ea650e8c4c83e30f2426a41c1985607062aa81f0836f1f3c17d41b187ae06c60e081b18a960ea20d0cb9917a501ee616807b987e01ee504807b889a01ee03d8428832713ec2674127836e049e0d88c32801b003c006c1a1001b3a84006c00d024f3a1c093cc871d1101c62a4807180e2049e71381279c4a049e09381928a9740bc2a5c54b20610e4e84183938726166661d8599a10a16661a78c3e8727420c1c9c393210915868768561846a43aa007c00f0a8739d42a1c5431ced152661585499ac215262b08d5e801b3a6400641938956064a15ac2b50a93152461d45958abe102a0a6c153029b05346194593969610ea2c8cb4d073d163e6668404855b0c6c156c2ad18790ace7e482b3857e3f2a151cc3b05471584151c55505470a8c159c2b318511636383858d8e021636280858d8a861632114c22918651636614858d80d6160a156c06b0559162e18f840686a30d44624417380e605ce2aa817382e6160a2c3cadb0b0f30bc2c3cad90b0f30f42c3c0730b0f13f42c3c7fb0b0f1c042c3c2cb0b07157c2c1cc3b0b0715542c1458595b630ba2c1cc290b0702442c0c5610b0315542c0cc290b030acc011457f881e15fe03b83188afb30fc2bec689080d03d635180f4809b30fc026c68907e5010e021804d809a11122bcc4450af332a422443f387e611022bbc3cd187514666248519886214622bac40b0aeb15bc17d457381fe09ca063cadb018f30bc063c12303f102fe05f80c68807156420144b1864e12c22b8c7fd0281037e1bb80de89630dfc1f9cc3f07e712c42034151985e05461f9815182a206222b7c0670adf0284273456d825a15ae08e82728ad330bc2b4c1490ad304740c745458a8a1c1a2b3c0430acf11142b3c3c7009901162208045888601161fc804587de0112204ca9b0811159618d85658802110214bc3cd052d10263fe8409969a10265958b8a879710241e545639fca158e6538fe2858f3f24163c2c71f951576706855d8c62382a2abce890aaf148c743414d9d7605360a68eb88aa7061c2a9c2690aa70524078454fa14e153e854854d871215361c280ec87970f2c2a6c4550a9b04b4158454ba032152e65590168a5b0a1c296c52d02dd15267e4854991ae3f2a2a3c20f01d1034618580d181a2090a092ce89024b0494743454599ae1c2219cc457067114be143852f8a5e05ba072c0ad01c9150e09785438d5e30ba026c04d01e1039607480e598d603922a0c7090a831bfc2a0ca97044514fe384853f99ee1c0a112c0ad044914e62938539940a14e6504853981be30f21b6c36d0a730dcc0764533816a14ce5118533a03214ce85384b685eb406417ac2f5202d14c600280ec8a573784295c5f11bc5149e5058c3e81b7312406dcb8d01b503065c880c1971a03060608c328a470494291c0090275145e28b8c448a3b2d4c171443985aa10e668484388a37429c28dca332151146611782428a2f094428bccf908710bce80c82f385e6405a254c8ad095312a40b44515988a14566248515986214565a6851584a214561718515843e145651f85159522145654d8515848604565c6811480f702e403d4513987e144e4b88513939e101a1ced0f5073b0e74879450d940a30f2285cc3f0a173114285c9bb0a1710ec285c0a70851141e128850797ba10a2281c5030a0f18cc1694503832a140e619850381de140e0d785038c520b4a06dc0db05d114063838501999e1c0227fcc3309ff06cc27fc149045513f656284fd95a6088a27dc401187910c621e843180fe10c215acfc9056b0ad47e541539d76054e0a98eb889f30acc27cc06f004501e603c84f886531b2419444f980ce0d0a27bc32709ef12c41bf40fb81f630f215ec273057b046415e42b1856209e227ac72909eb1c9407940c7818e0b5219cc2af067113ce16884f393aa30fa0ecc1d91875133e61e84cf8636133a278c3c109e30c6c22344ed987e13b611783e889d7170420a44e98626079a273cc3f09cf08bc21444e58156058204dcebb01370e8475c4017802e026e04d8c4a8547) (ReplayFast.packedGroup 6 0xdc42d2c0010b4b0e8c2d2c197068f401c188d0250bf90ad661982b5836a04e66198139814a0b4a006c00f001b0c44006c139001b30cc006c00d056b174c76a4139801e04e61888139801a04e60a98ed2801f01c4007c00f02733a5409cc2b5027330c409cc5a5027304e475042b580e20ad600782b586563a52159c347056730ec159c2b505670acc61e43119d960c420b0cc3f02c3289c0b042f1986a0bc642782f08033061400cc18900330064021407180e21a1672886858b36393a341c1910d070cdc341c19d0d073894341c0af00050b6e01e82db85b61a0e26580228d0330ac340c0ef0d030c94340c9bd05f50b364de80ee85670b34159c2b3185113e627c8c288cff166c2734679864e19e655085648cef149c33bca05032519d6333867597aa19d629381928bff0f6c2ffd0230bfd19ce04981e88ce316b41d340eb814e03ba073c0eb01cf039c16c4597a14e165e12590a88ac711a421044a786ca129e0bf84a79da6129e0a98ec288f33fdc23cd00f08f3404423ccffd08f3158c7f8413d929604f623c813d827a129e25385968cdf30fc337c9d1006919b608e866d825a19b6078866d84e619b61df844882af1a240abc9d102ad19ae616866b909e19ae436866b986619ae617866b80e6038a334c2110b79191e82a86478422414a2b8c571188904de62281378ff2191a097c12f026f04dc617466797aa199e68b8bd68ccb051461846639fda198e1ec8663a01a408a17bcc3505ef300417b466198322f3a32fcc2b0cbf200c2f0465d987e197660284ec8cab311432acc110ca7275416a402d805a194e62e80248ca3097c615464d81320bea28ecc450a3b2a4428e464b87fa15e2324c59b0c930c4c0f34647988a191e5a68647980e09422c0cc330b0331242c0c49b0b031414170c4ff06a10afe2aa82bf98520afe01e82bf80460afe2c082bf857e0b8661e82e193fe0b82322cbe307d115ce1938573843615ce2b9844a8c87166c231427d985609f64ea827c8a9301b42a4c0730a93152420a44af983212be5028bd2883f20bc20f4211842212ba320cc2f0c8301cc152463f93b230fa24ac57b09290fde1fb863f84e618fe65684488c7b30ac31ec325080918ee60c81e68c733ffc31cc5631ff918de3c68c3485bb30d416ec2dd1855188e6178623833e188e09182a481cb1a2461540e3985a038e07180e586da03961b980e5811a03922cdc6231855037606e82428507166c203411185060442007c00f1d6516960078eb080e301c42d24635944a18d65148c4c826f1af409bc1371851188e3458c348aa7154c61744d789ae30aa07bc0f7185d17ee3118c2c88b317ec622434d848a116214cc299186903d640980f48547157c1514339869a0ce206fc25d01bd0bae03482ea84631aa411841a7834e30ba243cb31090d14be2978c288c6710ec319c7d90e0518c65a68b8a8bff0f642ff462f868a30c2316c35b17b118ae56c8bce8c13401c304d0090c1318247ff4627911a07b2312c6251869092e511824a8c4b1e34312c80103cd0d1e15a8347868e30f2311c67b0c47170c20a431f954a0c7e61d831f86360c7e18f8623987e188e61e86238d06188e50384068c4340c4310c949205d14362a1850c8977167c25dc4bb0c430d6c5eb450d888214362cf850d89921436200850d8a1a2f3a30fcc350c3f1a2430dcc350c37221c2314619988a1866552861990220b5230bcc350c2f1a2430bc81303cd09f6344840a83db31240f6c27d03d9185661a86158fee185644a84628b231644622461390da184e1328bce8c233c34308c1271e1d039661680e5847a0392307cc490c1f07b4307ccc508451836220860d998a111a305c689187d18267fe86098ac6068a302c35b06a118066188601864a10ba2ffd05b07bd17f60e385fd87be17f682d81c387b2070e0e185fd8a96407a186cc2d061b095418645fb969617ee4e1825086bb0d7461840e3985a038e11e80e28533307414c45f184063112027cc2b009f1714027c405009f013c20545ed985617b640a840a8baf30b42ebc6830baf21c42eb45e19856178661f85e193a2178634485c68bbb30fc2eeca090851176618d85d9879a112a2ebca090829175624585d5a04e17561ed85d5a0ba175681185d587b2175682d85d58502175680f85d587ae175682c85d58212175614285d5a17242fa089c1130bab42ec2d3c28321ed06a60d485a68ba73aec2e9c71b1d710f7e82e83df85020f7e1f283de8ba3171407742c793760b1e4e380ee856b0b1c15ac2b51851173614085cd82120f7e85f83de88b3133422cc45917a9171e20584e589ca0bea2dfc40b0b7f019c17d45bd987e16f650485bd8d06101a21cc439188910de6188437886e16f6685842e8b6b10ec2d9c7d905f516c661585b185f616c666f833087c342fc1f0c3e10b6342ec14145af95c2088a2d6d0fd0b5b09fc1f3413b82763a1a18bc22f062d0d0661583418b860d0633e840a8133177404cc5ef01330d0404c45ab986216ae4438c328b5331142d4caa50b53276c16a45619892158644a8c3088d7221c235c88d08d730c4235c46b189115262e08c2c87ef110c1fbc44107ef0fdc1394543846a1102272c06709cb13941004487864e121e24382d48a6730d4299c81103cd12de13e8462872730d41c9c84d08c5012e0c7804b8096)))) (q (q (ReplayFast.packedGroup 6 0x15e43880579766015e5df80579772015e02b813b988a04ee09d82d998620b6615e82d989e20b6661d82d98c320b664e78c3e82771a1409dc0710277003c09dc00d0277184409dc2b30277446c09dcc45027730bc09dc5fd0277052409dc0730277061409dc12d0277136c09dd0fd02770fac09dced50277054c09dcecb02770d9c09dcf1f02773cdc09dc3bb0277048c09dcea10277389c09dc0af027712ac09dc337027706a409dce9702773ab409dcec702770d9409dcf1b02773ccc09dc3b1027706ec09dc00b027707ec09dc28b0277016c09dce9102773aa409dcec3027705ec09dcf1702773cbc09dc3ad02770ee409dc10f02773f6c09dc13b05b330ec16ccfff05b313c416cc2d705b3120416cc27305b30af416ccff505b3312416cc3e305b33d0416cd00f05b30e9c16cc3a505b30edc16cc10d05b33f5c16ccff105b3402c16cd02905b3000416ccfa105b30f0c16ccfd305b33fb416cd00705b30f9c155cc3f055742e4155c51b062104ee622813b902204ee2d48c2a80af07d402b405b82763a2202bc68500af01c402bc00f00af003402bc61100af0acc02bc24500af21b402bc5fd00af096c02bcc2f00af213c02bcc3300af052402bc2a900af30fc02bc86900af01cc02bc18500af04b402bc05b00af312402bc51b00af43f402bc4db00af2ee402bcbbf00af2ecc02bc12300af18c402bd11d00af2f2c02bd12b00af0a2c02bc3e300af0e9c02bc3e700af42e402bcf6900af3c9c02bc3eb00af3b5402bc15300af3b2c02bc36700af3c7c02bcf3700af0eec02bcea100af21c402bce2700af02bc02bc4ab00af0cdc02bc1a900af3a5c02bcead00af3b1c02bc36500af3c6c02bcf3300af0ec402bc1bb00af002c02bc1fb00af30c402bcf3f00af0cac02bc3ab00af3a4402bc3b900af3aa402bc10f00af3b0c02bcfdb00af05ec02bcf1700af3cbc02bc3a500af0edc02bc10d00af3f5c02bcff700af0f4c02bc057055730ec155cfff05570b5c155d00f05573fc4155cfa10557402c155c3c3055740a4155cfd305570004155cfed0557401c188405790d2015e4368057985e015e122805780e6015e0c280578246015e61880578fea015e19580579e7e015e42780579866015e2fe80578292015e096805784b6015e154805780b6015e6248057a1fa015e26d80579772015e5df80579766015e09580579852015e3188057a23a015e5e58057a256015e145805787c6015e1d3805787ce015e0fd80579d42015e097805782a6015e05780579e4e015e76a805790e2015e2ac805780ae0aae7fe82ab9f420d1a02dc50907ed015e0068057801e015e03880578566015e30880578d0a015e3238057909e015e7b4805790d2015e793805790da015e76a8057985e015e619805782a6015e750805790e2015e71380578956015e19b80578352015e74b80579d5a015e763805786ca015e78d80579e66015e79f80578756015e1dc80579862015e19580579d22015e75480579d86015e0bd80579e2e015e7978057874a015e1db8057821a015e7eb80579d96015e1b380579e3e015e79b80578762015e0dd8057821e015e7ed805788f2015e1f580578776015e00580579fee015e1e98057a172015e61f805789b6015e87e80579772015e14580579796015e89580579766015e18d805789e2015e16b80578c1a015e08c80579fe2015e624805787c6015e7d08057861e015e28d8057912a015e1d380578786015e50f8057945a015e518805785b2015e1f380579fa6015e7f68057a01a015e81480578002015e15580578bfe015e61480578ab2015e3fa8057987e015e80c80578bc2015e61480578ab2015e4bd8057920e015e48680578e06015e194805780ae016e02d840e855730a4155c55905571fd4155cc3f05572ee4155d03105571884155c9430557253c155cacb05572b84155c57f05570c64155c22305570aac2a2c4b30a8b22e42a243118c8e0c421a3c00d068f1a141a3c071068f003c1a3c611068f0acc1a3c647068f3da41a3cecb068f0d9c1a3cf1f068f3cdc1a3ce27068f30cc1a3c0af068f12ac1a3c337068f06a41a3ce97068f3ab41a3cec7068f0d941a3cf1b068f3ccc1a3c3b1068f06ec1a3c3ab068f0ee41a3c10f068f3f6c1a3ce91068f3aa41a3cec3068f05ec1a3cf17068f3cbc1a3c3a5068f0edc1a3c10d068f3f5c1a3cff7068f0f0c1a3cfd3068f3fcc1a3d011068f30fc1a3c51b068f0fac1a3c3bb068f002c1a3c3d3068f42e41a3d00b068f40a41a3c001068f18f41a3c447068f011c1a3cfe3068f3fb41a3463d84221782318cc3f0c6307ec318c1490c632044318c1f50c6330c4318c2bd0c631124318c4f10c631424318cc3b0c633124318c9cf0c632a9431845fd985e17f6039818887ab30bc1eac25507ab048c32041b187aa06c204dc1530137026c61745d3987e174e61585d39412174e33e85d38426174e31e85d38b6e139a2d2c0710b4b1a142d2c6110b4b0acc2d2c6470b4b3a542d2cead0b4b3b1c2d2c3650b4b3c6c2d2cf330b4b0eac2d2c1910b4b0cdc2d2c1a90b4b3a442d2cea90b4b3b0c2d2c17b0b4b3c5c2d2cf2f0b4b0e942d2c1b90b4b0f3c2d2cfd70b4b30cc2d2cf690b4b02bc2d2c3b70b4b000c2d2c3c30b4b03e42d2cfd30b4b0d842d2cff30b4b0dac2d2d00b0b4b05d42d2d0290b4b) (q (ReplayFast.packedGroup 6 0x4e62480139802004e0098047987e011e50280478d12011e27380478cde011e4ea80479876011e1e68c44802730d4009c23700273124009cc01002721a4009c0470027004c123cce1048f173c123c5bb048f30fc123ca05048f1a24123c22f048f139c123c615048f079c123c42b048f18fc123c9d5048f30c4123c313048f0844123cc45048f1444123c345048f13242204237986a08de6708237846e091e1938247987e091e34482479832091e33782479876091e1e68247988a091e4ea8146846f011c11bc013046f141411bcc35046f21a411bc5c9046f30a411bcce1046f30fc11bca05046f1a2411bcc19046f118c11bc1e7046f0c4c11bc247046f133411bc2370605133661a84cd90d2133667084cd987e133634484cd983213363bf81e6848f30fc123cc19048f091c266c4d3099b13342d3cc330b4f01342d3c8870b4f18fc2d3c9d50c5d0c0e617830380d20c0e2d383028d1719c419d4687879e17fa1fbcc3507ef30641fb44f59d7613d627a8eb88d0b2744342c97114ad18ee344863a8cfb304412646478efe182a313cc350c4f306412f460b986a182e609860b8c16079a308ca050cc118260bd86628bdf0f0c276d00709db18f47f643f59bc20fd62f78de2869b0d441a6c46701e10c0e1818294868f0f0c31e430983f60c260ec8309823e0c720ecc1fb03b303c40ecc3ef0311011e02381d9987e076660c8c3480930d8c024c17b0093198c024cf2f00930e94024c1b900930f3c024c5ff00930984024c63d00930f0c024c3b7009306b4024cf6700930dc4024c15300930dac0ba40478b76011e2e7804799c2011e3dd8047987e011e5028047808e01266228049965e01264ea80498cce0126128804981d6012621480498d1230d2023cc35008f0124023c013008f30fc023c689008f19bc023cc3b008f0f34023c5bb008f173c023cce1008f1724023cc29008f1eec023c04703b328140ecc1e703b3118c0ecc31303b30764184cbd306132f3c184c3f506130d6c184c59f06130c241a3cc33068f09041a3c77f185d0c2661f83098d120c2623583098c4e0c26210830984960c264ec842883b330fc0ecc68903b319bc0eccc3b03b30f340ecca0503b308d40eccae903b3150c0ecc04d03b330bc0ecc21103b318fc0ecc9d503b309040ecc30f03b330cc0ecc34d03b311ac21040498026012661f80498d1201263378049987601261e680498b7601262e7804999c201262e48049985201263dd8049808e01265028049812601260f38049862601260ec804998920126184804997a6012618780498422012622180498882012602483478efe30ba024c413009301241a3cc29068f01a41a3c33d068f0fe41a3c0f1068f00b41a3c021068f1dfc18e402d805a30a2184c23506132ba4184c449061330bc184c33d059b01a40c241d9987e076650281d9845e076616681d9885607665e981d98422150a023cc3f008f011c0eccc191869011e61f8047940a011e0ec80478a12011e0238309986a0c2662483098d120c261788309859a0c26619830997a60c26120830995d230ba0eccc3f03b328140eccc4503b32cbc0ecc9d503b3199c0ecc25103b303ac0ecc42903b31a2461a4047987e011e50280478a12011e65f8047986a011e62480478d12011e1788047845e011e0f380478cde011e166804789da011e61980478856011e189804797a6011e31f80478422011e11a804795d2011e0ec8047888e011e1848047985e011e023834780d20d1a2d3c13103090b3661f82cd971e0b3616684ec8223065c088d00d02230acc088d0230223070c088d01f0223158c088c3d702230f94088c639022342fc088c1bf022342ec088c1110b4f09fc2d345d5988a1756550865485670acc30441a98d0a06a21efc64707bd0fae32385d4867f191c19f42638c8e098a00fc685003f0acc00fc647003d03f630880fd8d0a03f615980fc81f31a1407c400b8566002a0d1c2b3034501d630880758d0a01d20cbc2b3032d0a36342828c83071a140c1c6110305041e30881078d0a041a1dac2b3076905d63088174801b00341f5c61107d50da63088369801a0da2331c6111e2d18f61598fd28c73191c82c400f801e3b2a038c0711d2d18c60078ecc8c43184478d46198c223c7a2ffc2b31fad15fe1598fda8ac7191c82d45458c8e417223cc0711d290fde61a83f79092187a1e2c34b0ac50ca62338329878a1082075c0b701d5004e1948c34802330a4008c01300210d1e0c28347826207ea194c329068f309461f432990d20ca661f83298d12189218ccde100050c3e215830f85f20c3e05b80ee825330a4094c2bb025304a401142618c8e09867fb82619fe609868088261a04e09861ed8261800209861ef8261867e098682d82618c72198a07ac61901eb273c6224057848a015e4368057909e015e61780578bfa015e619805780e6015e0c280578246015e09680578256015e0fd80579852015e02b80f58f1a03d607a826184c230c207acac501eb041407acad301eb03cc07acc2b01eb03d4187c1f518890b661b680e084c32b14130c10504c32b4c130c0f304c313f4130cc2b0277203c1304057909e015e619805790da015e6178057848a015e2fe805790d2015e0398057830a015e096805783f6015e12d80578292015e7b480579e4e015e5e58057a256) (ReplayFast.packedGroup 6 0xeac0d6c3b9035b0f3c0d6c5ff035b3fdc0d6c3d3035b3aa40d6cec3035b05ec0d6c663035b3cbc0d6c3a5035b0edc0d6c3c3035b18f40d6cff3035b09840d6d011035b044c0d6c3a3035b0dc40d6c175035b0dac0d6c361035b03e40d6c003035b37840d6cde3035b17cc0d6c5f509b1060e565818395c203ca0aec45f02bb33d4231414f986a053e3bf814f90da0572054c241015302a40a7c14f045904961db85ee820f0f9c083d0f5020f0f9c083d0f3020f0a74083cb09020f14bc083c125020f060c083c107035b06b411bc3c3046f18f411bcff3046f065c11bd00b046f401c11b409f987e027e622809f862a027e163809f813e141a18acc45062b03bc18ac2c70629103e12a8538873330a41ccc93d073325041ccc96b07330e642074131826207c2317cc01186913c60fd84f181e213c6252822a859b30bc166c12b0599133661784cd8802133661784cd847a133632084cd80e6133627884cd825a133608e81d8841f30bc107c23d041f3124107c069041f0c34107c32f041f03a4107c02f041f0294107c20f099901de7b48077801a01de007807786ce01de30c80779e6e01de1dd8077876a01de2558077866e01de0d4807780e201de75680779d8e01de1b280778c4201de7998077876201de0dd807787a201de2bf8077875601de1dc8077879e01de2ff80779fee01de1e980779d2201de75480779d8601de0bd80778cc601de7978077874a01de1db8077878601de31e80779fe601de8088077a01601de8148077800201de2e780778b4a01de03a807780ee165a312cc2f0c4b08f4312c12b0c4b07a4312cc2f0c4b01a4312c0e90c4b085418e44a9895222aa2e7c3db0b9f071c2e7c54b2045173661785cd8cee17362e485cd846a19822e4cc2f0b9309542e4c3130b93168416640fd863603f6200844680eb151403ac0fd00eb01d42e4d0090b9340942e4c1c30b9306c42e4c5630b9318e42e645bb986a16ee2cd85bb82be169e686845087eb30fc1fac5b907eb172c1fac35307eb26f427340679bc6019e1fa806780ce099229aca050a6b25cc2be43d7866e06a20e9c54f03a704042cb404787d6011e80f80478b5a011e1eb8047874e011e31c804783a6011e19d80478212011e89780478a36011a276d00707d5134e29a8426899b153421144b386a630a2105cc49041706d4105c20b089f153430743f78c2230f203bc077050d0f9613b845086b330a41accccd05f506fe10a80e0808f06fc023c04706b10f8600a8138867b0e9419ecec3067b182479741a193ea06820f2cc4903cb08bc0f2416b86b605aa185c6690c19080657484ae804b00941ef41e59892079618581e5889e07965c781e596b603ba04cc26501330264077416182c208020d3c069023d052e617814b8efe069a012c3d90ac5006e07c8360802730d4009c8690027004c00dcc3d0037172400dc5bb0037173c00dcce10037006c012c14b004b3124012cc45004b30d4012cc07004b0794012c377004b30a4012c3fb004b009419ecc3b067b2cbc2d441e5988a079661a81e5980e079659781e588b2079607781e5971e07965ea81e593ea30fa0a5c33d0297052c0f2cc3503cb006c0f2cc4503cb33840f2c5bb03cb2cbc0f2cc3f03cb27540f2c68903cb185c0f2c65503cb07941f0cb210965052e19e814b8036052e622814b8b76052e670814b8026052e61f814b8c2e052e189814b986a052e344814b93aa052e61e814b965e052e0a583e184a20f8619383e189660f8610883e18c1a0f8620083e1858630ba19ecc35067b006c19ecc45067b307c61f401b867a006e00d83e1986a0f8613b83e199c20f8643483e188c60f863448c3e867b30d419ecc19187d0bde5ea82f781d610a2161c64718690a6e4fa829a855b2e545ec429b971e2f620f7c0e103df03a40f7c5270cfd02665c78bd480d730d4035c68900d7303430a4025855a30f200dcc350037338400dc8690037006c012c313004b007461f40219bc2008604c8de2803b18ec61a401b87ca006e61a801b90d2006e2e4801b8026006e670801b8b9e006e2dd801b8126006e266801b8036007660b801d987e00763448624803730bc00dcc35003721a400dcc29003730f400dc06b0037100400dcc3f00370fdc00dc6890037306400dc2f70037118c00dcc49003711ac00dc50900370a5c00dcc3b0037157c00dc9d100370a6c00dc3c70037006c00ec445003b11b400ec24b07c1006e618801b985e006e200801b9852006e19e801b84e6006e0c5801b8042006e00d801d803a009601281ef83de0b0e161864c853730fc14dcc2f0537100414dc50905370a5c14dcc3b0537157c14dcc1905370a6c32f44cd986a133643484cd8efe13363138c3e87cb30d41f2c86907cb17241f2cc2907cb004c1f2cc3d07cb01ac1f2cce107cb30cc1f2cc3f07cb1a241f2cc1907cb079c1f2c31307cb0f94266cc2f099b0904266cc2f099b04ac15243e5986a0f9643483e5987e0f9634483e598320f963bf81e687c330fc1f0c21107c30c6c1f0c20107c3274461d430389da0c42123cc3f048f275432e4237a04a08de80f823787b208de1eb82378ac608de31c823787ca08de0df83e0823f30bc08fc11f046f052418e4113832e044e80681138566044e814811380020c42023d0bf0225004e61a80138b9e004e2dd8013846e))) (q (q (ReplayFast.packedGroup 6 0x1de79b80778c4201de1dd80779e6601de1da8077876201de0dd807787a201de2bf8077827e01de79f8077875601de1dc8077879e01de2ff80779fee01de1e980779bf201de001807781f201de1b080779d5601de761807782f601de33180779e5e01de1d28077876e01de1e180778c7a01de0178077985201de66680778b7201de2e5807785f601de2cb80778d0201de3e98077816a01de21d8077a03201de552807784c201de7ff8077a05e01de03b80a580e602963118ea0805f30bc017c23d005f3124017c625005f01a4017c12b005f0c34017c59f005f03a4017c31d005f00bc052c2fd014b0294107c221089d04fe622813f93aa04fe009813f812604fe3eb813f8faa04fe1cf813f8b3e04fe31283588273312409ccc2b027302f409ccc33027308f409cc5050273036409cd0b90273331409cd11b0273143c09cc28b02730cec09cd12b02730e9c09cc5ad0273311409cc9d5027330d409cc6890273203c09cc093027330c409ccf410273004409cc31302731dfc09ccc2f027314e409cc4290273009409cc139027f167c09fc2fd027f2f6409fc517027f0d6c09fc0b7027f029c09fc20f096504e67d081399ed204e600981399e4e04e60068139876604e61da81399daa04e66198139985e04e60a98139801e04e61b381398c3204e679b8139875e04e60dd813987a204e62bf81399c4e04e60578139895604e619b8139835204e60388139812604e60f981399d4204e675681399d8e04e61b281398c4204e67998139875604e61dc8139879e04e62ff81399fee04e61e9813984ea04e60d7813993aa04e661a81398d1204e611e8139901e04e63128139872204e66148139825a04e608e8139999a04e62dc81398b9604e6278813985f604e62cb8139808204e6119813980b604e605a81399d2204e680c81399d5204e6761813982f604e633181399e5e04e61d28139876e04e61e181398c7a00de1308037a06200de8178037899a0a42012cc35004b30ac012cc45004b2754012cc49004b143c012c23d004b0364012c57d004b0844012cc31004b1dfc012c1f3004b1e2c012c77b004b0c4c012ccc5004b1a24012c80f004b08d4012c5c9004b111c012cc29004b093c012cccd004b2efc012c2fb004b014c012c08108c500467d080119ed2004600980119e4e004600680119e8200461d98011876a0046619801198920046618801184ea00460d78011a172004688d80118516004619d8011a25600461d380118b5a0046622801193aa004661a80118d1200467138011815e00462558011866e00460d4801180e2004611e8011901e0046049801184be0046228801190da00460f98011985e004676a80119d4200460a980118a7200467568011801e00462be801188520046763801186ce00461b280118c32004631080119e6e00467998011875e00461d58011837600461dc801187a200461e780118afe00462ff80119fee00461e980118022009601280378b3e00de17e803797b200de28b803786b600de05b8037814e00de3078037827200de1a980378a9a00de6148037805e0c32012c86d004b30bc012c093004b004c012c1f3004b30cc012c275004b06bc012c9d5004b1a24012c23d004b1894012c391004b30a4012c12f004b0b2c012c12d004b0474012cccd004b16e4012c5cb004b0c04012c327004b13c4012c2fb004b1c24012c597004b30ec012cfff004b11dc012c2d7004b04fc012c3bd004b08cc012d00f004b3fc4012c2cf004b02d4012d00b004b19ac012d019004b40a4012c5cf004b408c012d02f004b122c0124011810a00460458011842200464368011985e0046618801183e6004661980119892004613a8011988a00464ea8011847a00464078011977e00462d4801185fa004628b8011819a004661d8011814e0046254801182d2004602e8011811200465b28011893e00464c180118306004609d801198520046312801180d200460958011861a0046017801181d2004618e8011802200de01b84238442108a06ccc2b01b3311406cc9d501b330d406cc68901b3143c06cc80f01b3004c06cc09301b32a8406cc78d01b30b5406cc43b01b3097c06cc45101b3167c06ccbc301b321b406ccc2f01b30b2c06cc39101b330c406cc7d301b3036423ecc3d08fb25cc2be40d982e60bea05ec0bd187d02fe2cf8390817b30ac05ec013017b30d405ec80f017b312405ec505017b311405ec84f017b0b0c05ecc2f017b095405ec50f017b024c05ec689017b275405ec61f017b185c05ec539017b118c05ecc31017b0c4c05ec78d017b1dec05ec78b017b222c05ec57d017b10a405ec1f3017b014c05ecbcf017b068405ec59f017b028405ec233017b0e4405ec2fb017b04ac1c640538422014e6188053988a014e4ea80538026014e617805384aa014e62480538126014e11a8053817e014e16680538c1a014e6148053864e014e2438053999a014e21d80538a16014e1c8805385f6014e0978053825a014e381805380a602f606c80bd8a4602f60b480bd96ca02f623e80bd893202f636b80bd817a141e1cc8af288bf1a2422fc5a704bd08de0c18bd8835b003c0d6c367035b18640d6cf37035b00340d6c3af035b06f40d6c3b5035b11e40d6c4ab035b0cdc0d6c1a9035b3a440d6ceaf035b3b1c0d6c365035b18840d6cf33035b) (ReplayFast.packedGroup 6 0x474074c30101d32a6c074c55701d313c4074cc3b01d33ffc074ce9101d30b5c074d00f01d33aa4074cff101d33b0c074d00b01d305ec074d02901d3198c074c00101d33cbc074c0e90621036661580d98b9603662dc80d9999a036600980d9985e036612a80d9988a036662480d9987e03664ea80d98b36036628780d98126036603480d98256036629d80d98a6e036629e80d985f6036604480d99862036634080d98fa603663e780d993ea03661cf80d98e12036621480d9977e036631180d9816a109a044c081011307cc044c39101131f54044c7090113124c044c59f0113022406cc51701b302c4254403b9f4200ee624803b8a1e00ee615803b986a00ee407803b805e00ee2dd803b9ed200ee009803b9e4e00ee006803b988a00ee05e803b8a0a00ee01b803b9daa00ee617803b986600ee0a9803b801e00ee1b3803b8c3200ee79b803b877600ee1da803b9c4e00ee057803b895600ee19b803b835200ee038803b8b3600ee228803b87ca00ee0af803b84aa00ee88d803b851600ee19d803ba25600ee1d3803b8b5a00ee61f803b93aa00ee85c803b812600ee614803b80d200ee08f803b825600ee18e803b84b600ee06c803b986200ee79f803b865600ee196803b912600ee448803b875e00ee748803b837600ee757803b87a200ee763803b8afe00ee1b2803b8c4200ee799803b875600ee1dc803b879e00ee2ff803b9fee00ee1e9803b824a00ee6fc803b80ee00ee2df803b85f600ee552803b8bd600ee3e9803b987600ee7ff803b84ca00ee1cf803ba01e00ee214803b8b3e00ee050803b83d200ee2cb803b849600ee340803b836a00ee10b803b8b4a00ee002803b8c1e00ee750803b833e00ee01d8129825204e60ec8139804604e623a84ca824b004c092cf27024b0034092c00f024b0d9c092c619024b3cdc092c3bb024b0ed4092c3af024b06ec092c3d1024b15fc092c4ab024b0cdc092c1a9024b01c4092ce91024b3abc092cec7024b0d94092c621024b3ccc092c3ab024b0ee4092c3cf024b17fc092cff7024b0f4c092cc29024b024c092c55f024b156c092c551024b160c092cdf9024b30ec092cfff024b30f4092d02f024b000c092c03d024b403c092c4d9024b03e4092c023024b0d84092c2bb024b3aac092c0f1024b3b0c092c2d7024b05ec092cff1024b198c092d00b024b3cbc092c3eb01d30e9409240d99856036600980d9988a036662480d9806e036661780d99852036609580d980d203667d080d99ed2036679380d9801a036676a80d9986603660a980d9801e03661b380d98c32036679b80d9877603661da80d980e2036612a80d9987e03664ea80d9a17203662cd80d98a1e036661a80d9901e036604980d9835e03660f980d98722036675080d98b3e036675680d98b52036606680d98a2e036676380d9987603667ff80d98fae03661b280d9805a036633b80d99e82036631080d98afa036621480d9875e036679980d98116036604280d9814e03660dd80d98756036625480d982d203661e880d98772036602f80d9811203665b280d98afe03661e780d99d12036624e80d9890203662ff80d99d2203660b280d99fee036675480d99fca036680780d99d8603667f880d982f6036680580d98cc6036681480d99e5e036600080d9874a03661db80d98786036631e80d99fda036680380d98622036685380d989c603661c280d9871203661f080d985de036616d80d98b7e074a05ec02f017b312405ec50f017b30ac05ecc35017b203c05ec78d017b057c05ec245017b036461f4077882210ea017cc49005f1424017c02f187d00de61a8037901e00de43682c2805f446c017cc49005f143c017c28b005f0cec017c0bd005f30cc017c505005f44ac017c3a7005f389c017c0af005f12ac017c337005f06a4017c071005f30ac017c013005f08f4017cf69005f3114017cc35005f203c017cfa1005f3c9c017c00d005f024c017c689005f2754017c0d9005f16b4017ccc5005f42e4017c139005f0cac017c32d005f3a44017ceaf005f18c4017c077005f0c4c017c77f005f1dec017c78b005f30bc017ced5005f054c017c539005f0d9c017cec7005f15f4017c429005f1864017c365005f022c017cf37005f1884017c3bb005f3ccc017c3b5005f0ec4017c1bb005f0f44017c57f005f00bc01bcc29006f333401bc5b9006f172c01bc597006f029401bc1ab006f03e401bc361006f3aac01bcdf9006f1a0401bcec3006f0a3401bc0b5006f05ec01bc175006f406401bc663006f3cc401bc35f006f0eb401bc1b9006f0edc01bc3cf006f0f0c01bc5ff006f18f401bcff7006f0f4c01b40a59852029614380a582de029629280a58a52029662680a58c6a02965108352805f30bc017c23d005f01a4017c02f014b151c19740779c4e01de05e8077986601de0578077895601de19b8077835201de0388077827201de19580779d2201de75780778c6201de6158077865a01de6248077802601de11e80778a0a01de06c8077a17201de88d80778a1e01de1458077867601de8958077874e01de2d68077988a01de4ea8077986a01de34480779ed201de40780779f4201de7938077801a01de049807784be01de1f2807788a201de4368077985e01de76a807782a601de29c807786ce01de7638077885201de30c807786ca)) (q (ReplayFast.packedGroup 6 0x9628b8025940a00961f4802581d600960128bd880cf16e4033cc3f00cf172c033c59700cf3334033cfa100cf3da4033c00d00cf30cc033c15300cf003c033c36700cf1864033cf3700cf0eec033c3b500cf3d04033c3af00cf06ec033c3d100cf15fc033c4ab00cf0cdc033c1a900cf01c4033cead00cf3b1c033c36500cf1884033cf3300cf0eac033c3b900cf0f3c033c5ff00cf3fdc033c3d300cf30c4033c1af00cf09d4033d0b900cf166c033cc3500cf203c033c12b00cf04b4033c11d00cf13c4033c04100cf016c033cdf900cf0bec033ce9100cf3aa4033cec300cf05ec033c66300cf3cbc033c3a500cf0edc033c3c300cf18f4033cff300cf4044033c11300cf0e8c033c37100cf05d4033c36b00cf0d84033c0f900cf000c033c28f00cf3784033c06701070a1c041c16f010717a4041c429010714a4041402d986600b6624802d84ea00b6189802d985600b6009802d985e00b612a802d988a00b661f802d93aa00b6282802d8b3600b6287802d901e00b6049802d985200b6034802d8b9200b6095802d865e00b6152802d846a00b61fc802d872200b60fd802d987a00b62cf802d88ee00b6502802d8cde00b61f4802d8caa00b628b802d97b200b661d802d814e00b637b802d86b600b605b802d805a03662df80d98c1e03661f080d981de0366080854c80a70c4c029cc2b00a7004c029cc4500a73124029c50500a700dc029cc2f00a70954029cc3f00a72754029c59b00a7143c029cc3500a7203c029c09300a7213c029c61f00a7118c029cc3100a70184029cc2900a716e4029c5cb00a7014c06cc39101b3190406cc59f01b330f406cc51701b3281417b40539856014e04980538026014e62480538a0a014e61f8053909e014e618805380c2014e6148053999a014e44580538f16014e3bd80538626014e622805393aa014e6178053998a014e2cd80538a1e014e40780538246014e17d805380a6036605580d9816203661f480d9887603660448c3c80a73114029cc3f00a72754029cccd00a7171c029c5b900a70d4c029c26500a7014c0d04089864e0226552808981fa30ea030c31300c330bc030c25500c301a4030c5c900c304ac030c2a500c308d4030c39100c330f4030c59f0c2100ee615803b802600ee622803b989200ee05e803b8a0a00ee01b803b985e00ee12a803ba23600ee287803b851600ee19d803ba25600ee1d3803b8b5a00ee61f803b93aa00ee76a803ba17200ee017803b8b3600ee713803b986a00ee407803b9f4200ee793803b801a00ee2dd803b82be00ee1f2803b88a200ee619803b9ed200ee057803b82a600ee255803b801e00ee19b803b86ce00ee0d4803b8c3200ee038803b9e6e00ee1dd803b876a00ee01d8061999a01862dc80618b9601862cb806181b2018602e80619862018679f8061865601861968061912201861d780619d2201860dd80619d5e01861e880619d8e01862bf806186ca018631080619e6601861d58061877201861e780618bfe01867fb806187a601860308089811203a60cf80e98c8203a661e80e9a05e03a650280e98cde03a61f480e98afa03a67ff80e9811603a64ba80e9814a03a60d580e981f203a61b080e99d5603a676180e982f603a633180e99e5e03a61d280e9876e03a61e180e98c7a03a6131868081133e84044cf2701130034044c00f01130d9c044c61901133cdc044c3bb01130ed4044c3af011306ec044c3d1011315fc044c4ab01130cdc044c1a9011301c4044c32b01133a44044ceaf01133b1c044c36501131884044cf3301130eac044c3b901130f3c044c5ff01133fdc044c3d301130cb4044cea101133aa4044cec3011305ec044c66301133cbc044c3a501130edc044c3c3011318f4044cff301134044044c11301130e8c044c371011305d4044c36b01130d84044c0f9011337e400140619f4201860068061801e01861b380618c32018679b8061877601861da8061875e01860dd806187a201862bf80619fee01861e98061986a01864078061825e01861658061825a01860918061823a018638480618602018654d80619d4201861118061987601867ff80619d5201860048061a01e0186761806181e201860bd806185ae018633180619fe201867978061a01601861d28061a05201861db8061800201861e1830280bb333402ecc3500bb203c02ec59b00bb114402ecc4500bb30fc02ec9d500bb0174030c7d505f50176049805d988a017601b805d985e01760f9805d8b72017661f805d8b9601762cb805d999a017661a805d901e01762cd805d88a20176624805da2360176145805d86760176895805d874e01762d6805d93aa017676a805da1720176793805d9e820176074805d872201762cf805d8b8e017617d805d8b52017632a805d819a017628b805d84220176040805d81120176058805d82d20176351805d86a60176132805d895201765b2805d8436017602e806180c2047e24f811f972a047e11b898281d33e84074cf6901d30034074cc3301d3054c074c00f01d30d9c074c61901d33cdc074c3bb01d30ed4074c07101d33a84074cead01d33b1c074c36501d31884074cf3301d30ec4074c1bb01d30f44074c57f01d30eac074c3b901d30f3c074c5ff01d33fdc074c3d301d306bc074cc3501d3203c074c12f01d30b2c074c12d01d3) (ReplayFast.packedGroup 6 0xbb405ecaa5017b02b405ec2af1875029661780a5988a029661f80a593aa029634480a58b9202962d080a5846a029620080a58722029661e80a58b3e029650280a587d2029611c80a597ba2f62044c013011330d4044c80f011330fc044c68901130bc4044cc33011308f4044cc4501132754044c0930113097c044c45101132254044cc310113020c044cc29011316e4044c5cb0113139c044c9f501132f0c18a4083988a020e61f808393aa020e09580838722020e2cf80838b52020e11c80839876020e5f180838cee10a2029cc2b00a73114029cc3f00a72754029cc3500a71a24029c02500a718bc029c80f00a71314029c03b00a71dfc029c5c900a730a4029c5b900a7172c029c4e700a72f14029c45904c900ee622803b987e00ee4ea803b986a00ee344803b901e00ee12f803b88a200ee5e6803b978e00ee214803b97c608e2017c4ab005f0cdc017c1a9005f3a44017c11b005f3a1c017c0f9005f07ac18c40259856009661a8025901e009600980258126009662480258a1e0096012802f8cb600be327802f8cb200be2e0802f8b8a00be2db802f84de00be614802f8efe00be2e4802f8b4200be617802f846a00be661802f8a1200be12a802f97a600be5e7802f988a00be61f802f8b3e00be4ea802f80c200be0f4802f8bba00be618802f824e00be05b802f81d600be192802f885e00be371843a804b3124012c509004900b629a8c3e804b00bc012c59b004b389c012cc49004b143c012c28b004b0cec012cc2b004b30d4012c80f004b3e84012c013004b3c9c012c00d004b3114012d11b004b02f4012c505004b3314012d12b004b00dc012cc3f004b42e4012c3a7004b30bc012ced5004b2754012c5ad004b0954012c03b004b0c4c012c77b004b1e2c012c053004b30cc012cf69004b02bc012c153004b12ac012c00f004b0cdc012c367004b06a4012c619004b01c4012cf37004b0eec012c3b5004b0094016c32b005b0cb4016ce91005b3abc016cec7005b0d94016c621005b3ccc016c3b1005b06ec016c3d1005b15fc016c02d01073334041c5b90107172c041c01f01073cfc041c3ab01070ee4041c3cf010717fc041cff701070f4c041c08301131904044cc3d011340bc044c66f01130fa4044cfff011337e4044c6810113000c044c263011303e4044c63d01130d84044c3c301133aac044c33d076d020e7d080838026020e7938083801a020e76a8083985e020e0a98083801e020e1b380838c32020e79b80838776020e1da8083815e020e2558083866e020e0d4808380e2020e19580839d22020e75780839d8e020e1b280838c42020e79980838762020e0dd808387a2020e2bf80838756020e1dc8083879e020e2ff80839fee020e1e980838b72020e61f80838b96020e2cb8083865a020e2d68083a172020e09180839d42020e75480839d86020e0bd80838cc6020e7978083874a020e1db80838786020e31e80839fe6020e80880838226020e1d1808386e2020e0ba808386d6020e1b0808381f2020e6fc8002803f333400fc013003f095400fcc45003f30fc00fc9d5003f166c00fcc35003f203c00fc093003f007c041c3910107167c041c2fb01071f7c28b401f8026007e619801f83e6007e750801f835e007e13a801f8b72007e61f801f8b96007e2cb801f999a007e196801f8656007e0a9801f815e007e7b4801f84aa007e622801f93aa007e85c801f8b36007e61a801f901e007e7d0801f9e4e007e097801f8256007e096801f823a007e278801f9bf2007e2e3801f85f6007e340801f8c66007e4fa801f954a007e044801f8852007e61d801f9ffe007e817801f8116007e16b801f814a007a016cfa1005b00bc016c0bd005b00ec016c053005b3da4016cc2b005b004c016cf27005b3114016cc49005b1414016c037005b3b54016cc2f005b30cc016c153005b003c016c367005b1864016cf37005b389c016c0af005b12ac016c337005b06a4016c071005b0094016c32b005b3a44016ceaf005b3b1c016c365005b1884016cf33005b0ec4016c1bb005b0f44016c57f005b0cb4016c00d005b0eec016c3b5005b30d4016c78b005b1dec016c313005b0954016d11b005b143c016c28b005b0cec016d12b005b0e9c016c5ad005b30fc016c9d5005b42e4016c59b005b203c016cc29005b00b4041c06901071724041c12b01070cbc041cf3f01070a94041c3f9010707ec041cdf901070eac041cc3d010740bc041c00301070ee4041ca05010719bc041c3e9010703e4041c3cf010715f4041cc3b01073ffc041c08b01070d84041c5ff01070b5c041c48101073aac041cff701073fc4041cec30107403c041d00b010705ec041c3dd010740a4041c66301073cbc041c3a501070edc041c3c3010718f4041cfed0107401c041c31101070fac041d0a701070fb4041ca3501070e2c041cc4d0107179417d4025805e009605e8025807600960298025986600960578025986a00963c580258ef600961898025985600960098025988a009662480258a0a009601b8025985e009612a8025a236009628780258516009619d8025a25600961d380258b5a009661f802593aa009676a80258b36009671380259e4e00960498025986200960f980259d42009601680258b7200962e5802580ce00961c880258c8200962cf8025987a))))) (q (q (q (ReplayFast.packedGroup 6 0x12e7fb804b867e012e807804b8c7a012e813804b8786012e1ed804b876e012e1ef804b874a012e2b1804b9e5e012e1ec804b8cc6012e811804b82f6012e805804b9d86012e7f8804b9d52012e16b804b9d42012e0a1804a845730d4115c8110457001c115c27d187d088661a8221902208862cf822181d208860038221843a088661482218aaa088613e8c3e843b095410ec12b043b02441c8420f846a0612094cc49025330d4094c811025303f4094c00702531234094c129041f30c4107c895041f30fc107c689041f09f4107c9d5041f1144107c6f70ae104a661a8129902204a62cf812981d204a612a8129800e04a661f81298d1204a613e812993aa04a62aa8129825207be61481ef82560e420f5cc4903d7176c0f5c32503d708bc10e41e58b3617b20e9cc3f03a7275401641b9824e07a20d5c1bb035706b40d3c3d10afd068605284dc82df14b461441618662058667282de82731a2409cc7f70271057e04a8338827f0c8c1144139912a2332094c81507e103de6f080f79bc603de2f184bc81b330bc06cc46101b303dc06c40e9985e03a661a80e98efe03a2000c3dd00030004094c54b204d047e61f811f8bd6047e2ed811f864a047e132811f97a6047e05b8428820314ac080c0ef02033784080c5f71bc503f628780fd8c5e3122074cc2b01d330d4074cc2f01d330fc074c86d0c4d03661d0822a814b179c2604053836e14fa012cc45004b270c2c940079856001e00980079e4e001e00680078126001e61a80079f42001e4078007804a001e31780078516001e05280079c4e001e029800781b2001e18980078f1a001e3bf8007a1fa001e61780079daa001e28880078a12001e12a8007a256001e1f18007987e001e85c80078a36001e344800785e2001e61980079ed2001e057800782a6001e2558007801e001e19b800786ce001e0d480078c32001e03880079e6e001e1dd8007876a001e07480079862001e79f80078656001e1968007912a001e1d780079d22001e0dd80079d5e001e1e880079d8e001e2bf800786ca001e31080079e66001e1d580078772001e1e780078bfe001e7fb800787a6001e07e80078c82001e61e8007a05e001e3378007940a001e7ff80078202001e61480078b72001e2e5800787ea001e0f28007848e001e2738007897e001e88e80078c06001e1d380079bf2001e001800781f2001e1b080079d56001e761800782f6001e33180079e5e001e1d28007876e001e1e180078c7a001e19f800787ce001e8798007885a001e20b80079612001e0fe8007800e047e22a811f8446047e0f4811f824e10da080cfa102030094080c62f020330ac080cc350203203c080c0a50203014c080c0d902031e34080c511020330fc080c68902030bc4080cf690203004c080cf2702030034080c77f02033b54080cc2f020330cc080c1530203003c080c36702031864080cf3702030eec080c3b5020303a4080cf3f02030ebc080c1bb02030f44080c57f0203389c080c0af020312ac080c337020306a4080c071020330c4080c32b02033a44080ceaf02033b1c080c36502031884080cf3302030eac080c3b902030f3c080c5ff02033fdc080c3d302030c4c080c255020343f4080c0fd02031904080d02f020330f4080c66f02033ffc080d00f02030f74080cc3b02030a2c080c50902030f8c080d12b02031724080c48d0203069c080c06902030fe4080d11d0203136c080c1d902030e9c080c2d702030f9c080cff10203402c080d02902030aac080d00702033fb4080c63d02030f0c080c3b702030e94080cf2f0203198c080c17b02033b0c080cea90203080c75040fd9e4e03f600680fd82a603f600780fd86ce03f630c80fd9e6e03f61dd80fd876a03f61d780fd837603f61e880fd8afe03f625580fd866e03f60d480fd80e203f674880fd9d5e03f676380fd86ca03f631080fd9e6603f61d580fd877203f61e780fd8bfe03f67fb80fd87a603f619680fd987e03f628d80fda17203f631780fd851603f628480fd87c603f628880fda25603f609180fd825a03f608e80fd9d4203f626d80fd9d5203f676180fd82f603f633180fd9e5e03f61d280fd876e03f61e180fd8c7a03f67f980fda02203f624680fda23a03f61d380fd87ce03f608980fd874603f61b880fd82ea03f61b580fd86c203f607c80fd9bf2000a074c0a501d307d402940d9804a036631780d99856036661a80d9901e036606c80e9986203a644a80e988a203a63448c3e81b3029406cc1f500a5029601280a58c5e029661580a5986a029640780a58026029604980a58cb6029632780a58cb202962e080a584de029630a80a5985202963bf80a5986202962e480a58b42029661780a5846a029666180a584aa029605f8bce814310d4050c42d0309014e6228053804a014e31780539856014e61a8053901e014e00980538126014e61f80538d12014e4ea805385e2014e6198053847a014e02980a1806e028661780a18112028605e80a1985202862e480a1814a028620080a19862028661e80a18b2202865a680a1912a028650280a18142036603c84e6817b08f405ecc45017b30fc05ec9d5017b024c05ec5b9017b172c05ec161017b139c05ec247017b084405ec527017b099405ecc3d017b040c05ecb4b017b01cc05ec401017b10ec05ec1ef017b) (q (ReplayFast.packedGroup 6 0x8e4ea8c3e804330fc010c1f5004303f4010c47b00430054010c1f3004316a4010cfff004330ec010cea100433114010cdf900433e84010cc3500433c9c010c00d004303a4010c2550043001c010c2fd00431954010c12300432754010c27d0043145c010c40500431bdc010c55500431b9c010c7df0043185c010c451004330a4010ce8900433d04010cd0d004304ac010c06900430874010c03d004311e4010cc3300433da4010c02300430afc010cead004302bc010c15300430ecc010c03100430aec010c021010718c4041cec701070ed4041c6830107000c041c181010706a4041c61901073a44041cf3701073aa4041c3af0107129c041cec3010706ec041c62101070f44041cf33010715fc041c3ab01071204041c3b901070f3c041c5ff01073fdc041d00f01070004041c14d010700dc041c1590107045c041ced501070c74041c1c50107389c041c17b010707ec041c521010703e4041c66301070b5c041c36101073cbc041cff101070dac041c3a50107402c041c17501070edc041d0290107173c041c37101070f0c041c54501070e8c041c63d0107068c041c1970107401c041d025010706c4041c1c3010718e4041c56301070424041c281010744ac041d11b010703f4041c28b010742e4041c51f0107020c0b3d0bf02cf0cec0b3c2850ce1053661a814d81fa053623d814d8dee05361f2814d83ea053600a814d8a2e0536074814d84aa05360a68580826b30a409ac6b7026b2b8409ac13502cf0a6c1a44163897e0682028cc3f00a327540284049a05e012209dc6c30275056e4e68248829b03a40a6c0fd029b1bdc0a6c173029b11440a6c6451879050e33d839280a330a4028c61d00a304d4028c3e900a301440a1ca31028728b40a1c4b500f904a64ea85ec82473114091c8150ba9034661580d182c2034620580d193920c92063c255018f031c068c1f901a32b64068c4fd01a304bc068cc3d01a305cc29f40c590e2031607e80c58cf6118a00ac015018b3114062c0c501a3142462440c5986a031606280d19856034633d80d190e2034600a80d1988a034607e80d183ea034630a8c30818b30ac062c015018b3114062c0c501a3142462440cb82c2032e3e78708818b30fc062cfa1018b30d4062c80f018b389c062c015018b4474062cc45018b03a4062c255018b3c9c062c0fd018b0a2c062c689018b146c062c123018b44ac062c2f1018b30cc062cf69018b02bc062c153018b12ac062c00f018b0cdc062c1a9018b01c4062c129018b0c4c062c77f018b1e34062c77b018b1e2c062ced5018b43f4062c367018b1424062c619018b0f8c062d0b9018b3cdc062c3a7018b0344062cc29018b0314065c12f0197032c0a1c6db02871bc40a1c6a3028719040a1ce8902873a840a1c29d028730f40a1d02f02873a440a1cead02870f9c0a1cea902873b1c0a1c4a7028718840a1cf3302870ec40a1c1bb02870f440a1c57f028707d40a1cdf9028730c40a1cf3f0359034679380d1801e034676a80d186ce034630c80d19e6e034600a80d1988a034685c80d18b3e034607480d184aa034609580d180d2034610e80d18142034632080d18406034661880d19e7e034687980d1987a034681780d19bf2034675080d1865603461d780d183560f9a062c015018b3114062c129018b1e34062c509018b203c062c59f018b03f4062c007018b30a4062c555018b050c062c9c9018b2744062c203018b07d4062c161018b30c4062c06b018b2254062c5db018b2ebc062c1eb018b08bc062c0d1018b1f64062c703018b03140a6c167029b11cc0a6c4a11689050e61481438aaa050e40781438d12050e003840a825303f4094c80f02531a24094c01502533114094c45102532254094c1f51861048e00a81238a22311200ac0151855011e811804787b2011e2b18047a04e011e1ed80478a8a011e13f8047a1fa011a08bc87104d9037662480dd969a037606e84d48097049c025c30506b9009e097802782461c0a00acc35002b204400ac59f002b03a400ac255002b03f400acdf9002b04a400ac221002b30c400acf3f002b08ac00ac173002b155400ac55f002b30f400acc29002b30ec00ac12b002b123400ac069002b024400ac03d002b056c00ac1e9002b008c00ac015004f009c025c2b900972cac025c04b022f0c4c08bc77f022f1be408bc6f7022f063c08bc207022f082408bcc3f022f045c0a1c689028727540a1c16302870fa40a1c5710287120c0a1c2170415012e2aa804b9852012e2af804b9876012e074804b8256012e034804b8122012e01e804b8046012e15d804b829a012e0ad804b804e012e1ce804b802a012e15c804b8a9e012e12a804b891a012e88d804b9ffe012e0b9804ba05e012e61e804b8ab6012e2a8804b865a012e7d0804b9022012e793804b81fa012e145804b8a0a012e895804b806e012e61f804ba172012e0e9804b8d12012e87e804b88a2012e007804b9daa012e1b3804b8c32012e79b804b801a012e1d7804b837a012e1da804b8656012e23c804b910e012e44a804b9126012e448804b9866012e7b4804b8676012e26c804b8d06012e0dd804b874e012e0d4804b87a2012e1f3804b9d22012e2bf804b9d5e012e240804b9d8e012e245804b86ca012e310804b9e66012e1d5804b8772012e1e7804b8bfe) (ReplayFast.packedGroup 6 0x29e00380a79e4e029e00680a79f42029e08b80a78b76029e22880a7806e029e71380a79866029e7b480a79daa029e05780a782a6029e1d980a7801e029e25580a7805e029e1da80a79e6e029e1eb80a780e2029e75480a7875e029e76380a79d86029e0dd80a782c2029e30480a7834e029e79980a79e5e029e24080a78756029e1d280a78772029e1db80a78d0e029e1a380a681870c9c061c59b0187030c06ac0d502cb08b40b2c16d02cb05c41f940a7987a029e50280a78b36029e053816597c610a2053c59b014f0724023cc49008f44ac023c33b008f0e9c023c5ad008f3ffc023cff3008f402c023cff7008f403c023c277008f30f4023ca05008f40bc023d0b9008f0fa4023c57d008f029c023c08b008f0214023c263008f05a4023c4a9008f2d94023cb61008f017c023c49d008f1194023c165008f3f94023cfed008f401c023c04702d740640b5c3a902d724cc0b5c16b17b105be318817a801f003c0b741818c6205ba038c0711d5d046e23c8eac81f303e408d410b821618f20bfc1c70a89043e087857e821b04342ff417b830218620b7c3670c31059e0bf862082c30d94310415f833a06a20aec9c9057d032e0658c2a82b713c46194159861230ba0aac1d9185d053e284834c829b095c2c04143828630d2094c1291855045e08b8c348273303409c402d982e00b209ac329188904c65fe8408822b166c274410982ba30d2083c5cb02b503a60b08c2a81bf0dcc0af40c587f204c2054c0a91865028613b86428107037c6164075942618aa003c0071855008e62480239862008e44a8023988a008e40880238a2a008e011845080af3aec02bc1551d7100c64e3809880472d34011c811004704dc011c2e30047087c011c6e30861008614d802197b2008608a82c6802b01cc00ac4010aa500067b48001801e00061b380018c32000679b80019866000605780018956000619b80018352000603880019d22000675780019d8e00061b280018c4200067998001876200060dd800187a200062bf80019d520006761800182f6000633180019e5e00061d68001877200061e780018bfe00067fb8001a01e00061d28001876e00061e180018c7a00067f98001a016000681480018b9e00060068001877600061da80018902000600080158b4a005603a801582de165a003c0fd000f30d4003c021000f30c4003c7f7000f001c00acc33002b213c00ac61f187d001e61a80078042001e61880078046001e44a800781d2001e0a98007815e001e3fb8007802a001e07e80078516001e0038031829e00c60188057988a015e88e80578a22015e2848057987e015e895805787c6015e344805780d6015e1d3805788a2015e18980578106015e05080578212015e06280578802015e02b810785360342062cc3f018b30d4062c021018b30c4062c895018b1fdc062c0fd018b1a24062c451018b1e34062d0fd018b1e2c062c77b018b0bc4062cf69018b0314083ce27020f053c083ced5020f3cfc083cfa1020f0054083cf27020f001c083c161020f30fc083cc3d020f2814083d02f020f2744083cfff020f2724083c9bd020f42e4083c5df020f0c94083c1eb020f041c09ac29b026b0dec09acb59026b3a8409ac183026b1bc41cc4109986a04260108109986204263fb8109987e04263448109800e102a083c00f020f0d9c083c619020f3cdc083c3af020f06ec083c3d1020f15fc083c32b020f11e4083c4ab020f0cdc083c1a9020f3a44083ceaf020f3b1c083c365020f1884083cf33020f0eac083c3b9020f0f3c083c5ff020f3fdc083cea9020f3b0c083c17b020f198c083cf2f020f0e94083c3b7020f0f0c083c63d020f3fcc083d011020f402c083d029020f173c083c545020f146c083c32d020f37e4083c0d1020f0584083c1ad020f12fc083c135020d028661a80a18042028661880a18046028644a80a18fee028607e80a1987e028634480a188a2028618980a18a22028600a80a181d2028612a80a1800e028616680a1846a028614d80d081073e84041cf27010703a4041c1530107003c041c0fd010730d4041c021010730c4041c02301072254041c7f70107053c041ced501070d9c041c61901073cdc041c00d01073cfc041c3af010706f4041c3b5010700c4041cc45010730fc041c68901070bc4041cf69010706ec041c3d1010715fc041c32b010711e4041c0af010712ac041c0c50107389c041c337010706a4041ce9101073abc041cec701070d94041c62101073ccc041c3ab01070ee4041c3cf010717fc041cff701070f4c041c45101071e34041d0fd01070a2c041c50901070f8c041d11d01071444041d12b01070e9c041c51b010742e4041c32d01070954041c55501071be4041c55f010730a4041cea101073ffc041c12b010701a4041d00f01070284041d0f301070f9c041cdf90b4900c6246803181fa00c60108031986200c60118031802a00c62c88c3e80473124011c509004730d4011c021004730c4011c7f700470054011cc3f00473114011c6550047001c011c02300631bdc13e40239892008e2848023988a008e61f802393aa008e07e8023986a008e34480238042008e61880238fee008e00a8023873e008e003802388a2008e3e98404804330d4010c02100471a2461f402183ea008623d8021988a0086010802387e2))) (q (q (ReplayFast.packedGroup 6 0x2a6108857c814f011c053c00f014f30c4053cc2b0143001c050c77f014330bc050cc3301430954050c53901433114050ccf501431a24050c9d501430284053c21d014f0e44053cc29014f133c053c555014f09f4053c5bf014f172c053c0bd014f0474053c12d014f30cc053c1af014f3124053c275014f056c053c273014f11dc053c46d014f092c21440a1988a02864ea80a18d1202863bf80a1985e028667a80a1862602862cf80a1890e028607a80a18caa028617e80a184a2028661d80a18cf2028661e80a1809a028611a80a187f202865ec80a186b6028605080a797ba0fa2050cc3301433124050c27505c1011e0078047808e028661580a18efe028661880a1909e028603080a1985202862cd80a1988a028661780a184aa028667a80a18626028600380a193aa02862aa80a180ce02861c880a1825a028605080a783ca029e2df80a78b8e029e2e580a78422029e12380a780be30f2050cc2f01430474050c12d01431554050cc4501432754050c0a1014f166c053c255014f30c4053c007014f0274053cc3d014f017c053c211013f139413e409d98920276139809d8522027604e809f8af2027e1ad809f87de027e0fb809f88ee03c204ec291013b12bc044c2350af1019e622806793aa019e3bf8067985e019e67a80678626019e2cf8067890e019e07a80678caa019e28680679876019e33c80678422019e61e8067940a15f2023cc33008f02bc023cc31008f166c023d11b008f3114023c00f008f1dfc023cc2f008f0954023ced5008f33d4023c78b008f1dec023c007008f3c9c023cc2b008f2754023c017008f0874023c391008f30a4023c555008f133c023c27d008f389c023c0bd008d017e617805f80e6017e200801880bb0f0422140479d42011e89580478392011e62480478676011e1d3804780ce16b200bcc45002f30ac00bc9d5002f166c00bc77f002f30bc00bc255002f33d400bc313002f167c00bc1db002f195400bc2fd002f190400bc6f7002f1bbc00bcc3d002f09f400bc5bf002f281400bc017008f011c02ec06d00bb01a402ec07d07d1011e617804784aa011e3208047987a011e50280478b36011e0c28047846a011e14d8047813e2f6200bcc33002f06bc00bcc2f002f095400bc007002f312400bc275002f005c023c0d70185005e61780178ad2005e0c28017846a005e1fc80178c0a2f62007cc31001f003c00bc093002f024400bcc2b002f30a400bc80f002f155400bc27d002f07d46224011985e00460fd831c801f003c008cc2f002321b4008c25f1855003e618800f83ea003e0078011802e004600880479856011e427825e802330c4008c59f00230874008cc2900230954008c39100230474008c12d00233114008c53900232044008cc2b00231a24008c9d500231554008c117002317b4008c57500233124008c2730021003e00b800f988a003e0078047808e0176427805d8c2e30aa023cc2b008f30cc023c073008f0954023c539008f3114023c811008f30c4023c689008f2754023c173008f0334023c251008f045c023c451008f038c023c277008f10a4023c103008f0214023cbe3008f05a4023c4a9008f2d9c023c05f008f16fc023c2fb008f128c023c09d0bf1003e615800f801e011e427825e801f0954007cc31001f37e4007cc45001f2044007c9d5001f0944007c689001f005c007c539001f3d04007cea1001f3c9c007cc33001f3da4007c0af001f054c007cfa1001f045c007c451001f00dc007ce27001f3b54007c02f001f3aa4007cec3001f1824007cf2f001f0e94007c3b7001f0d1c007c00f008f2f8c214400f9862003e619800f9f42003e7b4800f9e82003e793800f988a003e01b800f9daa003e0a9800f815e003e255800f9022003e08b800f9c4e003e1eb800f9bf2003e017800f80e2003e763800f82c2003e799800f8756003e1dc800f8d0e003e07a800f9ffe003e006800f8766003e1da800f801e011e79b8047875e011e0dd8047834e011e24080478d12011e228804793aa011e1288047819a011e88d8047800e011e02381c8802f166c00bcc45002f204400bc255002f30c400bc007002f30ac00bc9d5002f017400bc401002f05cc00bc5ed002f16fc00bc2fb002f005c044c59f01132cb4044c391011304bc044c12d01130b2c044c11d01130c04044c32701132db4044cc3b01131594044c31b01130454044c44b01132ebc044c27301130464044c3171891005e2008017988a005e4ea80178b36005e40880179862005e00380178b52005e32a8017819a005e12880179876005e19380178cf2005e18d80178332005e0d280178896005e2dd801788a2005e619801784ee005e0d780178152005e04480178102005e05880179862005e62480178952005e0b480178832005e02f801796ce005e00b80a7894617e202ecc4500bb30ac02ec9d500bb166c02ec81100bb30c402ecc3d00bb029c02ec59f00bb087402ecc2900bb155402ec4cf00bb17b402ec5bf00bb389c02ec5bb00bb311402ec81100bb095402ec59f00bb087402ecc2900bb2cb402ec9d500bb166c02ecc3300bb02bc02ec4ab00bb0f5c02ec45100bb09dc02ec65d00b9029e61580a7988a029e40880a78b52029e7ff80a793aa029e12880a7819a029e6fc80a78b36029e88d80a79e82029e61880a79d42) (ReplayFast.packedGroup 6 0x29c064c0110193032411640d7988a035e06b80e393aa30aa06ccf6901b330cc06cc0af01b312ac06cc3d701b33a4406ccea901b33b0c06cc60901b33cbc06cc3a501b30edc06cc34701b3046c06ccec701b305bc06ccf3701b30ebc06cc1bb01b3069c06cc00d01b30ecc06cc00b01b3059c06ccf3301b30eac06cc3b901b31a1c06ccff701b30f4c06cc21101b310ac06cd0b901b3098c06cc1010001035e07a80d79876035e00780d78fea035e01180d7988a035e29980d790da035e22880d784ee035e44980d79122035e62480d7a236035e89580d7800e035e0e480d78676035e1d380d78b5a035e08b80d79f42035e64680d7802e035e79f80d784a2035e16a80d7841a035e3e980d7802a035e19580d78fea035e71380d790da035e76a80d78072035e01f80d7825a019e6f180679866019e0a98067815e019e7b480679856019e17d8067880a019e2aa8067847e049200ac327002b312400acc33002b095400ac00f002b001c00ac2e1002b0d6c00ac01500cf2814033cc3d00cf01cc033c31b00cf112c033c2bd00cf104c033c11d00210056193801584aa0056003801597b200562c58015889600562b98015857a005620980159596005608e8015802a30f2011c0671855008644a8021988a00865a680218fea008628e80218046008601080d7883a035e5d9832081ab08d418340899892022662280898fea022607a80898a3a022616a808984a2022661d8089803e02261068089987a02261708089817a02261ad808984e602260448bd8818730cc061c153018727d4061c67701870404061d0b9000102f607f80bd89fe02f60c1862c81430c9c050caa50143110c04ec58b1875019e0038067801e019e12a80678fea019e3448067988a019e4ea8067813a019e61e8067940a019e03380a187f2028625880a081531554054c5b30a01028662280a188a2028601b80a180ee0286166838c813b311404ec007013b007c04ec173013b16d42c6406784aa019e6198067801e019e3fa8067988a019e4ea80678d12019e1f88067800e019e030806780ce02762cf809d814e0276502809d813a028609c80a1828a02865d780a1864e028615e80a18142110a04ecc33013b054c04ecea1013b003c04ec32b013b02bc04ec4ab013b0cb404ecdf9013b000c04ec15f013b3a4404ecea9013b3b0c04ec255013b1fd404ecc45013b1a2404ec007013b018404ec067013b2cb404ecf690139029e08e835480bb09cc02ec05d01e10286108857c813b312404ed11b013b44ac04ec007013b072404ec33b013b0e9c04ec5ad013b281404ec017013b3cfc04ecf27013b3a8404ec00f013b0cac04ec11b013b3b1c04ec16f013b3cdc04ec3af013b06ec04ec167013b3ccc04ec3ab013b0ee404ec10f013b311404ec9d5013b1a2404ec00d013b0ecc04ec00b013b1fd404ecfa1013b045c04ec451013b00dc04ec687013b389c04ec891013b224c04eced5013b017c04ecff7013b006c04ec609013b40bc04ec3d3013b0dac04ecf2f013b05d404ec3a5013b0dc404ec3b7013b042c04ec3a3013b3fcc04ec197013b404404ed00d013b0acc04ec3eb013b406404ed017013b0fb404ec4bf013b247c04ec325013b0e2c17d4067988a019e4ea80678fea019e2c880678caa019e17e8067864e019e00f8067987a019e5028067809a019e11a806787f2019e5ec806786b60b82030c27708a1005e6158017802e01864278061801e01863fa861e802f003c00bc09d002f005c030c31300c330ac030cc4500c31fd4030c68900c327540304017801e005e6198017813a005e00b806780ce30f204ecc2f013b30ac04ec77f013b21b404ecc45013b1fd43054067847a019e3fa8067800e019e03980678802019e033809d8efe0276320809d8ad202760c4809d8b920276096809d80860276614809d8422027618d809d987602762ac85e080cf30ac033cc4500cf1fd4033c68900cf2754030401f954a007e33c8c3a802f30cc00bc23d002f06bc00bcc45002f003c00bc7f5002f005c00fcc2f003f21b400fc77f003f080400fcae9003f086400fc67d003f0d6c00fc59f003f2cac00fc231003f036400fcc2b003f275424940179856005e03380178f16005e3bd8017988a005e00780178fea005e344801793aa005e00b801f8b22007e0a0801f8b3e007e596801f8dee007e377801f843a011a00bcc49002f446c00bd12b002f001c00bc1c9002f0cec00bc3a7002f16b400bcc33002f003c00bc7f5002f1a2400bcc45002f275400bc3f1002f028400bc77f002f3b5400bc78b002f1dec00bc23d002f005c00fc21d003f0e4400fcc29003f04b400fc11d003f168c00fc555003f09cc00fce27003f007c13e40679856019e6228067801e019e3fa80678d12019e4ea806188a201863ea80618fae018617d806184a201862aa80618b3e018610e8c28801f30c4007c1f5001d01464b88402808f30a4023c051008f16e432e400f801e011e67a8047988a011e0238061812601860488061985601861c6827c808f003c023cc31008f011c030c0a700c330ac030c77f00c3213c030c06100cf30a4033cc2f00cf0954033c53900cf3114033ccf500cf0c4c033c00700cf1a24033c9d500cf019c04ec391013b04b404ec11d013b017c04ecc3d013b0bc404ecc49013b12dc04e405f80be)) (q (ReplayFast.packedGroup 6 0x10e165804383d2010e0308043890a010e2488043836a010e228804380860126614804980d2012618e8049842e0126170804983da0126214804987f2012613c804985921532021cc2b00871554021c1b70a0100fe299803f8d1230aa018c6891855008e00b8023985e008e3bf802390da008e29980238d1230aa00bc01700471a246154017802e008e4278023801e008e3fa861a80430954010c0a700b9005e00b80218d1230aa00bcf69002f005c010cf3f00433c9c010cea10043003c010c32b0043046c010cc330043054c010cec7004305bc010cf3700430ebc010c1bb0043008c010c77f00433b54010c16100433ccc010c3ab00430ee4010c10f00430c4c010c00d00430ecc010c00b004302bc010c4ab0043446c010cc4500431fd4010d0fd004344ac010c00700430724010c03f0043146c010cb4d00432254010c0210063167c018cb2b006300c4021c3e300870e9c021c04300932754024c9cf0093087c024cdfb009330ec024cfff009314ac024c43100931204024c00300931b0c024c2230093057c024c29d0093036c024c0dd0093039c024cb8d00933a44024c3e7009328e4024d01900932f4c024c2e900933aa4024d0b9009321c4024c29f0093389c024cfa100931334024c01b0091010e6228043965a010e5a680438282010e37180438a32010e2188043975a139a018cc4500631dfc018c31300631fd4018c03100872754615403184aa00c66228031828200c60448031954a00c6053803180ba30ea010c89500433114010cb4d00430c4c010c7f5004304dc010c2e30043271c010c9bb00431b8c010ca9b004310c4010c315004300c4010c265004308bc010c29b0043008406a403f988a00fe01f804393aa30aa01fc03f008721c4021ca0900873124021c02300871dfc021c313008730cc021c25500873114021c00f00871fd4021c00700870224021c0650087167c021c0a700870174021cc3b0087010c04ec401013b144c61e40438efe010e189804384aa010e00380438b92010e61480438522010e61e80438c82010e2fe8043825a010e021809d842216f2032cc4500cb2f3c032c2d500cb08d4258403f801e00fe011803f807e0192033c23500cf1004033c4af18790196622806598660196032806793aa30aa032c59f00cb3124032c77f00cb0c4c032c25500cb3114032c7f500cb0224032c0a700cb0174032cc3b00cb2a94032c43b00cb0194033c27300cf04b4033c3f900cf1904033c5c900cf30f4033c2911851019618980658efe0196624806584aa01962cf80658fea01960448065814e019602e80659876019603280678802019e61e8067940a144a032cc3b00cb2a94032c77f00cb0c4c032c25500cb1fd4032c00700cb1724032c44500cb30a4032c21100cb0a44032c55900cb30f4032c64100cb009c032c40700cb1f44032cbc302110176003805d80ce01761f7805d880201761fc805d987a0176032805c81130fc4615406784aa019e00380678af2019e02c8067825a019e1e480678c82019e2208067987a0196502858a80b3104c02cc56b03f900fe7b4803f802e00fe79f803f9e4e00fe011803f8efe00fe76a803f986600fe0a9803f9d4200fe007803f865600fe057803f895600fe713803f87ae00fe748803f9d5200fe761803f8c1200fe797803f874a00fe1db803f988a00fe01f805993aa30aa01fcf69007f005c01fcf3f007f3c9c01fcea1007f003c01fc32b007f046c01fcc33007f054c01fcec7007f05bc01fcf37007f0ebc01fc1bb007f008c01fc77f007f3b5401fc161007f3ccc01fc3ab007f0ee401fc10f007f043401fcff7007f03d401fcfff007f403c01fcc3b007f1fd401fc51d007f003401fc3b3007f002c01fc3d3007f312401fd11b007f44ac01fc007007f072401fc33b007f0e9c01fc5ad007f0c4c01fc255007f311401fc2d5007f2a6c01fc01f007f30f401fd02f007f281401fc4b1007f162c01fc0a1007f0fbc01fc3f9007f017401fc41b007f022401fc0ff007f047401fc569007f09ec01fc0f3007f016401fc065007f3e8401fc2a7007f0ea401fc347007f3fc401fcfed007f402c2764023801e008e3fa8023804600fe44a803f88a200fe3448c2a8047008c01fc6891855008e6248023a236008e8958023800e008e0e480238676008e1d380238b5a008e00780238fea008e6228023804600fe08b803f802e00fe299803f90da00fe06b803f965600fe596803f978600fe5df803f807e019e4ea8c2a807f167c01fced5007f1fd401fc451007f09dc01fc893007f224401fce27007f3e8401fcc8d007f30cc01fcf3f007f311401fc32b007f027401fc433007f103401fc0c9007f00fc033c12d00cf038c033c43b00cf1f4c03340e3825a038e2cf80e384f2038e01f80e39e7e038e71380e39daa038e55280e39522038e61d80e3818a038e15880e39852038e61e80e391be038e61e80e39126038e44880e38fea038e19580e39856038e03380e38276038e2aa80e3864a038e3e780e381e6038e13e80e38e12038e49084d2813b095404ecc45013b001c04ec09d01c710ec071c7d101c71664071c70701c71404071c12f01c730a4071c06901c70244071c31d01c7085c0f4409d864e0276552809d813a112a064cc3301930954064c2730193104c064c11d019306cc064c1490193) (ReplayFast.packedGroup 6 0x10e3e780438e12010e097804383d2010e0c38043836a010e10a82d8807f30ac01fd019007f405c01fc3ed007f247c01fc38b007f0bec01fc5e5007f136401fc975080d00161e68004804f30ac013c9f5004f2814013ca01004f30f4013c325004f05cc17d400b8422101a002cc3b000b08f4002c327000b0efc002c2a9000b07ec002c3ef000b17f4002c32f000b30f4002c0511851000600a8001801e000600280018002002e617800b90da002e3bf8650800b00c4002cc45000b1fd4002c007000b024c002c091000b0254002c08d000b30a4002cc2b000b1554002c689000b055c002c9c9000b0344002c2df000b30ec002c00500170f34005c0ed0017002c011cc970841002e106800b88d2002e624800b912a07aa000cf6900033c9c000c00d00033a84000c00f00030cac000c11b000330cc000c15300033b1c000c16f00033cdc000c3bb000300c4000c01500034474000cc4500031fd4000c0af000312ac000c23d000344ac000c00700030724000c001001707d4005cc9700173e84005cf3f001730ac005cdf90017029c005c3b500170ebc005c6890017097c005c32d00172744005c9c9001726f4005c1bb00171144005c061001721c4005c86d0017000c005cc3b00173ffc005c1a700172254005ce2700173b54005c15f0017006c005c0f900170f34005c48100173124005c33b00170584005ceab00170d8c005c36b00171084005c46700170e9c005cf3300171824005c175001716b4005c3ab00173cbc005c35f00170dc4005c0c300170ee4005c3b70017042c005c3a300171a1c005cff30017065c005c2b300173fdc005d0110017402c005c023001703c4005c3ef0015008e61580238796008e0628023987a008e81780239852008e1f580238aaa008e25f802386a60342005c3cd00173b54005cdf9001707d4005cf3f00173e84005cc330017054c005c23d0017001c005cf27001709cc005c15b0017112c005c5d90017072c005d02f00170044005c06901b100067b480019e4e000600680019d42000600780018656000608d8001986600060a980019d8e00060b780019e6e00061dd80018062000600a8001a23a000662280018fea000605780018956000611e8001a256000600380018392000618980018efe000676a800182c200067998001876200060dd80018016000601380019892000619d8001808600061d38001987a000681780018b5a0006502800183ea000664b80019f42000679f8001985600066fc8001814e00060d3800187560006196800193a200064e48001937a00061dc80018006000661d80019ffe0006343800182be00061e68001826a000624080019d22000621080019d52000602280019d86000610880018c12000685c80019e5e00061d28001876e00061a3800180460006062800198520006000803f8aaa00fe713803f866a00fe85c803f985600fe215803f84c600fe077803f8b720342011c2730045009e013803f99ca30aa018c34f08fd008e11e8023800e008e078802383f6008e0aa80238012008e1f78023865e008e0c6802382ee008e2bc80238892008e61480238422008e61d8023864e008e2ac8022804f0c4c013c015004f3114013c00f004f1fd4013cc33004f08f4013c007004f2254013c1f5004f325c013cc2b004f029c013c63f004f2744013c9c9004f26f4013cc3b004f0f34013c421004f1594013c20d004f0114013cc3d004f0844013ca05004f0dec013c325004f03bc013c43d004f01e4013c6e105bd008e1cd80238b5e009a00ac015004727546154015801e005600a8023912a008e01180318fea00c643680318efe00c601888cc8047003c011c01500472254011c13100472d34011c023007f1fd401fcc33007f08f401fc03f00930224024c06500930c4c024c489009307d4024cc2b0093012404ec09d014330a4050c5a101431724050c641014307a4050c235014330f4050c0c10143012c050ca0501432f64050cb2d03d50276615809d8aaa0276205809d85f602762e581ea80cb003c032c7f500cb00fc032c01500cb2254228403f8d1230aa00ac023002b003c00ac7f5002b30cc00acc49002b005401fc313007f1dfc01fcc2f007f00fc032c08900cb010c032cc3d00cb1224032c02100cb30ac032c66f1875012618980498efe01260218049987a01266178049891201260108049985601263378c3a808730bc021c23d0087001c021c07300871004021c151008719b4320403f8d1230aa00ac015007f1a246154015807e00564368015985e00560118015801e00563fa80159866005611e8015800e005604480158086005600a804997160126106804998560126032804985960126614804980d2012618e804980c20126244804988a201260f480498fa6012610b8049895a01261708049987601261fc81f0802b003c00ac023002b00fc00ac043002b1fd400ac089002b21b400acc2f002b312400acc33002b0c9c00aca91002b2a9400acc3b002b018400ac489002b121400ac021002b30ac00acc8d002b0054024c12d009307c4024c2b1009330a4024cc3d00931554024c13b009328140244065815230aa024c2fb0093086c024c1830093041c024c2ad0649010e3fa80438112010e4368043985e010e62480439866010e11e8043800e010e2cf80439786010e5bd80439856)))) (q (q (ReplayFast.packedGroup 6 0x3ccc007c3ab001f0ee4007c687001f02bc007c4ab001f30d4007c47b001f1e34007c01d001f21c4007ce27001f0f5c007ce91001f3aa4007c32d001f37e4007c003001f006c007c363001f1824007cf2f001f0dac007c175001f0d7c007c3b7001f0dc4007c10b001f3fcc007c3a3001f2a8c007cfff001f05bc007cf37001f0ebc007c1bb001f069c007cff7001f403c007c00d001f0ecc007c3b5001f1204007d12b001f4474007c007001f0724007c689001f1144007c895001f0cec007c3a7001f3124007cc3b001f0c9c007c061001f00fc007c031001f1084007c135001f010c007c3cb001f037c0074043847a010e6178043800e010e19380439542010e01880438842010e1068043808a010e44a80439892010e55180439876010e09a8043937a010e4e48043806e010e7ff8043a016010e8148043832e010e1598043a04a010e0bf80438f1a010e61e8043a05e010e0218049825e012636f804983d201260938049885e012630080498bb6012625f80498b2e01261f58049a1720442021c0a700871504021c0cb00870024021c0f1008704b4021c1e9008710fc021c0c5008706d402140458aaa011637380458c0e01166148045885e011609581b8808709e4021cc2900870adc021c53106a500fe003803f864e00fe000803f954200fe551803f987600fe622803f992e00fe61a803f8f1a00fe23d803f8d1200fe228803f912a00fe624803f806e00fe00a803f985e00fe00e803f90e200fe619803f847a00fe01f802782e6009e039802781be009e0298027815a009e097802781c2009e01381e8807f000401fcc35007f00b461e4037878a3112015c0c70b0900a66228029902a194a007c469001f03c4007c1fb001f02b40074027836a0db2000c001004f009c014c1f31861009e0138029985600a6014802b988a00ae3ff802b93aa00ae61a802b8d120222014c2030001009e0008027804e00a60f98c30804f0004013cc33004f009c014cc45005300a4015c47b005707cc015cc35005730ac015c68900572754015c02b006f30bc01bc3d5006f30f401bc037007f312401fc03f0087167c021c021008700d461d403f988a00fe615803f93aa00fe23d803f819a00fe21c803f986600fe000803f985600fe4ea803f986a00fe344803f807e010e624804387aa010e61e8043985e010e02e8043806a30ea01fc001007f0f5401fcc3d007f281401fcc33007f30bc01fcc2b007f30d401fc689007f11ec01fc23d007f02f401fc6fb00c100de1ea8037987a00de5028037985e00de622803793aa00de3448037847a00de09b8037912a00de5a680378b3e00de596803786ae00de1a18037809600de50f803783d600de3428037804230ea015cc45005700dc6154029804e00a66228029800200a61898029833e00a66178029986a00a643680298c2e30aa013c203000100560138c34801f12941134001986a000600780018fea00060008015802a00a60728088802b30ac00ac015005330bc013c86d004f1dfc12f4015802a009e62280279f42009e7b4802783ea009e79f80279e4e009e7508027801e009e19580278236009e6198027815e009e25580279bf2009e6158027865a009e001802782be009e74880279d52009e764802782de009e79b8027875e009e0dd8027834e009e3448027992e009e0008027a23a009e3fa8027a1fa009e11e8027a256009e00380278392009e0a98027804e00a60538029805200ae189802b8ef600ae3bf802b8f1600ae76a802b800a00ae005802b888200ae221802b8ace00ae1fc802b987a00ae817802b84e600ae26d802b989200ae1f1802b8a3600ae30a802b874e00ae438802b87ce00ae713802ba17206b2002c3c7000900a600a8029988a00a67d080299ed200a60fa80299e7e00a679380299d4200a60078029865600a608d8029986600a60578029895600a66fc8029985600a61968029800600a60af80299d2200a675480299d9200a60b780299e6e00a61d78029837600a60d38029801a00a61d98029876a00a60a980299d8600a60b380299e6600a61d58029877200a634380299fee00a61e980298fea00a600080298d1200a60138029992e00a688e8029847a00a68958029800e00a60e4802988a200a612f802980c200a64488029912a00a6449802990e200a64368029989200a619d80299c4e00a676a8029874e00a600d80298c1200a62d6802986d600a6797802982ea00a61d2802986e200a61db8029821600a61d180299fe600a60cb8029856600a68088029a01a00a6014802b891e00ae005802b805600fe61e803fa06200fe039803f880200fe1f5803f889600fe80b803f819200fe096803f84f200fe0f4803f830e00fe17f81be8057009c015c02b007f010c01fc03f008b1004022d02f07d500ae1a5802b806a30ea014c19700534034014c2b300533124014c029005700ac022c401008b30f4022d02f008b00fc1f5402b847a00ae053802b985600ae622802b800e00ae021802b987a00ae818802b80e600ae0b9802b87d600ae17d802b85e600ae17a802b8f9e00ae154802b8e1200ae210802b825e00ae233802b83d200ae2a9802b836a00ae133802b858203b2014cc49005300a4015c02b008b153c022d0b90225010e6158043847a010e01f804387d6010e817804380e6010e0b9804385f6) (q (ReplayFast.packedGroup 6 0x10c028cc2f0029010e00080439856010e4ea804380a6010e40a804380a2010e344804387e2010e22980438b3e010e021805b9876016e128805b88a2016e5f1805b87d2016e61e805b8326016e041805b89f630a2029cc2b00a72054029c9d500a71a24029c00100a70e54029c00700a7014c02dc31300b71bdc02dc77f00b730bc02dc3fd00b713dc2e340539856014e000805380a6016e617805798560052029c68900a7114c029c59f00a72054029c2fd00a7116c029c45100a7117c029c2770299014661580518d120146000805188a601462cf805193aa014640a8051872a01461288051800e01462938051898e0146214805185060146189805180a2014e5f1845080a3001c028c52700a330ac028c9d500a32054028c00100a30e54028c68900a3131c028c28300a30c4c028c37700a330f4028c4b900a3167c028c45300a30bf4028c45d00a30964028c25f00a31144028cd0d0089012e5e2840680930ddc024c3fb09c101166248045800e011613b804583da011615a80458a9a0fa2021caa50051002624b8009840a1382000c001001330d4004c84f00130024021c47b008707cc021cc310087187c615403f8efe14ca016c7f70c35005e61580178d12005e3fb80d08013002400bcc35002f000400bc84f002f00b400bc017007f1e3401fc25f185500b6617802d802a30aa015c68b18910026004802b83ea30c2007cea1001f3b0c007c363001f015c007c05b003500362aa80e8801330ac004cc3500131fd4004c0010013213c30f400188f600060048001800200360f98c30800330ac000c00900030004006c9d5001b080c622400180020036006800f8f1a30d2006c00f001b0034015c00900570004015cc33005708f4015c203005730d4015c01d00571144015c86d005700ac016cc2f005b30a4016c069005b00b401fc623187900ae21d802b8fa600ae2c78076801f1a2461a400d80120036000800d954200361018c4480130004004cc33001308f4004c47b00130024006cc31001b07d4006cc45001b30ac006cc35001b0054006caa1001b2754006c689001b1e34006cc2f001b00a4006c089001b0b2c05f4009985600260008009986a00263c6800988f6002661980098d120026004800d801a003e622800f93aa003e21d800f801e00ae61e802b8b1a00ae3e88450801f2754016400d8d1200363c6800d88f6003664b800d802a0036228800d801a003e049800f8122003e1c68386801b2254006cc49001b1e34006cc2f001b0b2c006c587001b1a24006c23d001b001c006c0a7001b0034007c031001f2754007c9d1001f26f4007cc3b001f04d4007c00f005701cc015c26900570f2c078400f987a003e4b9800f940a003e013800f9852003e2aa800f801e0e1a013cc2f004f01a4013c0c50021003e380800f8d9e003e61e800f858a003e0218380801b1e34006cc2f001b1a24006c02d001b30f4006c173001b06dc2c64009986a002600080098f1a002623d80098d1200260308009865a002675080098656002608d80099866002605780098956002611e80099ed200268958009800e00260e480099e4e00260068009864e00265468009954200265518009952e002604d80099f42002600e8009802a00262288009988a002688e8009987600267ff80099d8e00264388009985e002676a8009912a00260fa8009992e00260b780099c4e00260b080099892002619d80099e7e00266fc80099e6e00261eb80099e6600261d38009876600260018009875e00267488009875600261da8009803600260dd80099d5200261dc800986c600261b58009834e002634380098c1200260ba8009890200267fb80099e5e00261af800986e200268078009876e00260858009874600267f98009806e002601f8009814e00260078009804e00260188009826a0026004802b80e600ae1e5802b82a203c2004cc33001308f4004cc2f0013001c004c32700132a84004c03100131084004c20d00130114004c89500133124004caa3001330ec004c135001326f4004c9c9001300ac004c0a700133ffc004d00b001340a4004cf6900133c9c004ced500133a84004c32b001302bc004c4ab001321c4004ce2700130f5c004ce9100133aa4004c32d001337e4004c0030013006c004c36300131824004cf2f00132a5c004ca8d0013026c004c36b001305d4004c35f00130edc004cf3f00130dc4004c10b0013065c004c2b300134094004c17f00131e34004cc3d001340bc004ca0500130024024c12f00931b7c024c1e90093049c024c42f00931804024c5db009312fc024c59700930fac024d0b90221002661e800992e600262a0800981960026004804981e2012606280499852010e1a98043924205f2013cc35004f0004013c78d004f11ec013c689004f0184013c451004f2254013cc49004f001c013c327004f2a84013caa3004f30ec013cc45004f325c013c037004f00fc013c015004f30bc013c01d004f21c4013cc33004f08f4013c02700870004021cc35008700b461e403f986600fe11e803f812a00fe046803f839a04fa007c001001f0054007cc2f001f30cc007c23d001f2a84007cc45001f325c007c0a7001f3e84007cf69001f07d4007cf3f001f3c9c007cea1001f0cac007c11b001f2a5c007ca8d001f026c007cec7001f3b54007c161001f) (ReplayFast.packedGroup 6 0x2014023c147008f0c9c02640438a4e010e62280439826010e0008043900a010e4348043965e010a022c539008b2f3c022cbdb008b0ff4022c1ff09c1010e61f8043988a010e30b80438d12010e32a804393aa010e59084068083078c000403b987e00ee4ea803b890e0132000c001187d00ce0978033823a00ce0908033829630a200fcc2f003f010400f402d985600b62ed802d8b720b7a015cc33005711bc015c471005707ec112402190d609ba002c02b0009007e1f781fc8033213c0164017910e050a004c86d0531001e615800789b2001e0b180078aa20bea002c1c9000b03f414540018002001660c8c3480030004002c259000b0024002cc45000b30d4002cc2b000b007c002c313000b1dfc002cc2f000b0ff4002c021000b30cc002c007000b0f1c002c3bf000b0f34002c1fd000b30ec002c11d000b274400240078042001e61980078012001e62280079856001e61a8007803e001e3bf8007985e001e00080078c6e001e1fe80078b92001e61480078aaa001e189800783ea001e61880078032001e229800784b2001e00380178882005e019801789c2005e0ff801786f2005e24d80178212005e6248017979a005e00580178842005e10680178486005e50f8017944e005a005c031001500ce0048033988a00ce00f80338c6e00ce0038033986a00ce3bf8033985e00ce000803387fa00ce1898033888200ce1088033889200ce0108033986600ce61580338b9200ce61480338aaa00ce0fa8033986200ce00c803388a600ce12c80338a4e00ce1b7803386ea00ce1f9803385f200ce2158033806200ce2108033806600ee50f803b989200ee277803b88d200ee076803b89360ad2019cc2b002f0d4c00b4021801200866228021986a00860fa802198620086615802188f6008630f884e803f30ac00fc01f004330bc00a401f8002007e12c801f8012007e622801f986a007e23d801f9856007e22f801f8032007e030801f83ea007e618801f88a2007e1bc801f856a007e44a801f88a6007e003801f87fa007e624801f988a007e270801f86ee007e1b7801f86ea007e61e801f81da007e337801f8066007e234801f9876007e1e684208033011461540098076002600480198efe30d2004cc3500130004004cc2f00130ff4004c00700130064004c009003f00ec00fc313003f30ac00fc9d5003f205400fc259003f011400fc3f1003f010c00fc0a7003f001400fc78d003f110400fc211003f0b3400fcc29003f155404f40198076006602180199856006640a801993aa0066000801984b20066023801987e2006600f80198042006600c80499892012609780498dde01261c88664803f00ec00fc77f186900666158019902a00664ea8019808e00661f8801980760066189801980860066000801984b200660038019985e00661fe8019859a006661480198aaa006601080199892006600f8019987a006650280198522006625880198b1600660a28019986200661c88019986a006609680198f1a006200fcc2f003f00ec00fc313003f30ac00fc815003f275400fc001003f096400fc007003f007c024c39700930b54024c12d009330d4024cbc500931e3402f40218002008612c8021807600861898021985e00861fe8021859a008661480219856008640a802193aa00861f88021801200860218021800e008624d8021809200862708021987a0086279802180420a42023cc2b008f1a2461a40099866002600480479856011e40a804785e201163448c3480330064022c06d008b01f41f4400998660026624800980760026189800980860026615800993aa0026000800984b200260038009986a002634480098efe00263c68009985e00261fe8009808e00262b680098c960026022800998760026004866c808f30d4023c001008f30ac023c815008f2754023c689008f0fc4023c043008f0964023c391008f30c4023c61f109d011640a8045860e0116222804585aa0116108804a8077000401dc03b008b0ff4022cc2f008b30ac00a403b985600ee40a803b808e00ee022803b800200ee61a803b88a200ee44a803b986200ee0fa803a808f30ac023c689186901166248045808e011602180459856011640a804593aa0116000804584b201160038045986a011612f804588a2011622f804584ee01166198045893601165e38045809201162708045856a011661e804586de01161ba804581da0116022805188d20bf2023cc2b008f1a2461a40438002010e0238043808601461fe8051985e01463bf8c34808730ac021c9d500872054021c00100870e54021c04700871bdc021c3130087010c028c59b00a3001c028c4f70b8d011e61580478002011e22980478076011e615804793aa011e40a80478002011e1ca8047808e014637b80518626014602180518b3601460038051986a01463bf8051985e01461fe805189ee027a023c043008f166c023cc2b008f2054023c59f008f0004023c453008f0bf4023c45b008f30d4023c451008f16ec023c057008f09dc023c14d185d010e61a80439856010e000804393aa010e40a8043872a010e5508043890e010e12c8043800e010e344804380a6010e02180478626011e37b80478dde011e3bf80478f16011e3bd8047985e011e1fe8047803e011e0268047859a011e61e804793fe011a021cc2b0087))) (q (q (ReplayFast.packedGroup 6 0x76614801d80260076005801d8092007603b801d9876007600d801d98320076434801d8c92007600e80238cee008e6178014803b0f3400ecbcf003b08d41f9401b8002006e597801b987e006e434801b9856006e00d801d8a12008a00dcc3f0037007400dc0310037000400dcc2b0037004c00dc689003701dc00dcc3b00370f3400dcb2f0037167c00dcc19003721a400dc05b003730c400dc0150037118c00dc61f003730bc00dcc330037090400dc01b005b0ff4013401b987e006e60c801b8002006e434801b8016006e324801b80be006a00ecc3f003b30ac00ecc19003b005400ecc3f003b000400ecc2b003b2cbc00ec869003b0074016c50900473124011c06b008d007661f801d98560076344801d800200760e0801d98520076024801d8026007603b801d98760076617801d8cee007600e8023879a008e60c802390d2008e00580238c92008e1f9802387fa008e02e801a803b30fc00ecc2b003b1a2400ec001003b004c00ec40b003b21a400ec6ed0039002e61f800b9856002e000800b90d2002e005802386260072005cc2b0017002c011cc3f0047306400a400b8046002e61f800b9856002e344800b8002002e009800b9832002e434800b80ee002e61d800b801600b6288802d988a00b60f3802d965e00b6094802d8dee1952005c001001721a4005c049001730fc005cc1900171a24005cc2f00170ff4005c25d00170104005c45300170f34005c29700171104005cc3d00172814005c04d0017002c016c9d5005b016c016cc31005b0424013c001004f114c013c421004f09dc013c379004f00dc013c46b004f1384013c375004f07441144023804e008e6178023987e008e61580238d12008e00080238026008e60c802390d2008e03b80239876008e011802d805600b6622802d8caa00b6094802d93aa00b6379802d8aaa00b6128802d880a00b63e2802d985200b603f802d87e200b6034802d8cee00b6095802d82ba0bda015cc3f00570004015cc2b0057004c015c689005701dc015cc3b00573064015c86900571424015c1e70057118c015cc4900572234015cc33005700b4015c7c500571734015cc2900570704015c55500572724015c9bd005703a4015c07f0131008e6178023987e008e34480238002008e00980239832008e024802390d2008e0208023879a008e2b28023987a008e50280238c22008e3338023846a008e2a1802386b6008e1f980238422008e005802393aa008e4e48023861e008e12a8023804600ae099802b88c600ae235802b8056012e02587c480570954015c9d500570004015c05b00570754015c457005711540154027987e009e61580278002009e4348027965e009e6228027804e014628480519892014603580479862011e0fa8c44805b30bc016c241005b0004016c12f005b0144016c133005b1904016cb8d005b08d407d402780ba009e039801b9e7e006e618801b8002006e597801b8036009e2f88ea08037012400dc00100372cbc00dcc45003730fc00dcc2b0037004c00dc689003701dc00dcc3b00370f3400dc59f003721a400dcc1900372cf400dcc2f0037159400dcc3d0037281400dc065003700c400dc421003742e400dd02f00373ffc00dc32b003737e400dc32d0037064400dc2550037447400dd12b00373b5400dc11b0037060400dc3690037077400dc1d100373e8400dc0570037079c00dc463003701ac00dcc3300373da400dc08700371e2c00dc2770037224c00dcc490037001400dc0af0037054c00dc3b30037119c00dc00300373b1c00dc3b50037009c00dc0530037057c00dc161003730a400dc4d700373a4400dcf390037155400dc4d900373aa400dc3af003700b400dc2eb00373b0c00dc1bb0037165c00dc6090037069c00dcf350037120400dc3ab00370ee400dc6870037098400dc34700370edc00dc3a500373cc400dc17500370dac00dc01b008f389c023c04700f308d403cc25303f901de615807793a21652039c7c1000101966158065880a01962c580658a86047a02fc7c100010176000805d965e01760fa8c4480b7311402dc03100b7274402dc5770689015e16e80579002015e43480578c36015e0fa8c3080a730bc029c2410021014661780518482014600080518d42014635880518d660146099805198520146079805187f201460348051820a0562025c79b186100466178011830a00461fc8010809330ac024c78d00930004024cc3f0093305c024c86904bd011e067804785a601161ad8332806f0d1401bc0370ac10106000804183c20102021c3130c2d010661a80418082010e6228043985e010e0218045808e01160008045982601164348045965e011612a8045808a30fa023c001008f30ac023cc45008f304c023c805008f30bc023c235008f0124023c313008f1e34023c19b008f051c023c327008f011c0264049988a0126615804980020126609804990d2012630b8c3e808f103c61f40439856010e62280439826010e000804390d2010e59780438a4e010e0218047979e011e61f804789a2011e344804793aa011e1688047808e01261898616808730ac021cc45008708d4021c0430093275461f40438086012662280499826012600080498a4e0126402804990d201260a38049864e012602680498626012630b8c3e808f3114023cc13008f) (ReplayFast.packedGroup 6 0x11ec000c001002b1dfc00acc2b002b002c00acc2d002b19ec0f34009988a00260048015983e30fa004c47b0013002400ac051185d002601d800980360026618800983b600260eb8009839e002623d8009802a00262cf80098066002661e8009880200266158009988a0026609800982f2002661d80098b3a00260058009985a002643880098cf6002600b800984d60026004803f88c600fe189803f964a00fe58f803f830a00fe13b803f85aa00fe25d803f979e00fe036803f939a00fe169803f93fa00fe02b803f81de00fe31482e6802b311400acc13002b002c00acc2d002b21c400ac01b002b30c400ac59f002b30ac00ac67b002b11ec00ac26b002b185400ac313002b312400acc3f002b195400ac9d5002b005401fc327061500ee00d803b986200ee0eb803b8b3e00ee615803b88f600ee622803b88b600ee61f803b8caa00ee60f803b85fa00ee2c8803b864e00ee01d803f807e011e1fe80479892011e61580478016011e61680478cf6011e23d8047802e011e6198047829a011e13b804780c2011e23180478626011e000804780b2112201fc59f007f30fc01fc123185500ee00d803b986200ee2cf803b988a00ee61f803b983e00ee615803b8b2200ee2828c488037076c00dc1d7003711ec00dcc450037006c01dc03b007f307c61f403b801600ee616803b909a00ee2cf803b985600ee33d803b988a00ee2d4803b80a200ee137803b987600ee189803b807600fe01f804785aa011e28b804780a6011e37b80478162011e20580478b8a015a01fc00b007f30b401fc84d007f30ac01fc67b007f270c01fc9cd007f065401fc057007f0a8401fc4df007f30f401fc06d054900ee005803b985a00ee426803b8b3e00ee615803b8cf600ee622803b898600ee264803b807600fe0c2803f938600fe4e6803f80da00fe26f803f808e0e3a01dcc4500770b5401dc31f06fd006e615801b8016006e616801b8cf6006e23d801b988a006e00d803b80aa00ee23188708037076c00dc1d70037077c00dc1cf003711ec00dcc450037006c01dc7d500771f5c01dc0550077167c01dcc2b0077311401dc5a90077094401dc2e3007730ec01dc9c30077273401dcaa10077014401dc59f007730ac01dc00b007730b401dc67b007721c401dc26b00770c4c01dc6f7007700ec01fc05705bd006e13b801b9866006e2cf801b9856006e005801b985a006e33d801b988a006e026801b90e2006e609801b84d6006e015801b807e006e2d4801b8626006e61d801b8076006e029801b9386006e4e6801b80ae006e16f801b8aaa006e00d805b9852016e27c805b8cea016e61e805b85ca016e28182a080af170402bc5b700af30a402bc0ef00af19d402bc9fd00af02ec02bcbcf00af0e0c107405385aa014e37b85b08077304c01dc00b007730b401dcc2b0077130c01dc4c9007730fc01dca0900750136615804d988a0136026805380a6015660f8c3e80a7167c029cc4500a70944029c9d5187d0136040804d81620132028c00b00a330b4028cc2b00a31dfc010404d8b3e0136615804d988a013661f804d8caa013660f804d93aa0136548804d987e013613b804d98560136005804d985a013633d804d90e20136313804d8bba01363bd804d97c612a2025cc2b0097002c025cc2d009719ec025c415009717ec3394049846a01261fe833280571e34015400190d600064328001800230b2023cc2d008f27f41444041985a01062c484ea807b30b401ec08f007b025c01ec5b7089900de28482948067002c019cc2d006721c4019cc1700e900b6005802d985a00b6407826a8057305c0f34027985a009e43880278bae009e02a83fe804701bc011cc29004719ec2a4401d803a008e07780238166113200ec0a3003b02ac202401b8aaa006e01e8c28801711ec0054015846a0056200801587fa0fda006c011001b30bc006c033001b04b40aa400b987e002e60c800b8002002e434800b9856002e009800b8d12002e005800d988a00364ea800d84fa0036149800d8dee079a005c00b001b003400ac511002b006c00acc3f002b306400ac001002b21a400ac649002b30ac00ac01500550036615800d987e003660c800d801a00766178014801b003400ecc3f003b30ac00ec01d00472754011c03100470004011c01300471a24011c077004730ec011c3cd00473064011c86900470ff4011c25d0047114c011c05b004730c4011c02708c50036615800d987e003600e800d937a0036018800d80920036000800d80260036344800d80ee003661d800d879a003600d800d98320036434800d80160036324800d801a008e3548023849a008e3e28023987a008e14b80238546008e11a802381d2008e03f8612801b30ac006cc3f001b0074006c9c9001b0124006c001001b004c006c689001b01dc006cc3b001b0f34006c01b001b3064006c869001b002c006c649001b30bc006c565001b30f4006ca05001b1844006c667001b08d4006c543001b0844006c30f001b0954006c133001b0b34006c7c5001b30a4006c07f00190076024801d987e0076000801d98560076009801d8d12007603b801d9876007660c801d90d20076005801d8c9200760e0801d9852007600e8023804600b6617801480470f34011c3fd004719dc1f9401d987e0076615801d8d120076000801d8382)) (q (ReplayFast.packedGroup 6 0xe61780038cf6000e23180038036000e00980038016000e6228003992e000e23d8003800a000e13780038f1a000e33d800388c6000e13b80038012000e61780038002000e0078003802e000e0038003802a000e6188003987e000e61d8003910e000e30a8003879a000e61980039892000e2848003826a000e50480038aca000e61e80038082000e00680039852000e63180028003004c000c001002319ec008c47b00230014008c463002309dc008c009002330bc008c26f0023005c008c01b0023001c008c4cf002330c4008cc290023221c008c61500231684008cc3300233124008c00300231424008c1850023004400cc5690033119c00cc013003308d400cc40100330fe400cc3fd003330f400cc04506a1005e0098017862609ba00acc2b002b274461f4013985a002e0058c348013002461a40038016000e61680039856000e0048003985e000e23d800388c6000e1378003802a000e04980038b82000e00980039852000e03780038002000e00380038c6e000e61e8003992e000e61880038cde000e44380038c2a000e61d80039866000e6248003879a000e0628003802e000e1be8003806e000e0018018802b01b400ac015187d006e003801b847616aa004c77f001100660a78c48802f00e400f40158016175a009c5c30027004c616400f806230fa002c0051869002623d8020800f07d40004005801600164388c2c80033114000c001000b3124002cc2b000b301c002c02d000b3114002c001000b3124002cc07000b0024002cc2b000b002c002cc2d000b19ec002c47b000b1dfc002cc2f000b001c002c005001f1bdc007c00f002b30bc00acc07002b30ac00ac00b002b30b400ac67b002b185400acc31002b30fc00acc2b002b275400ac341002b04a400ac4fb002b024c0f7400f988a003e603800f9856003e005800f985a003e33d800f987e003e4ea800f8252003e2d8800f8b7e003e109800f8b8a003e32b800f8ade0c52003c47b000f08ec003c2f11865001623d8005800200166248005985600166228005980e001601280058016001661680058cf6001661f800593aa00160148005842600160028007880a001e4388007965a01ea002c5b70ba1000e1ad804880033114000cc130003002c000cc2d000321c4000cc2b000319ec000c47b000330fc000c9d500032824000c57d00031774000c08b000309ac000c4630003018c000c77b00030214000c00100071714001c04f0007009c62640018002000e6178003988a000e61580038016000e61680038cf6000e61f800393aa000e00a80039862000e27d80039852000e095800388f6000e43880039826000e2ee800388c6000e042800384d6000e3bd80038626000e64980039412000e2be80038116000e004800380060016619800584760016025800580da00161528005830a001661e8005809200162bd8005892a001605b80058716001605285b080070004001cc2f00073114001cc2b0007002c001cc2d000719ec001cc3f00072754001c015000730c4001c1f3000713ec001cc29000704ac001c47b000721c4001c02b0007304c001c5dd0007118c001cbed00070214001c26b00071dec001ca09000715f4001c06300070c4c001cfa100073a84001cc9300073d04001c08b00070844001d0b900073b54001c00900073894001cdf90007446c001c55d000700f4001c4ab000700bc001c59700070074001c3d7000701c4001cea90007024c001c5c300070604001cec9000707a4001cf2700070da4001c1610007095c001c23b00073cdc001cf33000744ac001cf6700070ebc001c3ab00070014001c3b3000706ec001c3b900070ed4001c1a700071a1c001cff700070f4c001c007000730f4001d0310007008c001c40100071834001c18b00070c9c001c029000710ec001c50b00072cac001c195000703bc001c271000702d4001d01900070984001c34700070edc001c3a500073cbc001c60900073b0c001c003001f3aec007c4f5001f07c4007c727001f034c007c13d001f0e2c2124007985a001e61580078bba001e61f80079412001e01e8007803a001e2e180079e4e001e2cb80078aba001e04280078116001e85c80079daa001e61780079c4a001e6fc8007806a001e003800f9876003e062800f8006003e304800f9e5e003e1d2800f876e003e1a3800f84c2003e817800f9286003e4a2800f883e2f4a001cec30007003c001cebb00073ae4001c003002f1c9c07b40158002005623d8015802a005e00b8019987e00660058019985a00664388019988a00666098019985e00666158019808600664ea80198ba6006650480198afa006610880198cf600662ee801984d6006600c801b88c6006e619801b803600ce21d8033864e00ce3068033846a00ce1fe8033823e00ce37b85b0803730bc00dc23b003709dc00dcc2b0037275400dc00b003730b400dc67b0037083400dcb5500371f4c00dc4050037170400dc5b7003730a400dc24b003703bc00dc0eb0037168400dc60f003702e400dc49b00370e0c00dc0670309005e23d80178016005e61680179856005e43880178cf600aa00acc2b002b311400acc13002b002c00acc2d002b30fc00ac9d5002b21c400ac67b002b11ec00ac5c5002b2cb400ac405002b0e7c00ac7d308c5000662280018002005660f8c3e8003) (ReplayFast.packedGroup 1 0xc350003000c000c0011855000e61a8003983230fa000c0010007000c002c9d5187d000e009800388f6000e00280038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000002000000000000020001000000010220000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000002000000000000020001000000010220000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000002000000000000020001000000010220000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 57, 64, 96, 113, 169, 253] 0x2000000000000000000002000000000000020001000000010220000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
