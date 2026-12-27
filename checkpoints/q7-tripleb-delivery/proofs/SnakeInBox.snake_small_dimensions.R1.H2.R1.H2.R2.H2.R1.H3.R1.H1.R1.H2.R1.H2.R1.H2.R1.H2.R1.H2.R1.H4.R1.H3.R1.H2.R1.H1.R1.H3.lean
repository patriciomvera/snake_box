import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xf61cc1d833)) (.fork (leaf 0x15623c45883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ae0e41a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd95ab248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e675282)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x124e42274)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf25dd256)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1566a5290)) (leaf 0x2023e4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da394668c5)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x115623444)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x128820)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x14968b288)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xca58d240)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e6027c)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xffdf825e)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1626bd578)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 50 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023c440871)) (.fork (leaf 0x1a224447889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110619430)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdf5b736c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x144681286)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xc357f23c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c651278)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12e8ac)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15d6b3564)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb255d2b8)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x138840)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xeadce252)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14ee9628c)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd1d9c336)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x140850)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x20220438861) (leaf 0x16c6d129c)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x11518d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10de14266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdc5b1360)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14167b4f4)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xbf57723a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x128649276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12d82a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x159eac556)) (leaf 0x2023f47d8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac6d8cb)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe75c738c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14c69128a)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xce595242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x102dfe260)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x165ec4586)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 48 4 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1a625449883) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1358ba)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x146685508)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc6d8623e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13065927a)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xfcdf23e2)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14b8e6)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb6565234)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1398c2)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15269d28e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13b66f4dc)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1328b4)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1736df2a0)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xea1942a845)) (.fork (leaf 0x19a2b44688b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ce12266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdb5af24a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x142854)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x126645274)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf45e1258)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x149862)) (leaf 0x1f63cc758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c6b8c7)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11762726c)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe65c5388)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14585a)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x121812)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x134e6227c)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1308b0)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2582)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3345688d)) (.fork (leaf 0x16228448889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11161b434)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x145683504)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13d84a)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfbdf025c)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15e6b5568)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb4561234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11ee36270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x15069928c)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x123896)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13a66d4d8)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x106e06262)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x16fed829e)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xee1cc2b853)) (.fork (leaf 0x19e27c4780f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x134838)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdd5b3364)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14267d4f8)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc157b2f4)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12a64d276)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf85e925a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14a864)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc758e3)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1298a2)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x14d69328a)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x122894)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x103e00260)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1696cb29a)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11462126a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x148689288)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc8589310)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e8cc)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xfedf625e)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1616bb574)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb8569236)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122e3e272)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf05d9256)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1546a128e)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x124898)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1418d2)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x109e0c264)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1776e72a2)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x20230440841)) (.fork (leaf 0x15a2444688b) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1338b6)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12581a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13f677282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbc5712e0)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x125643484)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12c8a8)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1576a7290)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c678c7)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1368bc)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x149e8c288)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xcb58f240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13466127c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1005f93f0)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14c8e8)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023f44087d)) (.fork (leaf 0x16224446889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110e1a432)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe05b924c)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x144e82502)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xc3d802fe)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d653278)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfb5ef25c)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15deb4566)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xb355f2bc)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11de34270)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12a824)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14f69752c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd2d9e33a)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x139e6c280)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x105e04406)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14f86e)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xb215c2a853)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10e615266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x141e7c4f6)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc05792f0)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12964b276)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x15aeae292)) (leaf 0x2023f460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728e3)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14ce9228a)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xcf597242)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1035ff260)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x102a03) (leaf 0x168eca29a)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 44 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da394568a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x113e2026a)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1448d8)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc758730c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13165b27a)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x12f8ae)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x160eba572)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11b806)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121e3c272)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x12b826)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd65a5348)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13be704de)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1518f2)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 50 4 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xa213c2684b)) (.fork (leaf 0x19a2b44680d) (leaf 0x154878))) (.fork (.fork (leaf 0xda13425845) (leaf 0x10d613266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x140e7a284)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11d80a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13b846)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf55e3258)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x1596ab292)) (leaf 0x1f63ac6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac668cb)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe6dc638a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14be9028a)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcd593242)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13f84e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1025fd260)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1656c3584)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1a22c448889) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x111e1c436)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12789e)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x145e84506)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11f88e)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12f65727a)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15eeb656a)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb5563234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11fe38270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14785e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x150870)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xea1cc32863)) (.fork (leaf 0x14224447889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10fe18268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea19422825) (leaf 0x142e7e4fa)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11e88c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13c8c8)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf95eb25a)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15ceb2294)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb155b2b4)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe9dcc252)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14685c)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd159b244)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13866927e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x131832)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x14e86c)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 3 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 16 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc5a8b3)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x114e2226a)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe45c124e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x148e8a288)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x120890)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13365f27c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xff5f725e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x161ebc576)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb956b236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13a844)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf15db256)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1488e0)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd85a9248)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13de74282)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d264)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x13623445883) (leaf 0x152874)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 50 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc1c837)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x133836)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd9dac248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13ee76282)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x125643274)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c828)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x156ea6290)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3946a8c5)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1288a0)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14968b514)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e604be)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xffdf83ee)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14c868)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 47 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023e440879)) (.fork (leaf 0x14224446889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xdfdb824c)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x144e82286)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xc357f2fc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12ce52278)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfadee25c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15deb4294)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb2d5e2ba)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1388c0)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14f69728c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd259d338)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1408d0)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x16ced229c)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2444788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10de14426)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdcdb224a)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x141e7c284)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xbfd782ee)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x128e4a276)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12d8aa)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x15a6ad292)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a8d3)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe7dc8250)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14c691520)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xced96242)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x102dfe3fa)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x14d86a)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 48 5 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16626c49883) (leaf 0x2b9))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11361f26a)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe2dbe37a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x144858)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc758723e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130e5a27a)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x12f82e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x160eba296)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12163b272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd5da4346)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13be70280)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x108e0a264)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x19224444809) (leaf 0x173ee02a0)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x10ce12422)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdbdb024a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda19431845) (leaf 0x1428d4)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbdd742e6)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x126e46274)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf4de2258)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1498e2)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668cb)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762744c)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe6dc6250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14b68f28a)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x121892)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134e624c2)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x101dfc260)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x1656c3298)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1a228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x111e1c268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12781e)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x145e84286)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x11f80e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13d8ca)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfbdf03de)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15eeb6294)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb4d62234)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f637270)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xed5d3254)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x150e9a28c)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd45a1246)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13ae6e280)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x107607262)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1706d929e)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x20238440861)) (.fork (leaf 0x12223c46889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x142e7e284)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11e80c)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13c848)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf8dea25a)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14a8e4)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xb0d5a2b2)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b62f26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe95cb252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x14d693524)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd0d9a244)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x137e684ce)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1696cb594)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x63e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x114621440)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xe3dc037e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x148689510)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x132e5e27c)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xfedf63ea)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x161ebc296)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb8d6a236)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12363f272)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf0dda256)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x148860)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13d673282)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x109e0c416)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1776e75cc)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 50 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xba15426845)) (.fork (leaf 0x19a2444688b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10c611266)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12589a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13f6774ec)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbcd722e2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x125e44274)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3de0258)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x157ea8290)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c678c7)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x116e2626c)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe65c5250)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x149e8c516)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xcbd9031e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1346614c0)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x130830)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x164ec2298)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1a224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11161b268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe05b9370)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x145683286)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xc4581300)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12de54278)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15e6b5294)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x11a804)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11e635270)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14fe9828c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x123816)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13a66d280)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x106605262)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14f8ee)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xea1cc2a853)) (.fork (leaf 0x19e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10e615428)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xdd5b324a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14267d284)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc0d7a2f2)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129e4c276)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf7de825a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15b6af292)) (leaf 0x2023e470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac728e3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x129822)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14ce92522)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x122814)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x168eca592)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2644a893) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x113e2043e)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x147e88288)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc7d8830e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e84c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfe5f525e)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1616bb296)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb7d68236)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12263d272)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12b8a6)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x10c16f) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x124818)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd619431843) (leaf 0x141852)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x19226444809) (leaf 0x176ee62a2)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xda1ac2684b)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x10d613424)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdc5b124a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14167b284)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11d88a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13b8c6)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf5de4258)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x159eac292)) (leaf 0x1f636c5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c678cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe75c7250)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14be9051e)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xcdd94242)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1025fd3f8)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x165ec4298)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13583a)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe25bd24e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x146685286)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc658523e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12fe5827a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xfcdf225c)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14b866)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb5d64234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x139842)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee5d5254)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1478de)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xd55a3246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13b66f280)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x132834)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1508f0)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 36 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf61cc35863)) (.fork (leaf 0x16224447889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdf5b724c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1438d6)) (leaf 0x1f63bc758ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc2d7e23c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12be50278)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12e82c)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15d6b3294)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11c63126e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea5cd252)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1468dc)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xd1d9c244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1386694d0)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1318b2)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14e8ec)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba354668c5)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11562326a)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe45c1380)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x148e8a512)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc9d8c240)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f4bc)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xff5f73ec)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1626bd296)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13a8c4)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc256)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x155ea4290)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd8daa248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13de744e6)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x10a60d418)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x15623445883) (leaf 0x1528f4)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 50 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 47 3 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de42978d31096634926f5cd2f0942131424e4de9830a20040bf4de7854a0a846934de582821ea26f1c54b09fe15b26f0c5570ab21f126efc5ef108e17ca6eec5ff0bf234a26edc7af079205a4091817a9bb3172c3a585ea9baf1ec420585ff0bb9373e32e8dce9bab1a3c34487c49ba709841318d229ba334143298dcf8cc234a26e6c1f71a45372e02d85169b93032c0668d269b8f1dbc3af839e9b8b0edc1cb4dc38b0a1bec3684dc1872e36fe12f825d1a4534163d9864f1a0a194a6dec7a30596017c0574dbb84ae09546914db9846608e46934db7985630ea6bacd7514f536d66ba8a789b6735d453b4db19aea29d26d7cd7514e535966b2898e9b5b35944c64dab9aca262a6d4cd651311369e6b289869aaf355c4c04da59aae25fa6d1cd5712f936866ab897a9b3f355c4bc4d499a92258a6cecd4912c1366e6a4895e9b3335244ae4d979a92256a6cacd551201364e6aa88fe9b23355447e4d8f9aaa23ea6c6cd6111bd356e6ad88ce9b17356c4664d5d9aba23026a8cd5d117d359e4588d671aa2228a6c4cd67113d361e3ce840e9b0b1e6c0774d8383ae16343da4d818b3a1baa6bfc2e9017935f624884930f8935ee3da85830df61b4a6bcc0c10f4935de546859f151d35d65378d3114e135ce4b284ad12cd35c629d853d0a7e150469486170c321f126b7c13f0f5135b63cf8d5301ed35ae02c805498af1ec410e8c57044935363a586f49a8f112c03587ac9a93255c69789589aaf25d44bb8d538f5203d43d684b50f6d353e4b287f312cd352e4c889931ab3047c3d44d65930634dc4c24d5f925602e44964d699ad224f4495892d1abe35a46b18d55127a35944788901122635a449f891b1249357e48287ed120d3596496892b11ce1f944744d699ad235946aa89031ac623d46af88e51ab623546ac8d4b1a9e354c6ab8d491a8e30e461b88649a8f351c4394d499a9222026abcd571115354e6a988989a9f353c4544d4b9a9622e26accd59118d35966aa8d631ac2356c6ae891712322414483890111e223cc47388e911c2233c4608d651aa2353445088a3113a224465d888e9acb22c445588ad017635926b4c91b1251359e6b3888d1a56223a6b3cd4d1121359623987a49aab23dc69a88f89ac735846af88e29ac335846b18d551aa2353445988b5115a2284451889d112232e44474d639aba230a6b0cd5b11a1357e6af8d5d1ab223126afcd5b11a5357645d8d331179356e4648d2d119535666a58d55116d352e6a78d4b114d353e6a98d4f112d354e6ab8d531111355e6ab8d59186e30d44314d599a8e21c26abcd4910fd35566a58d511149352e6a78d4b1129353e6a98d4f110d354e6a98d55186a30cc4304d559a8e21ba6a9cd4910f935466a58d4d1125352e6a78d4b1109353e6a78d51186630c442f4d519a8e21b26a7cd4910f535366a588831a9a353c6178c2d10b5353e6a388689a9b352443b4d4b9a9635346188c2f10b935366a3886a9a9721e46a4c79f10e9351e3cd88669a8b0024413800a9a870024412800a9a830024411800a9a7f0024410800a9a7b002440d800a9a770024402800a9a7300143ea80069a6f00143e980069a6b00143e880069a6700143e780069a6300043e680029a5f00043e580029a5b00043e480029a5700043e380029a531e843ce87c09a4f1e7c3cd87be9a4b1e743d087bc9a471e6c3cf87ba9a43002c3cc80089a3f002c3cb80089a3b002c3ca80089a371e4c0054d198f22002a68bc781001534563bf800a9a271df40054d118ea6002a687c75100153436358800a9a1716ac0034d098b52001a683c5a7000d34162d280069a07168c0034d018b42001a67fc571000533f62b7800299f715ac0054cf98982001a67bc4bf000d33d625e800699e712ec0034cf18972001a677c4b7000d33b624d800299d712640014ce9892e000a673c45b000d339622c800699c7115c0034ce188aa001a66fc453000d3376228800699b7113c0034cd9889a001a66bc43300053356218800299a710b40034cd18856001a667c429000d33362138006999710940034cc98846001a663c421000d331620f8006998710740034cc18836001a65fc401000532f61ff800299770ff40014cb987f6000a65bc00707f2001265ac00707ee0012659c00707ea0012658c00707e60012657c00707e20012656c00707de0012655c00307da0002654c00307d60002653c00307d20002652c00307ce0002651c00307ca0002650c00307c6000264fc00907c2002a64ec3dd0011326e1ed800899330f5c0044c97877a002264ac3bb0011324e1c0800899230dfc0044c8f86fa0022646c37b0011322e1bc800899130bc40044c8785de0022642c1e90009320e0f38004990307940024c7f83c6001263ec1bb000131ee0dc800098f306d40044c778366002263ac103000931ce080800498e303fc0024c6f81fa0012636c0fb000931ae071800098d303840004c6781be0002632c0770009318e03a800498c301cc0024c5f80e2001262ec06f0009316e036800498b3014c0004c57809e001262ac0250001314e0028023000d31460028021000d313e002801f000d3136002801d000d312e002801b000d31260028019000d311e00080170005311600080150005310e0008013000531060008011000530fe000800f000530f6000800d0005) (q (ReplayFast.packedGroup 6 0x1ec279dc5dd0f613ce63ad87b89e6f145c3d54f358d9a1ed2799c0bf0f493cc605e87a49e5f0e643dc4f2d83021eba795c1830f5d37a66f487ae9e53120c3d24f279a5a10d2792c47d0f493c8e24287a49e4311fc3d24f1f89021e926a2cd4507bd3b863da873f190639e26adc03b00721ec420687a69b37366c6ad894b129a250c4a0891b0f46034c3d2892b1262247c7708f0d920a118c4834d5b9ab624ac78687a31236247c77089050106241a78ec2991bce0a8c14f815902ba1f0a78dc1290f4d3c6610082051a453c5e17c8d229e2b35141e383de9e27030c3d24f118cd219bc3e24edd9dba22ba6adcd5b1269382e7058c029e1f382c6004f0d9ab624da768ced111b53b3676688ea9e131eac21d8f089e17176c3d84f098f5614fc28d4f0797ca1d345f34f0595c208ec5714f039432150c50d4f018f5614f4252851e9dff2ccc3318b3498ff1ec410e8c7f043d3bf652a8d5f14a53bee5138a291432286c506880314093be6570860115c53bde33587c49deb14bc3d64ef384421ec2778c74f0f6d3bbe3d882250fb20882741ce8308321e92776c7b304920af413a4ec19bba3b046944eeb828a1ea2774c65f0cb61f12773c7b503a60eac1934ee586e204241a14ee3881217626b3c4c5099234926afcd5f1ace06ac3d44d678aca1e926afc7af033e069c3d685690f4935563d7818d1c99358e3d7818d02fa35860b581691a4535a669584029b270a4c58f4d958f6216cc39785e098fb1eac28f88370a3531ae6358c7d1a4535263d684b10a7a14ca6abc6250c4234926b2c7a51af21f8c0634d4f85460a7c3e14edf9dbe353c6b28d571b3a25cc6a48d951b2635a46b08d631aaa254c4a08955120a246c6af89051282235c04b87a29abf237c4798d5f120e24144a1894111ce23a405b84690f49357e48088ef11fe24544928d5f1271364e6c9890f1236248a6cac91b1b2a249449d8d6912a9353e6a5899c9dbf26c44d78edf133e353c4d04edf9b3a25bc6d28dad1abb352c4cd4d9d9b3a35746ad893b1dbe36544934d5d92a2356c49a892b125a253c4a187ef1281356e76f891b12453b866c8890a9dbf36446c989109b23364476f8ee11ab6357476e8d669dc33b4446e4edf9d9a23b276ecedd0f4a22ac20c88ac9dbb22ac74188ac9db7298469d8a629db32a6c69c8a9c9daf2aa42e88aaa9d273a4c3d28b6f05da2db2749cb6d0d5a2dba76aced51d261ed45ef874117b93b563d88ed51d261ed45ee874317bd3b563d38bdd06ce2f7a749cbdd1cde2f7a705ce0b17fe320c5fe4e0b8f6a382c5ff8e9317f9382e70587b89b1b306c6a18c1c9da7308c6a28c249b2b364c48a8d951d9a358c4784d939b263b4c7688d8c9da73b344774ed191ae1eac46c8def0f45352e4c88d4b0f5e132c4c94d779aee1eda767c4ab0a2d3b364738d4711d13b2e56d8aef15e22b845718ad510262b32764c7b30496071413a4c6f8f5204fc63781409d8f34a4762cd351a4d3b0e0ef820103793b062c085e09d7f3a4c3ab83a09d7b14fc29e8ddc9d6734c40fa8eb29d7718343e24eb98bd617d420a8ea91a5218143e24eb78bea17bc68084151a513aa63018ea89d6b1d1c39587289d67071c0de4eb18a3a1eaa757c4ab0a393ab638586f49d572f0c1968bc49d5318246944ea78e621ca2752c5b31d471cbc3944ea1848a3a7e30087b09d3b1ed436988430da933763d28cdd19ca11fa74dc64d0f653a6628a87aa9d2f091c1208d269d2b2ccc59a8e370ce21eca749c3ad19061ed2748c39d0f713a3e3d3811306aa04aa746c6bb0d7a3492745c4f10f4d3a266ac84c70f5d320e3b687aa98af1ec41128c570f6a0cac1938c8318ea349a743c34706a21f0a742c5c30b923492741c04d0f513a0604280871a4539fe18082ff1a4539f61a483530f85336e3d2848119b611f273dc64f0f6539e636787b49cef1cd439887390f6a074c10e4e7597861bfc5e24e738cda19cc6944e7190621a1a737c3630e6e1ec2736c7af034239ae0828de89cd30e2c1c38df69c2709347094e678d3a1a9c3e24e658a0213f43e24e638b6e3492730cc050772301a705cbfd17fe382c3b087b29cbf1fd40a14e5d80521e8a72dc6c30d82349272cc5b90bb1395e4e689e29cab110429a4e539056121a728c0c50f49393e32a87b29c9b05f43d74e4b905e14ca724c32f0f85391e37788470de539166ff85da9c87336466f84829c832fb469f8bee9c7f1ffc0be4e3d8f5e06747014e3b85ea0e8271cc5b10d0d38de59982a7166938d65e18bc50e161c346944e339a52160432a4e31849a0e726a3c0691a8e1e92717cb05163538b65bd8d3d16f938866048e209c571e940d080c09c53205c1cf4e278a721eb2712c2f50731388e3db859919fe386a703ce07182538867038c109c1f383c3d94e1f8df21bdc3e24e1d87560e8270dc6f10f6d38663d6816d1c2e1eaa70ac1d91c29385e29e85389c2b162c3da4e1387560e6a708c4a71a51383e138880904e5383642c87289c172ff41d88bfe9c13199c3e24e07981a35046074e0589661eda701c7af02ca37da700c1470f5137fe2fd85fd0f8937f62cf87b69bf717b442585ea9bf305fc3d74dd19ba21eca6fbc17b0f5d37d60c287ae9be70e6c3dc4df183e607b46914def80be10f43d94dcd83fa37326f6c16b02ca05a40b687ad1a46) (ReplayFast.packedGroup 6 0x379a7aecf5d0fee3c6a822c149029a349a821c09505c60ae2820c19d031a04140c3503f99060ec43da503d805a04847b9503b85a21a6c3d95039840e08246915037a06e1a4416687b2a06f1a543d84d839b0616243d8503596822d0c71b8b2716122c4a819c7b30d1a39ea818cb9f177140be5cf8bb29da32e3c5b18ed0a05b2ce45a6502b9fd22ca27efcb0f16513f8e5878b229fcb2b9c57e4fe79dae2b426d8cabd15a13b6655e8ad69db73b6c76c4daf943e28d26d5ca1f14753f864fa8a089fd727d45074d979b2e278a6a5cd4b137d3fce4d289be9feb352c4dc4ff1934a26e27fbce931fee2ed2749ce931fe23fd45c84e939d262e827f8cff11da23fcc5b24ff19fde3fc45a74fef9fda3fbc59d4fed9fd23fb45924fe99fd23fac5884fe99dfa3fa457f4efd9aee3bf45744d779dae35dc5694ed79dae3f846d58daf15093b5e76b8abe9fc33f846d88fe714953f867f08fe5146d3f867f08fe314413f8676e8fe114153b7676e8fdf13ed3b766cb8edd13c9365e6cf8d97139d378e2ab8d3b1bc613fc6ee85490ad9367e6a58d9f137535ae6968c431b7635aa6a5cda71a96269a705c5571a76378a763c2470c0e18441208ec69b1b1abc2084ed5836206ba766c3d501e136966d289311d9a3b544a44da79b4a369c6c689329c8339047054ffd9c823ff27fdcffb1ff940a65e08bd0a04f2efc5e8502597822f3a811cbbf179d40865cb8baca03f2e5c5d5501d96b2354280dcb31168d40665978b46a02f2cc45a25015965e2d12809cb05163940465838b1aa01f2b74579500d95be2bca805cadf15e940266cc8ac89aeb28fc6ba5007948235d2802ca171455400e50a8a2a9b3b285c5164d9b93da280276fcedf13b5364676f89d89b4b36946c8890c9b4b24244904db7982a36da6d6cc151831400680089c29abb40044e04edfa0023b7c4e24da99b5226a2800d0011aba36b46d28d9b1b3a25c2800cda913593ffe6d489aa9b6f305c6db4e079816381a705cbfb1c153ff65fc8e0a9e1f2fdc7874e4197b639027fdcbd91c8136265eb8d889ff32f546c44ff7973a3a4e7fa8b8c9aa32dac6a84d8b96d2362a716cb671c5a3a4c5ba4e2d9c5a2e0a7facff31fea2d847498b709feb38b45bf4ff396963fc659b8fef96423fb65868feb95f63fa65728efd959e35de76b8aba9b332a2c6cc4da1951236826d1ca871b453b665418daa9daf36bc76b8ed9150235dc5484ed99db22a7a76bced7155935d65288d749b6b293c6da4db3949a36ca76dca491b6136be7f38daf1db6291c77e8a569db73b6c5324fe794663f9650e8fe3940e3f864f98fdf93c23b764e58d97936e367e6a589a29b4f251c7664d4b9daa352c6d38d9f12d225146cb4d4b9a96265276ac92f1b1b242448e4d8f913a363a769c89b1b1d36de6db8ed31b1a3082769ced3185136de6db8ed51b1a307a76aced3184d39067208beb1daa2f8a720ce4117e536266c48be91daa2f826c4ce4117e135466a88e9316f135467168b869b17362c7498b769b1738b45c24ed19da23a4c5b94ed19c5a2e026cccd991da235dc54c4ed19db22a9a6ccced7156936866d08d991aee2a5a6ccced91549368676b8ab29b47368c6d08d771529368676c8aa29b473b5c5584dab9b56368c6bb8a929b473b645504dab9dae2aba6bacd751b563bf452f4dab9db629b26dacdb51b563bf452e4dab9db629aa6d9cdb31b563bf452d4dab9db629a26d8cdb11b563bf452c4dab9db6299a6d4cda91b56366c4b68da29b53352c4cc4ecd9d9a36a46d08d9912d53b366a589969b1f363c7668ed11b1635446c48edc9fbb12bc3d54fdb9ab61e8a7eccb5f16ba3f645ae82cd16bd3f6634887b29d771ab417687a49d7314ec29f85410a7a3ae42ca8d29082a17bc7548eba9b831ee41db8dc09def2ccc59a8e951ded3ab63db85951d593f5e69885c10b3215ca761cd311d8538ee3dc83ab1c75384e3dc824d0756384c40083a09fab34b402c824f00a938660b28e189a9b1edc0f08d4c98cb357c0d64c5b98c6316c14b4c5d98ba319414b4fd38f5e39343fd81809fa31eac28f882d0a393f3e3dc83a110020e6a721ce430f493f3669a80789f970e7c3dc4fc9872e1ee27e3c3a10f713f1629b87ac9f8714cc3d64fc18a361eaa7dfc5190f553ef628f87aa9f7714d43d64fb98a621eb27dbcd3b0ad93ed613687b29f6734c42b94fb19a7e1d527d7c6d10f693eb637687b69f571bd43db4d419a821e0a7d4cd390b593e9e37587b69f4b1bcc3db4d439a860f627d1c0b30f453e8669a845c9f3f19443d94f9d9a6206f27cdc6530f653e66699842e9f2f34f43594f958bc21ec27c9c5df0f613e4619387b49f1f34bc0724f8d84d61eca7c5c26f0f653e2613887b29f0f09d43d94f859a7a0bca7c1c2730f653e0669b84c29eff34b402a4f7d815a1e8a7bdc0b50f453de605787a29eef02c43d14f75843a1ec27b9cd2b004d3dc60a187a89edf086c3d84f6d9a7207aa7b5c32b0f693da619287b49ecf0ca43da4f659a7e0e0a7b1c1310f4d3d8609587a69ebf34cc0284f5d824e1e9a7adc12d0f4d3d6609787a69eaf34bc24e4f559a7606da7a9c2250f613d4611187b09e9f087c3d84f4d8da61ed27a5c6d50f693d2627987a69e8f13b43d34f4589ea1e9a7a1c5d70f613d0627787a69e7f1b5c3da4f3d8bb2))) (q (q (ReplayFast.packedGroup 6 0x2e4a70ad1011729360e6c18e150f65467608b811b1a45466e77d89ef13f146662a8854f1a51465e3db8d2920a6165470d51958f4e06340898f1aa2171664885519395c23b1c57151918f6208e40198f509bdf37bc3d5518f83ea07ec691518d8f660afc707518b8f662c2c71b911ea3131ebc08e9187833a3caa8b4cbc322d22f128c2ced321ba26d46cb5183a06e0b043435181846a08dc3e1517f882610146b44df58a1214343d68167033a37d28becf0515aa45ee55b8ac0a2f33ee441e8ef4a2ef16bc2da8d24a2eb142c3d54edf8a7e11047e151738b661ca281dc57d1cf1364686e8d91207626cc6b991731dbd40ee6ae8ede9ae744544cf5101971241d45c550dd92ca43744b28967220235cc3d5510181da1e9a86ec7b51fba259a783cf070f6d3b4e76987a2a1ff43fc3d990dd22021ec27ecc7a31fb240ec3d851739b5240028b8c45f088a3c9a8b7c7af00fe068488151598f5e046c3d3818d22b2440a8b6c19321e63cda8b5c11122a9397601f8e5d1ee545a638a87131a513dee16282cf0f85412e0a4904a98bb0b5c15c4e6d8f5e01fc736508ba22e422c6934c5b98b631747bd51679a8e112414b51659d761a9414e51639286034c4a0513fa27e3e928b0c0450d521e928afc2bf057145763d2915b88be118469251598f4e45540158137211937ae6928e5b096637aa8abc0a701423ed28aac02b1ee5333e6628ccf1e4132ee65d8cb91e49330e7948cc31e4941ae3da87b11a5241ac2c18d0b1f29454e3dc87771e71454672e803d1ee5453e1708ebb1bba43ec83650638f5614f4831514d8f5614f42548eb0a2971d048a4ce6f0f69451e3db87451a1e3eaa8a2cf0b1a063cf28a1c72f0f6945060178f729f3339947cc50e180c2438289fcd011f4d44f6246848b0f89337666c8cdca2771ebc0c681131bf144e620a87a903421e92869c7b11bba434c69450f98f62377487c51379602433e58c8b2b219d44d63d88ddd1a52160c7ca50f7a1ee3e52899c3450f8543663d7819d21b144c65de9029218e44be5e68baf176d44b62ba8fb299b3337c66c8f20a257271c0af89c8a25326d47f8512782724232892c7ab0a7e10ec72a51238f56155c29d8fd0a2430ebc6a1511f962644765938b3c9cab1eac7df88331f813af63d68ddd1d7a39526d2c91b1b49363e02e9044a1e7063487987aa9da73b4c6ad8d8ea237271c27d89c8a2331e9c08290baa22f1ecc02e82a51c1d44564e381511391444e59982b3166942ee3d38d27208a00c484650b1881642c485d50ef8f561e9c0c990ef094a33d47a251119b5a36da887c9f113f144362ff90ba99c306846fc4e73966639cc59a4ce799ce33847cd4e7b9c9e338c73d510b8af23eca884c20303fe348a883c5ef108a17c2882c4150bdd440e3d7818d020a37e2880ca7d1c2a29fa81dcb5d20762d7a87fca7d1b0629fa87ec19103161f0a79cc8591e7143ee75d82e31bbe10543d250cfa03640d480e8b55203e362c86750e58a76439287ccd291d82160487bc8291f25337666e8f9aa1eb12a437e8f34a1231eb429e90909b2b1ec42c38d94a1e712ac3d34eaf831a1e9c0c98eaf0f5543c66f78f78a1df1eac0c9818d1d6212943d350ed9286250406b80d91a4d43ae6798eb0a1cf439c3d250e99a52373c2c98658a1cf068479850e58a821f12871cb2b1681438602b8f7ea1bf2d045aa50dd94fa426c53f50db8f5e068486cc11d1bed435e024904c9e9333246608f20a1a31e9c86887a71e921eba645cc8b0f8543566ee8d290b2617d2869c5831e75332e7a08ccb1e8943464198e8aa19f408c5ca90c7219b2e9c865cbbb179543262ce874b0be9431e7fd8ff91c0e3c3c6d68e211b6d39b673687aea18b331c6688f209cdb063473650c38b2e15ec35d8fb2a18314fc69450bf83461f0a85ec20303fe35827a4cf471e92064c7448de8a1771ec4205873521733c2c41f8f3aa16f10e479350b59cf233cc79f50b38f5e37dc3fc8f2ca163334c74550af880e35a2856c7b10e5e42ae2c38e339e7a33347ca4dd18f6637446e7843b1c6542a63da872f0d6a4272853c34f1dc942961b48342a1471ebc0c5819b1bd140fe3b7903f0f65428679b8ce11d61427e307860b0f8942763da905320d5416e82d87aca137360c0ea87b29de33bc41b885eaa1330c4418f8fc6a12f15fc7eb5095999e3d1a849c7b106aa00dc7ba509189623f12820c1652081423e6a380651e4942363d38f610fe23d8a845c7b303a20a847c34c7f8f4e31fc8228f60a113161479a508781ba036c3e15085821e348a841c5770b1e3eca840c2e301020ae283fccdb1e3e33448294e479c8e1eda83ec4410a8e3ee283dcce519ce3eda83ccf9d1d8607842f55077881235a283ac6c50f6d41ce69b8de6a0e31ecc21c876b20671ecc2c39032a0df3bc41b8906c9c2f1eb42588e16a0db34a46ee85950be941ae3da8f3f1e96160c834c4a91a51419e7a58d071cf1419634586931c3d418e2548fbea0c31adc35c8d24a0bf15ec7d9505d8f5a416c3db4ec19d821ec282dc4410a7e416671388391f75415e2bc8fd6a0a31adc82850418116410282ac15302b2379a829c6fb0dfa34a272fc7a91cbe3792828c57d1fad3c5e17b8f16a09f07147ce504d805602240838f72a09703ac7ac4c6798d2319c7e4504983923e72823c149029a) (ReplayFast.packedGroup 6 0xae416182bb0f8549c63da8faf10823d2a937cd471bfa195c1748294a4db143c3d5526b829e052c3e152699ac248b47c7526797962cac5dd8b41247e4772932c9a11fe61e9c4e889d3222a26cc7f852638f5e022c0c68e3f8f5e38fc6fc52618f661a447cd525f8ef63e9a92ecd5f033a3eea92dcb3d167e3bfc58f8fe29c131994704502182aa05746f34da395d63c148d84d9d8f5e39343f58f2aa00b40146ce8a191436284450288031405385691683ab1f9d344e73c8d131e993c363d2892b1e1a3692839ccd1198e3c8a641d09d0f6a414c64188370ed63d346bd858b1a5241cc7c3507d8dc61eb470f90530dca41f280ed01d1c2935466a88e14a03f354480f4db39b66368a6aecd5d13a9400680089d69c2b38548104d999c2a2ea2716ce2d16722d4a6d0cda121fe366456552599b422b1a8cfcda1158938b6716919e9b172d5c6c5515da2ba06643d1515d8f4e156c3d551d5a3aa1ebc0468df90342457291accaf2469388e78c8d231e2e47a2877c18d21dd33fe67f85991c4620e47d552139952484a6c0cd810f6d412e82587a6a1e706340c990f31e893b7e76f87aca21716bc8855257831a064c8798f40a28707143d881cb0392450c7ca50fb85c243ea861c5b92185425e35b9096a0830f2c82050578c42415a81ec1fd2079387635f87b90d6a1b1470e87b49b87370c3da4d6b987a35aa653ccab194d49563038e970c2244028e2c333238947b68f687aea2d7021c8b552538a0e10dc21f8f26a17342e43d850518c4241426acd1751ab2154c6fb4ff39ffe3fca928cd5f0ac637a2927cc4f1892379a915c507245545e68bc87aca49b173c2e68d24a497161c3978f3ca4930d741ab87c2a48f32343e15245999234a2921ce7f1f3949062c387b09ce31a1c7388df9011a1e8a91fcb551b1548f683a86bf1e5d48d691a87b4a477046c91cc0491ee548de1b28d42a2a71ee430f875f0a12454a91ad05309523eba919c4a31ead484e652861d0b36484a79ccf390f7148c63bc87b6a45f329c692522d85f60bf469151fd8f5647f479b516d8f56156c25591fd22d947fe8ff87b4a45710e48f9522985ca0ae2653cca7194614146f55227811e024c69151b5a36a1e8a728c7a51e261f747285225a03a407a90acab91581484690892150f85488e59e9221a33e2d44716521f8e1e2f1290ec9c702c22722715c7a5009638aa90dc6450c8e39e290cccf71a51485e6288c4f21da1e8a86fcb2b21be362a90acae11d422b8a909ce8d0afa3eca908cae315c2090c907cef90f614836570881315c540b68168ed09cc716f4731520b8f723cbc40c8fcaa3b71ea408e91daa4130f343c787aea40f1e943548f249bb316746ec52058f4e3d8c3ed8f58a407034c3d1503fa07e1eaa6c0c74b1b01480608681111a4547fe25587311cf147f641e8e98a3f71eb45018f03141a288a6d3c7a31236369a8fccff9219b385486651f78d521e928fac6290c5634928f9c62b088e3c9a8f8c125187a07f401691e6a3df00b47ba5133869644ca77dca291df6280c50651ed9e561fa46fb51eba0a63e928f4c1df049641228f3cd231d023dca8f2c08f1efd39265e18bc51d5639228ccca192332286a8f1c7a7031a3d827a7c7b11de6201c7a751b7a36e12b43d34f7f80ca3dfa8f0c07b00fa348a8e2c3310f6e349c38591c4a3bf0b1c3e151dd9c2a2e9a8edc3711add47664038f88a3af1bfc3db51d588ce119469251d38f6607448e74f339e621f9c79951d1a06e1a347c44fdd8f6a3f7479a4d838532202c14b509ba136360c3d851cf8f663e1c3f08f8aa397472c3da4def9bde1e8a8e6c7a706aa471a8e5cfaf106a3cfa8e4cd33055e349a8e3c0371e3547166998d28a3871ec43da81d318ad47062cd8fb2a37f352469451bd8b6e417a8ddd0370d1a3ed28dccd5f1f8946de0768fdd0f6946d604184630f4946c65668aeb15da3be455c8db09c673e5471991b0a3671ec42c3872f1f2a42b48d8cd091a5145d68ba81670f5946be3d280cb00c63c4a630cf7918c23dda89dc7af079e022c89d50a5868a42926e2c7b902ca37128afc24901160b848af51ad9e3631c47b051ab8f4a3c7c4178f22a353033c06887c2990b32146934e258f720eac71251a782223c6a6d3cda51b4e458c49551a5882e41da8d1c7b50af63b8289bc7b11ede203c7a84f8d8f663e3440a8fb4a20334dc69451319b0645dc7d94f079e0e44c27eccf071fb244045788b0315d644da6d4d0dd136a1ea43d389a1222a36a44de89d0a19f3c1c7ec9101219d431e78390c69fef3f648808ed321fe43747fb501d9fb24072768d1011fb23b42749d0dd22023f6476990ff1d262ee2716cfd91c593ffe86e8ffe9db743fc76d4ed7a1ba43fc7698ed715ad368e87f8da29b4343fc6d05009a1fe40226aed0dd1ab9468686e8da89a973b4c86e8d4aa00343748004fe99da643fc86e8fe9164535de86e90ff1da635da7f3ced321ba43fc7f34fed9da643fc86e8fec9dfb3b4c86e90ff1dfa2bf27faced321ba3fd26cbd0dd1da6365a6cfd0dd1da6367a6d3d0dd1da6369a6d2d0dd1da6369276ed0dd1da63b745074d9b9b22366a815d0dd21fe3b4c8154ffb9e0e3fea720cf071c813ff67838ffc9b133c1c6c44ff99e0e3fe2810d1012041407e880901e9b173f646c54d519fb22d6c6a8519fa202)) (q (ReplayFast.packedGroup 6 0x1bf48bf841719b634a29aac7a3067645d48c487a8a6a714142838d24a6a31ec41608f74a69f161436c534d8f121ee29a5cf330f494c1674293049d9f1eac3b58ecea5d328649748a1aa6931e9435584491e514b969728fed163e3bfc8164f0f975e2e948178bb71e1d4b6658f92d8a13f2b8484f8ae2a68f1644896534584b60b048404f0f979a3c3a64acf6b1ece40fc64a4e9b8b0e3a6a9a1cd5f23d94cf699e87aaa68346a46b2533f9fb6321a99ec76b095647f2995c83926554ce699c8d60a677105c6ab53399a9a3e7299bc5c50d521a1a991d3230f6d4cd66b08fc8a66742b485453319aa646dc7c7532fa226349c996cb33055e2cd2995ccb1196a4c928e4cb33166a444c8e48e72a65332bc6599324a5bf1ed42c292de9a03340498a53278c2243ea992c7b720a63eac7238595096234a2991c7791b01339e69a8d289a0b34146738d289e7314243ba8f38a643105c8d5530ba61634a286ed0dd0f5d4c7e82d8d289fcf3f9c7f2531d96660aac59a531b8e0a1c243e253078f6e4c1c69251399bba44e298cc3a71a854c5e3609056a62b17c441585f49fdf2c5459350dd8312066c7954ed38c0e34a287fc61b0d461a1a779c7b1005e3dcc1148ef29da340b497291119c6e2c226a6cdfd0f6e386c41c8d4c9c4314fc29e90e50c0a34a2787cd891ffa3c3c7038e21222149fe6df8ec2a05f1edc5d78bb7205d491e7878e20990f3dd47798c87248d404612185f49cc30e8c1d387c29b4f40fc3b58f90a4db49b46d3527da4fa39848084f079cc23c1a972d27d24da4b9493f8ed121fe3b4c86e8fef16993f6693e8e611fb14616972926d2309433e73090cea18f39848634ff7a5ca49b493e927f1fed3a4e93e92e524da49fc7494fe5a4fa3f9276bd2e524da49fc76b5013a4fa404a717d27d1c5d352e9368d4a9fd349f493692e524fe3fa27f3d26d25ca3f9a7f6d27d25ca49b493f8fec9feb49b47fa4d97a4da4b946cb4d9fa4da367a6d2d26d1b49395e9728e569dbb4b949368edc9b234b946c889eb140140ae93e92e524da49fc8154e079cc2381a710ce611c414c4e93e8b00a6234b944f4530fa5ca279a986d27d16054c2e2ca906d105617c2984c46d08de17aa729ce531e514c1e72d84b31f4d4c163559303882e17aa7e0cc7d1f814c063dc83a307663f1a77ec7b70ef21ad42ce8faaa18314f4860528f81d23e3a7e0cfc11fa240fc9474c95a36e3cda645cf6719163e4464a8f669aef4b9493e926d1aee3f948108efca5ff00dc7be4fdd9a761f0a7d7d1b71f5e215c7ee52fd944a27c47f052fba2963d828e3c72f0f62452c39891c70f4d4be682a8eeaa15f104c8574dab9fc236ac6d952f38f4e00dc97952f7901a3dba97ac7b11a4e36e40df8f50a5e71e9c07492f186c23c6a977c731257d4bb66e692a69a8b0b9c6a252c38b0e4b0a975c7b106c23dba810d20d1599398673087b7180a1dec6034e619cc21eb26cdd2e513d2366a77dca131df5415682a90211a9d43ae67c90eaa5d3150c0b887aca5cf042c3d452e593ba45d44ef519b8f5a2814508919aa58b1ee49628fc8a5c747745dd52e18b82171c69251ef859647ba96fc7b50df63cfa842c11521094b766d892db9b5e3b6a96ccfe320594b5e50c816f143537d628687af011604140c68df4a5ab03ac7ad52d38b8a4b3a7d9cd2523ea3eca968cda724db24148da8906a52727ec5069292a2eb45d493687ae9c630edc71852cf8d5217da966d19f15b14b2e91f91f8a59316e42df8d24a58f1ed43978f3ea58b20747484f9f8f663a6c4298f9ea5871ecc3468e4ea583112432c52bf90a21ca295ece1b10923e928d3c7a70056469a880c2af0cda440295dcd5b006e3e4a7ded1b71f793a5e5708e9715c54ae65778ecb15c22b8c94a8ac10c0e466495bcdb3144628e295acae12567495457152b18a8a3e02957cfe11b5e3b6c6d1ced91b45318e7da8c631f0d36ce93f8db29db749fc76d4db5a4fe36d2803d27f200d35d693f8d749aef49fc6bb4fe7a4fe3f9a77ed27f1df94a1674185f0a2034404693514ba2964a143d852ad8f4a01fc0698f12a557076c7ce52a985961eca953cf17069a0d0a952ce83009245842f74f07975e1edc6cc8bbb1e0e40a45d190c7173639d45e54d8f9f0e3e240e68d8ea5470e941d4926aa54300c40b191e2a53f0ea46a1529d8f5e0f248c4529ba0ce33e46944c5f853a317c14a51399bbe44e4836501195822b6c765900b1606404458b9015165648945a09023247e433486352998f4e00dc8ca510f944e3bec781910e9c0b0edc70287aca3731e940258d649c7f37e471f91b8a1b31ec46ee8ec1081642e28c4c7af23121fa486c5297938e140c4e4529595c218445715293944a27bc7f05219999648647a252918f6e3e9c42a8faca05f2f1c5e48e75173640ba93dcbc3178a1c3493d528f9f2246de8db87aaa51b1a34943528ba06e1a3484952899a7234a263acc751ed54a1e3518e38a3bf0b4c8ef4f5789663d5a942ce6f06ce1ed439887a6a50706343d3876b22d94a063d282e5008e3dcc0518d78a4ff29148ae8a42a00340044da89bca4fb2be457b82510c4e1eca93dcbc3238a2f1293cc74b0f6d49de3da84ab0b0e3cd679a88551cf142263da876b0a7e14f482990891a5133b624784951a51335e66b8ced1a4949d62248cc2a4e7) (ReplayFast.packedGroup 6 0x4bac76d8da32626433c5e18bc506621c3488c8ec71a6a3ada779c16902d61ec46f88ef31ac24abe6df8f369b3b1ee43d78da9100205a40b587b1163e3674957918f268a1e8a957ca310f5627bc3dc87af02ca280c4008bf5163e49b4932930f13f247ec51c8db3255d36763dc87af02ca20048ba87ab13de28c45fa8a030f4a3c34932930f13f247ec51c8db3255e1ed43b587b70d6a1e9c97387b90f5e1ec438d867f0d0a4b7c3d1808b058200dc0c6925121e23ddc82d906319da36726d1cab91b461ec26cecd29082a46aa957cab9134246848008d9b262227f48028d7520123c0c5088a27147a36d48cf8ac115b6402c765930d20261edc3da8e7517321ec45d78bd31692433c9899361255d36a63d392e70f7248246d4937d0f4536a63dc92090f4e4b9c5fa87af0f6236a498787a3006e06346aa91ed1b3a021404391b524364234979922d0272370464e521b8f561e944d087a70f5e1e8c0c687b1157228c48d09001262227bc4fe89f91df628f46da919f16921c6c39092e71b3640146ba9009175e1edc58f8bd30f6a2e643b58e75266e1ea40ce813923f6481451c91b71b6639e490d863724f94e0e09c8c9ca6c326843d387a9136a44549b053818f4e0634978537f8f5e3a046aa51b1a62648348d8537d8f5e022c6aa537b95aa4db29bcc94301ba25029a0d3410f494dde5998b3505560ac43e14c65959a3be463252f18f4e00dc9784d019a1634029baca3d1b694d463d8803726a14dce9368ff0a6e327449875367a6ce3dd2779c0871de54dbe21c9170a6db2bac989536b806e478a9b4cd3719d94d9e1138f6ea6cb35f48295363845608b477753619fe2395a779c7b103e63bca9afcd5b006e3cf29aec1391ec145c62839170a67f08cc7b6527d966a2c2493e5357a35e2f129acc4b10dfa12a499cc53d1f014ace56c900b1c5e2ae458f8ac124fa2b545998b351fb219cc5708ad9201638bc55c87b1163e2b0493e8ad522264acc7ec51c59cae27ea643ce571fc144065998b352226440296ed2dd1fc937ae6d78edb1b624ad47f251018ce6440276acfe125b531de2c392c6993b327493c8c7698cb2b547ec52fd93f64bf263bcc8f18ee0dd46328ed506ed4bf650191fb141a4bf2896cbb716262e8c5939222990b28e46d94c5f853a317c6424f519ea21ec279bc1df1f393d467a987db1ea1432e81191dd2196431a8d7c3310666349a752c6b51d493ea66e790d51a52377442285811f513ab66c49111a0622f1a92dcb15164e496c8888b3ca69b1e2c9a65319832a3d82919c4b32465369e0318e50a07b011403e903ca0f3349420b8d68a2171b04885506f8f6a1dac85451558f6e12c43868faca0bb12947e8527fa4fe348a945c25b0582022c15c4f3380ce3cca8c4c7690eca1f12787cbbb20523c3a9aac7b50b0e1cbc3b58e78a69b4d343db87a306720cd419e833f067649e43d7878926aa1e9c0c687a906d60dbc8c4916f0f5a1e9494585c50d523dac85191031aaa49443d5813d22ea05a482e915520de35846df8caf1c2e3e7483c8da708e61ed498c93369ed7022c8da93369b4f1edc35a90531a994cce99987b4991736c47f250118af24702837c6a920dd46263d781652311410e12d82c120854d563d7934d0f6e1e8c19c8335067e0cec93c87270e3a1c8c9aa901123da05943d687ab191640fc3b58da71ed646dc3d48ead0f464d3439293550f0a1e1c80887af067e0cec8f687ab191620b419a83390f520dc40b287ad02d21edc19e92790d5245c475c8fc122ba46ba756c7a500fe45bc6f4915d1fa2332c860870b0b2a3ab42928e1a99174d343d7833f0f460cec80891ed0f5605943d681690f0e1e149aa87230e3a1c9c39287890f6e0ce419a833d24f244943d4836f06e2322c3548eb920de39548778439235d322e3d791ed02ca1eb489287ab02d21edc3d2807f22de37a4851915d032243bc6458eb11e6e332c7a084391a5242247ed8595225a37ac69584091b7e4c0464351af9bd2021c7408dbf1a6241e420b8dea99171e9403f87ab02ca1eb493c91b709563d9c3da8f9119160e2c06882dd1aca46bc02291c5267141be1b8906f082a377c3088ddd1ddd41be694906f0b2a3bbc9adc607262940469aa87230e4a1e243d7934d0f6e1e8c19c833d067649e4808903f0f52067409e81a10f5a1e9490586a926b605a43d5882d22e24d646f58d2b082e41e46b05011993a357c3c3878526aa1c8c38e87270e4a1e243d7934d0f6e1e8c19c8335067a0cec93c87a906d60dc40ce813d0342066c3d687a50d5240440b4817302ee1eac6538eb91caa10e49ab931926b24c049ad915b267e1a1c1d382d51a8540463d787a903421e941b886a9033a1eb43db819b06d632746af87870f0a4d54391871d0e4e1c943c4934d0f460ce419a833d067649e490587ab194e3ae472a843920214d6e0b48d3120ae35848f887b0a6b309746df8d2b23e237ac82b87b0a633096c9809273056a0b5c98c87c2a6ab1e2419c833b22ea4d5481f920aa6ab0cfc3d1833b22ea47b464e8d5f0e461c7439387250f121ebc9a687b706720cd419e92790f564d543d685050a0e482c3d4836b06e206840cd87a520231aa49ab83a707461f0c99f90570b321ec48088eeea67f34948ad841720ee4cfc6b453578f4a1aa43da92df095641447a58d2522b6)))) (q (q (q (ReplayFast.packedGroup 6 0x4e146af85612166387c0f692bd1e7e3d446a985210c6e08ec7008d4102a23ec46ea4d81a19216746c090730cb212c46e753858f5a45e479284b31bf332fc692527da4121ee276dc3ab241536ce35a87b5075636ec91e4dafa59240446924e579cae3faa79cc6a522b63bea931c48b1c3d36d60f68f369df721443434fdda63a3f7477b4f5b9eb21f5c7ad50b99ab642e2932d265261d4c4e5769312a6a30f2c9a852f38f4e063408692f29ed73dac5114df58f5226d488a8d76a283463c8a05369928625049b490ec99bb337433c8cdaa4db1cbc2c386b51b454d1616b87c29b371e2c6cd4f0d86be0e9c16181971a85366e3d587b71b361afc3d790751e1a1ee41e5825b1b8a1eb49a287a30b761ad43da86c30d821e9c0c6808b0f5245bc7e99103224e1e946ad936f22b6396c20b87211ad1366e3d387a30f5e0634786808b0f56366c8ba926d0f4e1ebc1e587b91bea1ea2936cfd30f51366e4d091a12002366c98889ef13fa40145188d7524da499498789f91df628f46da8da10f4e1e8c3d7818d1e1a022c9a28baf0f6e1eac58f83d30f5204148b78fd3220604e409e92630f4a357c9b087ad140647ec82d8fe11e063ce451c8daf1b663b6c2dd925915863b2c56d930d2016404c8268acd1df22b5493e931316322cac80d90351bf2449c01b8d5b156e36c47f2925b1b163544342936f0d1a442c5e9878917ea4e148a5871b1eb246dc7ab9078a70b42e46d185ff0b0e38d45cd90ca9bf316ec3d3818d0f6a1cbc2c3867b1b4541362dd90bd26a21a3482692af26671ed43b59332a7071e9c3d7818d022200ac84693831bf149f677c8aeaa27f43042918521227d327682d90911a513706397858709461b6290dc82f1a913ce63dc875f1e714b9e3bd8775219d449e3d3810502e6449a867c7b904b64b12786c78b268a1edc3d392790f5e1e243dc92091e1a0edc0b290cf0f5e1e243dc8f0d02ca48243d392e70f5206748f687a2a19f4bf43da92c504be097490087a323da06743d44f6b9e062812786c7890f7248243d793450b761a343db87ab0f4e49e43d68f0d0f4606343d4916f020a1e9488593370d52475473886c30a0a3d5c09c8f6b22e54bf63978cd78d6a4afa7b5d1b722963d62762cbc3178a38d419983311d893c364d091a12002366c98889ef13fa40145188d75140628443d587ad1e06289c51e8db51b421e243dc920917ea1ebc9a285bb0d1a2d245d787b7163e1e9c5e992e70e361c843d1818d1df2442c3d4916f0f4a3c3499b86a908c23dac9328cd71ce24944987936120b604e497e8fe1147236bc6d98edb24b22b0c8068ecb15b64c348098da30b0e1ed45cd908d006e356c55b90b91db217fc71a8fd89b471e9c9af8c79a11a326c3b587b49a7334e46764c9ba11a3d8c8db8e78a1671ebc8f68de9010e3582799cf330f4934063db85951a023eaa9adc59526b54d163c493449e571edc37d85951f5541a68348e9ca68b1e2c3dc93450f5a1ebc0b287a70f46482479581050f513cae3d7818d1e5606743d45197996e32c465a9196a23f447c91053458f164d1298cc14b26314bae6cc8bbaa6a30b840f7928a9b5343943508eb8a68b1e249a24c5f9bfa317a9a2c7af0f621e9c3dc934504b60f2c6d483610f46022c1608037031a4d447bb92eb03f607d46468c891ac24b148598c9b076631e473092370f8536760458037220604e48f14da98f5e1ee49a283cb1b521ec43db87a724f21ed435a87a3011606342e2872922964d440fd81f51ac23f4c3d4536395c2182c57153458f721e9c3d193451cda1ea29a2c7b9163e1eac4f78f0317ea4d143d187a70f620d849b18acd24121ebc0c680370b8a2d2455c89a1234240046cd931113fa40145188d7520122f4c3d2892b1e1a1aa43d48d9d24ca246c88a810502ca4c3c84691ad140627e409c814d265e3bec8fd8e71136a4d8451e8a39206e3f846da8db325d636bc8cf8ac11db62b647658da31b62402c986931320262c6480a8b2b168248fc6a88f072442496c7f28d7715c6090487652af82d605a46b0922d255d4d165a48da917ea1ee455c89a1234240046cd931113de27f48028a311aea40243d787ab1e062ebc3db8b1f24f22f4c3da8b990d6a39d495f914b268a05944008a031422289c51e8db5233e1e8c936936324ca2b349878ad913f2402c8fd8a0d14724ae46d9930d1582404c86793131b463b6c6d793611fc14d166d492790f6e1ed435a92bf22961ee43d892091b3b1ebc3d387a90f464d760828037031a4d748f652338a0a48ca6d4c7b90f5e1ec43d38da902d605a46ce8361268a463c9a887a29de72f2c8634c8f97862f14386833323254d163d387b9268a1e8c73687a89da72b8457192951da54d165a487a70f6236741b08ab914621eac78189a12342400498889ef13fa1ee43d78da902ca280c5088a27147a36d48cf880102d64b9c5fa8d9b200a35d48048baf0f6e2c7c93c8bd30f4a3c34932930f13f247ec51c8db315823b2c56d930d2016404c3d18037031a4e0484691ad27064d1464791b70f5e1e8c0c687b1006e1eac1b087b9100205a48ba92e724f21dac18983210b8a3bcc35487a9220639c40a580870d1e40dc3c38dbf25d648dc75c8fc726023efc64d8def0f8632247be53459bd22e6c04391b5245a171477987a926c21aa47f091831b5e) (ReplayFast.packedGroup 6 0x49b430d8b1f1656406c81a901f175e188c5fa87a914061eb491f91dd1e0e2eec91090291de6186c58f925b0f563c0c4f787a317862f141998331156e1e9c5189115134245bc876892b123635da674c7b10b761eac42986b50ed642b439785871e7a32f46ab850519d2370437d9053218210ec7df4c658f4617143d68a030f521c9c9cc8a310f4e4b44312862126c23b545e987ab222a26847f993712526321456191a1200227fc508910f26ea49647658adb1b224014803900b261a4c4c6328f050ed61edc35a8e7516922ebc3118bf50f72186c58f885322de4e743d28b990d523f6476c8ab90e5e161c8cb87850f0e1a049638cbd197e1be42f1907f0ac237fa632ca310f4e44544d092d11fe64dc49b09293190a2b0c8d0900113fe2844887937524b22f4c6c89005200e1e8c5668ad50f6e1ad42e287ab0ed639d45a48baf1d962b6c805930d0c462fd430d8b1f10a61e9c3d78105031a31943d3916f0f4a1aa401b87af031a17143d5876b0f6e1ad43118627020a0d849c0908d26ba46dc1898321027245d47e391030ef646d438d87850f0e3ae47df863108761b6499286f90dee36c2632cb9918ca3f649598b090c661c6c91a8da30292464a6d8c4151afa46aa989cb490c461ee43d493130f521ed49ce87a2a6271e9c3da83610c462fd430d8b1f0f5e041456685c515aa4c4c6d88ab9218e1aa49cd87a3029a4daa9cec7df0f4e0d843d792f326ba05ac6f892aea18f1e9c3d2916f0f454c4e5cd87b5175e1edc989926d1656406c81a90c6a7372e6c3da8baf0f6e31945e18bc51d8a1c34656906ca7331c9c6cd53978f5e022c8815395812a4e526cec7a70f5e04146ce5395834235629aec7a726ba1eba9c9d3611da94e4666891aaa6d74dac3d35241a4823cf29c7c5870bc54abe8b592aea71b3b54561538b83fe3cda9c4c7b10b6217947ca4c8f959a3be46454e218c0638827eecb3505623f727f2cc851d4727e48fd52c9a5923a8a863d225247e47747838bbb244240a492d90c71fca323c5e54ed594063b543d651f780fe47da9c3c2071c9d41e69b889f89c9f1ebc6b0937c9c67025c7c24e7b9cf638cc727506d9bba41b420a8dde9b172cf46c54dcf8e761bdc79f5321a6423492914c081245141ce92c8ad89bab2cfc6c551bd832e4a7a7bfcdbf1efd49fe73f927ea0c341848de8d249f63414c8308fa49deb1eb4820925f1bfa3bd46a3829aa57b1b8c71f51f7a36a47da8cbcd2520c239e62518e78a3ef47dc3434feb9fd63daa6dbd1ad1a4d381e7038db6a6571edc9959196a42747ec6424dd9928633b44a053679b4a3fc27a1cad91a372bbc98851878f5e04148c350879286421c4a05295a6da4c4c94a8db123324b6a76ac7ab13de3c0c76a504d8676366a6f6cab71885404e7628bca9b431edc3bc859d252149a65968b4098873b6477c936ca3af2f0c8eb8bc49b1f1ecc1658d8ea50302241019280988f311c6219268a3e3310461f91f0a00f401c6d04d759aea3682804d007201136b66ba90089c0f381c6d6530da61a404a936d30d16314c469868b169abb35749885001a0024c42987c9d3261d41063db877b07721eb2821c3cb2085385670a87b8a3df47bc3d84e319c621ee2950d2a10f4d48d66599234a26332a4655913099ff33fc3db518ba2ba15729b7c62526dd3c361e08f0ca4671ae49194faf9f5e1ed26c2d1b71b09496e92d918a9dd33ba42a687071a8134e64a189411a7243b298dd31b178935e66e48d789b371e2c6cd51538f6e12cc9914daf97964d5e9ab8bc29b031c145e24f6b9ed64a4a6cdcd9b0f4e1ea46c087a31b5e454c3d7819d031a04148208e6d24da37a28a9c7890f7136be6cd87ad1b5e454c3d5526d8f4a46d477d4daf8f6e366c3d387af0f4606346c087a9020a39b43d28daf24d94e0e3da872f0b0e39e26d7c7ad08921de423091b508be396c92892091b5e3f4c25991751de949b66cd87ad0f4e1e8c3d48e6d0f4a11243db87790f5e06346c081051df60f2c045937d220649448ba87ab0272416c8bc8fbb216e12cc29d92c924da36046cd87ad0f4e1e8c3d48e6d0f4a11243d781051df60f2c3d5937d22ea42dc3db8779031a022c92891790966416c881813d24f24e0c6f6904d260949b63da906f0e5e161c35a926d0ed6330c79f86970d32346c70f4efb8d1a1a9477d4f939f2621347a1522b8f5a12cc2828fc2a70b48b47974d819b021e243dc4d819b021ec43d387af0f5204143db8d9b24f20f2c3d1818d2082022c01b8e6d26fa37a43d687a502d205ac3d58d5f027204f489387790892463c8bc91e30f6a479c259914b0d6a34c495f86a522b64dbc9c2527d8d464322982c59d260936066c087a70f461ebc3d4927d033a04140b2920923d936063c487b8a4fb1e243d687b10f4e1ebc3d481050f6e366c3dc87a3031a00dc73687a50d4a49f46c086b50d861b043da91d51e721eac1b0922b206e4d9c7ba8e5b082e37626c0c7ab10a249f46cd87ad0f4e1ee43d487a31cda1e9422487b1006e1ebc0c687b70ef204146c091b522064944726912722f21ed4259921322b536063d387b90f521e8c73687a50f5a4dbc42887850f0e49f46cd84490d4a1edc3bc87b11df6460c6c086890f5a39b43d284490d4a1ec401b87af031a1edc3bc810524f21f7c9b3914b06c24afc3da876b2426)) (q (ReplayFast.packedGroup 6 0x1ebc6b0922721b5490e9218d229d9f3b3c3d551498e8645228e0c57b23813c3e6fe859d052d4cee3d280d105ba3c4a843cdef1f113b7676e8c84a6f32cfc9104ed1a0aa38028f0c7a523c2348c0228d64a4b7411c6c74c5798c6315a9a2c7ad0ac645e2887d0a121d634a2890c2cf224135c63d885b121b13df613382691ef94ae695c86131ae13b0e17f8ec29cd71ebc0c68e6a9f17348c6f89239a33a48e28ecc7b323b23e2a894cfff0f5226d44de9128a33727e48cd8a13221d4bfe3d1818d25fd44ee35185c50b3a17aa977ce8925dd3bc6692915b20ed3f36152806301963f3294cc1d304ed39be73787351eb131de63b87b498ff1e9c3d187b1006e318463f4f6ba36e45746ad84e31e353b769688fff137a4dc44fd8edd1ed61eaa98cd3190f4d4c4e15f92289dab1e948299365082a3c7a7eecfdd1665369e3d280cb1b4d4c6e98d8bc29eb73d6c3d34c8f956e323a838c7b30c4a41c2881c59920bd36363d58439267944ae4e389c90f5244ac6c6539b9a8e11e4798538d9bce473a6cec2991d7617aa96ac7a71bce411c96a512186be44828bdc4d509a63cf293bd2770f694ae687286151ae14abe3d8873f248131d663a8f909c8b1ec42d98e449b0f357c6c3516b80fa3dca847d08f1fa94e2e12c938aa3170d1c11b8eee9b87370c6944ecf88723b3a67dd11b252e34a285fc19b217d3f168728fc4a0f326f483c50aba1561ec293bc76b24ed3d4e22487ac99eb1eac2528f4519ea3f42708c7b520a63d2c96f8e109d0f46047438f52a6bb48647a552778f6a1cfc93b51c7823a0f3c1a14d8d82ae349a771c7b10b7a3b8a623c0e701e6311a825c121209546563d882310b62180487bd0f70f61361e6a98d6ea25344a46b993709e671e9402581a91e6547563d882310b6218047ca521fa43e2f0a9c9c7b5094e1bf47a64fd9882e41da765d17f1a494b261da87c2a2df1ec442986251aae398c77153658dee1be49b251fb876a35129a6c76b232d48ce3468e630d0d4e661aa8ee4a2533fcc894930e9af31e946378d789e671e941748f329b0336045e1504b8232348a7f5c9ef13f23fac3d54e1b9f5620e470d4f43a33e3d0a995c7b70d6a4caa82cd0590f59319693c878b18ca48243db904b0f6a1ad43d587ad273248cc73a8b99269a28c43d387a9222a26849688ff326e2280c8d0900113fe2844887937513de27e48fd8c8524b236448029007175e188c30d862517ea2c7c8b7837117a64b243d88ab90d063c145608b49201a3b2c56d930d1fb24e4c76c516f8f46412c3da87b70d6a1eb4995934d0c4a1eac9cc9233249a355c310876b18ca189c3d387a90f5e04140c6916f23aa1e943548417235617ac6b485ef1bfa356c66490c11b0e1ec497e9383066a46dc8ca4d879992356c3d387af031a04142ea8d871b1a157c8e387a70f5e06340828339067a3a3c7ce81392165471e95f914b0e5a471c9ae91b722ea3ac467d918aa0971e8c9a68c650c4e1e9c3d487af020a412c3ef822d22d64abc6aa91ed010a04ec916928f1e6e4dfa825c7a927321edc9a6904b0d062d243d3916f0f4a1aa42e287af031a186c58f862317ea2f4c6328627146244544d092d11fe64dc43d68a03234240044ff8a11221e4dd43d589ef13f247ec6429259141a36448029007020a2b3456c900b257228c43d3911513423fcc9b887ad1406468480089ff1422443c9ba87ab13de27e48fd8c8524b236448029007159a2b64805916f0f4a1aa43d78105031a42ec5e987b725fa3be4577930d22f628c43d3911513423fcc9b887ad1406468480089ff1422443c9ba87ab13de27e48fd8c8524b22b3456c916f0f4a1ebc08283611b3a4dac5a4814d26c24e349cd517ba2f64e6a95cc7b115720d849ae9381006e4ae45609175236e449c986910321664d848da82fb1daa4c4c3c287870ed648cc35a83211d723efc6ab8fcf0876105c3bd85ef2356334499250bb989642ea825c3350f4e1ea43d781050f46063482587b70f5a0dc48b790bb265e24ac5189115134231949688ff326e2280c8d0900113fe284488793750f5627bc4fc91fb190a49646c89005200e2b3456c900b12360cf419c836f06d64d343138a0d1e062ebc9cc86230c362fd49808b1f25321ec455b8ef925722b049868ad5202a4db49368b2b206a3bc43d78f0d2276022c0cd934524e53bc65a4923f1aa23bc44da819b02724d848468ed5191e496c9108ed112824de484380a526753b466cc8ed11e1d3bc69cc87b718ca4d3494c87b10f4e1ea43d1916f0f4a0dc435485c50f5a0cd43d78105031a412c19e83390c4e47b485991751f3a1c8c6fe81db1a9a3bc48268cf3082e3d5c6ab533b9cc2350a94cc7a70f521e8c8b787a50d5217143d7818d066a0cf419c8627020a1eb49ae9299006e45d489391b721663e743918dfd1eae4cec778538784124e1a85dcc49189a42ea80dcaef261931963dc86232699366e5848fe29da33fa4768534da69a366a826c7af0f4e39b488c87a51a6a1aa48365399a732413431192090f7133a677c8ab8a5270524902539994621e9c3d4911513424b447f993710f5a280c8d0900113fe2844887937527324d849498c8524b23b545618ecb1b2240148038adb20164c344da872717a61edc67493990d063192674cce90f6a2e6c80d86831691406e3d88ab71886) (ReplayFast.packedGroup 6 0x1ec29f5c73f27d5478e08291e2995732ac9ed4c6d98da1ea278dc1f11e354ace02492b29e6f37c479b538790224e1a74dce9b0f65335e3a58cd6a30f461c3d74f758e5e3dd27edd1b71fb53c560d28f14a51f0bf49474fcb8ee63f2a7a9c1a11ea54ebe0f993ae9ca7394c3d253e788864f9a72cce590f6137ce6f987b8a53f0b2494f53c783ba4f1a808c5b920214c166519304a20716bc881518ba3161ec261fc117187d4fae25590530b0e1dac36c51c18b6e18a48e053e3a7c628c49f589ff1aea4dd44f7919a9abb4dd46ba5009a01226d46ae50099b2227bc4fe90052012466c96891289fff36947ff52958f5a280c7819294a7d736444ff9004a18f0d848634f3f84963cfa9f4c5fb1f2d486e90d930a991f323c3d84e27959a2b548d84fbd9bde3ef278bc7b103a647ba7c9cf930f613fde23a84730bd5474e3d982a123a53a4e7498ff7179146ee3d88f3b1e16426c8dd5085a10a3c5a733cdff1cce17d267cc5571f6d347668e8e1e9d371dac74d4cf199e233e4713538d8f6609349c64db78f4e07341aa8db69e83356c01b8f40a66b4cd43dc4cc7998e17aa9f3c43b0a7e19847d0533d8f5610ec99e51b1a3624db28f5d1eb0f6d39ee85a8e7aa46f0b4c0cb92369b8337bc21c92a9a55237029f2c6b51d4d4b063bc92c09c731aa471c53e3a0024b447ff53e1a2ba155479653df87a2381a901c943240625029eecb330cd62cd27f5c3930712476291cce811a463c640159238a497492c3d84f3da1363cf29b0c48d1f414a6e94d8e9c9cb31cbc2bd8e58a7934f243db4df39d22207c6f94ebb9d761aa49a55293a07e1d749054c6d8f4e31b4949500da0823a428fdc37323f53ece2cd8fb2a77732e49dd529f831e0f0c1b2929e99e709346918d6119e5402e805900d20422b62989d10926254996968926526c23faa626c7b3038231329edc6a90b324b842f54ff1a5a23fc29ecc5b321a94f5e18a83191eb54f5634f90e49b57032c03180c8989b314c626938d0f653b363da85830df64f02751c7af14623a8c6424d85937a4dc26b6cd6d1b0a3b3407c53c1a7821ed27f5c7ab13de3fac6428dab02ca28ba9e9cbc31cea0c1c3da53d18f66353c8e753cf83ee3e729e6c033226d33de3d881fd23dd4f1e6298c4d278d461e0b2918699df33bc67b8e469e6b3cd43da53b99db24ee29e5d27f17a54a565088a269eaf1cbc7ab537b959a3be49bd53b9a7724a52946d1b50c364a328cbc7b520e2465a673d29719cd3a3e3d3814d006a3a3a849c7b1010a3a046e681c521254f268298e1a9a3b34742459364a78f379c0e6933e9c531ee46e288191c513cfe0ef904ea39716cc83652f7a36e3d729cfc415273d42be85790a89eaf3d5c8a592f70f613ebe7d791cb1e7e452c7ae53a7a2960d5495f4cc7998e17d297bd2f71ee9398e6928e63274d4f162c18d28a787354c7004f75a2963d5c7ba53c19e7e20dc7a64edb9db61ee278dc34d06e20d0a636cc7118da38027edcfdb09ca3c6a776c1d31dd94efe0a4908c9ad3173c6b453bd8c0209043d853bb9942328c97086a30bd5422e3d983ab21153c1e3d9805d1e0d478e69390450062478a78fccdb1e3e3344694525ba4b63d829dcd02126d9466656a8da3a6da368c57152e9a5d246629dbc46d1bbd4d0e3d490471c013cde9168d231b7e071c79b52d7a36e128497852af88124aba8cccf0323321eb469992d71a4d47fe3da86b523fd4d169a2934322f14ce62529338a76b10ec7d050118d8240429d9c099012e3ed27e5c7b920821de47e581650f594ec622186610cb14c2e82d90911d7a4c2a7d6c7b70ef216747d653af810e00b491c4e018f523bac3ef8e00a75b359c72d92be99cf446c673912aa75737bc7c64e1b9c361eda742c74b1d0a1ca2751c1650f5627bc7514d438322350a9d4c7b70e963caa9aec7a70f6a12ac39890671ace4d72947c169251d4e9e8fa91c09b571eb45018f031b554e963dc8d611c494e8e0208d64a58707e48e351b3a3664b0a78ac2eb1e294e861b5836f0f853b9678c8ee4a73f17fc6ef4f179a463c5c94750c7829203ac09951058bfe4412920c7b10d1a4902833c7b509561cc483350f38e6243ca900c7af24023552792cfa523253d4e3d28d5f033a3d4c7924da3a6da4a543038ae0a3b7354c8ed5235813602747da4e05a0823814723531384a64c4a959ce8322c217aa964c3b32591311e3d380eb02923d6a76eccb51966458c6ec87a49bf71b8c36f8dfa9abb35744e39001234226844cf87fd13913a1e0f88e869de3398c7785197a32e1ed291ccc412471365e6cb8edc99eb33d43d3528b87964a2a982cca12609440e35b9102a3831adc8e0518b83e2462a61fcc3f188d4e660f89398a37b0b3c8de4dcf9b9e1ed287ad0f50f6947de04591f6a023187480852c3a5861eca714c7b91c523f227e6c05d1f99438612f816b010a4382890c19722413b0e12e8ec2a737357c9cd50d78406435a83fcc4d189244aa7d2cc53189e44aa7aecf5d0f4d3afe8208ebe9bdb37b43d853319e964cc47d24dc19b821eca65fd17520821d647e452c7998634a2955c1bf255537e6665910e99d733ac6fc539da1363ed26e0c1c51f693bce84d90f6a60b1d2c9825029a0ea0bd493c91729e0f0a947c44f578e621cbc3d380370f6133ce02c91e4a09b1e9c1aa936aa44f))) (q (q (ReplayFast.packedGroup 6 0xefc8de4e5d840a3972958c4a725613cfe0f68f3ea51f043494753af987a4eba8bed17d285d3fce9688ff29d3f091c74f4c5198a24c6a8b9c74b22e542c639a90b0a6e3331c6808d28a7371eb43bc939aa20f10249174fa99bba3ea466291069a97352c9b8506b9286250476e809726ca4e7285ad0b520d5368e9b68da328624da46404e7b8f622adc73d50c3a3ea430c6924f719ee237946a98d5f22f145ae0258121040a45aa87bc68b21ed42563d3840b2129480e5668ab924054e769ce8f4aa407480c88d8d76a887334c7a354418f62074c67b4dcb85ea1ed417f83011b95476614091d89b9740f46798d610f661dac6e5543f8f6e17143a5932b1e3e377aa1ecf3f27f950ee2f6884f0be13de613482670d1a161c7bc52c383f24b0c62e93a0a11f34ac20b908f1a4533d66658cf49ef34d7c7bc4d4386960ebc1678d429b570ba40258daaa7db26d49f651698f621cd46b84e518f6647840e491cf04f20a0472851e58f4a479403280a11e2545be317916e9afb1e9c0a581951935483e3718e669f333a549ee9101081617fc7cc521fa43e483c6be91689e872adc3d88acd1df23d0a6b8c7b10d1a35c2641c6a90f6a1cfc2d8939f190541a648d8ff49de71ecc12683ab23a641fc7d28ef3059e422a745cc531d16484a779c7b10b621ecc12689c720fe3e94673912b20aa4e342fc805d23a23bca73dcac126f53a36495891b1b3d41c63d887b520e21ecc2c3876b0d1a1cbc7468e791cf546f61a991bca6674ccc3d84e3b8f72093471d4e5793de395a888d02d22214b7e3da876b25be414c83452b189624ac26bfcd7f0f4950e69d78f36a513446c94b9288a86f267c7f85035963e40d27e2c31b061a3f1a81ad03520422caa974cb1f203240545958e3716125052640cd9f27dd4086805902124d94cb655c87b1159a2ccc59a932d190219b457092e8a17342ec3d887a722264cb49979101208a311c2ff908d229642e2882c7ad178a360471a85ff220a4c5435086e30dca3f1296ac7a7020a063496a5435936a3fc26ced13d1f413f9e5668d771df23f9aa17cacd20e650baa03cdb9280e349a787cf0f1b3947be8c791ee9d2f321c8d8d2db2361314624593b4a5f74bec64d51b195862b548d850c7831a00dc863525b8f661e9c01b925aa577426c95d4c5398a6314474b5433995a32bc7695431996a32dc7694c4b9892312c74b542f9a3633a4a0a5129a2521ec2944d289225550b69b790511a493b6655b8ded1db249b2a15d38d039a44aa9cdd41d273635229f5d12527d54b563d9824d059600dc1b08f8721764b526f5ce431f7d45a65e18bc5243e45a4388913ca42f26d448d87a31fe237d464392171dba37aa9dec91b0f464db46d18ae115c6321c9de860726d23fd2a14d23f21972fd4865538f8e5e1a349c75427a27a4ed2978c32125e1313e8c98c4f15c24ad41058f7f887614fc97b4dcb9cfe0c0403d8dcb1efd509637c86f722794f163db874b1df9453681f8f35229a42849e252b7a3ea4adaa11d13d1e5150063d3899f223650029dcd2db277150863d687752615507e7418d531ee14ade9298d249caf395c95b4e6f9cde4d7a9f8c9bd27e150763d687792121318e5e193d326ae0c14631509d995e32cc84e541ba1364f02798c44520b131663d282e52212024462c8f30a69b1ed42c3934ca73b4f0481f939ca8334ff4a0bc7b3059601647da517da0e645f2660cab919815056560940e9d17339c8e24cc19e4a466488d8c869e4b2ae43d88ad523324db47928c86998b33146608e8aa82733146608f46a82324b423d892aa81f4f6c9ff50df963e437a988d3c719cd447613c82811e6139e63da876b0c4a355c7468e78a5bb08fc89b53f59b9a0d0a7c3c7b303a60eac7c34fb58f66074c1d58fb49f7b1ecc3da836103a60eac7738fbd1f694bde3d5876b18fa395497b8fbe9aef461496d8ab90f62322c7928d7699032ccc59a9113190219cc33693f4a5d34ba496e5221a4422c7c88e517d9a3645f4988540d8b32331aa05c7a7069e311a89dc74b2275502690b912aa80f05340218f5ea80b0ecc1d28fce9e370bd478d4f958d921b2c7ca53f78f5e0f2c9fb5203a40635daa01cd5f0ac637da670c7af00fe3382907cbc30e222f1274bce97241d4c3680d9021261950069b38c86a7ff346c9889021a0422b529fed3af1a4539368ae85551c9939760928e5ca7f70f2417a8342a7f31ed425587670e7a3cd29d1c7a5019a4e8a7d8cfb10f6d4b46968930f136a3fc29fbc7af012a06846fb52b793de4adc3d54c85990e26d49b352b7a56e32147818a05190d4fd69748deaa5ef457497b4ea7a58a3f243da90751d4d33d667a90a1269f34a4829934ea7e7379c7c453f1a6e235cc6d253ef990e35cc8c24c71a09a31c48e65303a08a0aa4156926aa55f4abc3d852e199424b8498153ed9fe2321a6bfc04b1afd388671090c0a253161c3468f949aeb090c7c2505f8d4618ac32c52b18dfa13dc9585177a2ee417a99fc1cf267d36966d2930f136a4d9a6aecd911fc2401494a8d5ca15f16fc8574d4b9ffe352a988caf1262149b6578926ca61b2bc4986500b95de49b292cd25920154f6e92c8adaa33f467c8054c85944a3212800d00113f93f8680089fe9b2340046c85185a30a3f827f9d18513f54b469688ff29b4b36947f94e879d0e) (ReplayFast.packedGroup 6 0x1e94025837103220f2408e81a100fe46e48fd82e9014645ac8f38e7f03be0d0ca02823119224d0292bc78b0f5e51743d2807f0792436c0b581a1023a37a46ed87b324ae1ed41d5824d1ca202840519157039244726e5d223200538c65858d8b200638b47f18e31191d495e3db945d0f161ebc3d2807f0f6606846ed83c921b605ac08e8e030f5a45d46f4915d1cda1e9c255824d24ae1ec481e82cb1b9a372c6b087310e96413c0e28dfd0f4e12ac2e286b5265635349d594130be23334a2153aba182443c63e903f2755495ea2e87270f161ebca2e811d0f4a068403f83c91c061eb43db874b26561ad473687a70e7e1ecc12684ab21b645d46f4915d24ae332c6ad8409229a43047578c7d1bde447469882ff245e3afc21b9324a23b1ecc12687af0f4a01fc1e490db02d6068408e8de91bb6489c8f080451ee6029c1a08f89223a3f1a9ddc74b0f5a329c2d8915d0ef21a8c2ce93bb198e111c7808d49086e4f62675c5eb19d64a429ddc7310e9616748e08e631ace4eec92b4f019e0231f429f90d4a5db40f4976545d8f1251743da878b0f4a39b43d387af00fe42043db86b50e964bbc3c68e3ca7ff408c87191f8a1031e2c3d28e6d28ba1ed45cc8b0b0f6624b47ff899f1b4a3f843d781a100fe458c51887ad14064a546ae8f0326ea1edc8408e37237235fc9ff87a50f161ebc3da8e6d0f4e1cc408f8cd6a7ff37a405089ef123627e48c2921325b649645618e2f27b64ffc80b878d0f5e068403287b31cea2f4c8f6816926262d2491291bf02d21ecc71b8b0b21c649a458f8b13050a37b47f5943ca37f48fc8ee8ffb1c0e491c7fc8bcb175e4b8a6bdd15d0f4e1ed439884ab24ae332c3d687790f6a1ad439884ab1af6470420490c1245e4d4c63e8447086e46fa840d45d0f6a1edc35a8e750f1628c44968fff0f4a39b44cf8da51fc24a549ba87ad1e06357450187a717322f4c58587b30f5e06848b18ce90e9638bc977878d23da3a8c0b4816b13de50bc71b824d202e2ebc840891b230938c696d891b230942063d98e3716164b6c5618e27162649a480f90231ff6381c9238ff917964b8c91f8d8b16923f7c15f9081231e323aa2ec7b30f161ebc1d5878928ba05943c68e30a8bb1e2c518892d1ffe1e94736899f1b4a3f8494a93750f5a3c0c6ae8a030f66517412683ab23a61ebc0d0807f27462c7c3db8c451bd233cc02582e91b5646e46bf8d2722ae028c0328c3f0392479c1168d7899e7517458f878b146224b47ff87a51cda267c6d28fe1252a4dd46ae87b714061eb47818c4517a61e343d98e370f1628c449687a51cda267c6d287af034201fc6f489ef13f2484c5858fff1fc24a549ba942f21c62b346ae92591c5e40543d68f03140609341d5916323da05a40b58e5122ae028405381d30392246c7078ab719e64614560804525b6466488e8c8f162642647f18fdf1736513a72bce4926ae0b746d34e518f661e940d0807f1aca39440228e14988b1ecc12687af0f4a068403f93a31c6e0eac5e98b0b125a39b44cf8da50f4e28c408f8117023633cc62282fb03923854a0291cf271a0a041da827d1ca20a7c7d28d7f0e9641240678acd19d217444da8e2f27ca4d9c80a8b9b18ea471472b924922fa1ec455b90e30f1a2b0480f937b13de2c4c6438b2725b6362c6479459200551763c487b3049a1e2c3d787a5034201fca2e8de921ce012c6b28d7f014e02841428e0ea1cf1e2c3d787a5034201fca2e8de90f6e44ec7418d65014e0284707828504f6439a720cba51c0e3dc48978e40a8bb1e2c3d28e6d28ba1ebc3db87a70f621cd408f92090f66046c08b8dbb075645cc91e8e1d1ac2072414191cea8bb1e2c3d787a5034251749d7804b0f6609343d9941728923852a2ec7b3049a1edc89d8e830f66074c16583ab0f161e943d781a100fe3e1ca0b945d02360a0c70a545d9bd2455c6b251b19b4a27e43d68a0324263c0c8c291b0a8b7246c8c254599fc638b2a2bcb1321c65156593901da47e488c80e92eb28a7408c64050039736400aa28c91b0f4a458c4968b1513de480a774d1891dd21f127d9ce5b1f65513e7168d8b203e400a927c2c10756094c02e924f25313a7e74f85f4a3871ed41d591c29c17426c7d95419a75e1ecc6dd94189a43348489e8e0aa89b08f47c250cd975e43328a2c9c919ce13448a2544b973640647f1922526f2400aa24c7a505d20a4c9a54d739ae63612970cffb25c1511e9238e0698af373462b4fb58f660b2c7da5445806608e47b74d4b9b4a35cc6a550039746400a6f2d0152853438c912942899033fec5e592e19c82381a812c1c9239d47e67fd923f23f2381a720cff9248d47e68fc9246a597438c9659246a1f3436487c8717198d400e5cd9003225e3fe49238e071c822ebc8134ce9959a403c674919e9c5b2cf4716530f937a4c3a6cccd9920493dc66cc8bbca3bb47748125003a3ba2ef280ccb2b203136466c89002a00b36448024ffb97ea3fea7fecbf51ff9491e5fa92469e4f37bc7935105a0b64412825cc41187a412c3a592a51ee545361d5914ca87b37c4a1e50b1a1621ec29cece9d27393c3e6c18f0e9f673ecc6924e5f9cbe3dc28a0cc3d228145de6549176a3c7478c3d350c7820a431a776ceed0f654e3e2dd938ea80b0934a024ca399464b82655cca91955350e1e28d42a37b)) (q (ReplayFast.packedGroup 6 0x48b49808eff163e37243c587af14621e940d08e6d0f4e267ca2e807f13de1edc6b291ed02d22f4c6f4915d22ea4f844968da513f2380c909816b27c63ffc7f0919b26ea33a456690731bb61eb4501905d0f123bfc58f8b9b20862d247819163123646c48c2900b25b62b0c80c9035244a48fc3d2878b0f5e17143db874b1cda1e9c39a87290f0e1e1451881a1133e517403f89ef1aca47b40b48bd31bd245748ba93e1125a36944fc8e03242605ac9f18fff1fc2466c9ba8ce9159a41cc6ed87ad140641743c48d611dfe2c7c3da81c7245a2e6c8218b491e064e8c8b1900321963c243d38e9522024f746628e65287633348684f09a4462c9c48d91b1230a2c4c6d792db1612084c56183ab15aa3e426e4cab915824ba456a92251b923c247e383b5175e484479650e99aae17143a5859d0ef21a8c93e93b1198e43a469484471a063eca9a5d019203d3cb672b91f8a163494c9d653e18b8a1d2c9f28ecf20a2359a6b2c78b0f5e1e940d0807f27461edc4968e6d133e36949f18a311ffe3f844f7919b26ea33a44fc8acd28ba1e9c08e811f022e046c5e98dbf0e9617149f287b5173635949f090b10f161ebc3d2807f03423594796818b032239b43d393e10f6e047408f874b022e046c6df85c527ca2e6c3da8bd3274624b44cf8da527c628c47ff8fe113de466c9ba8ce913f22b34a2e8789258a0ed41d983b7175e484490990731bb64d2c3d2807f05c64794821534b96924d2c58f8e5723f22ae439a87850f0e1ca46d98b091a36406491290231ff6381c9238ff917964b8c91f90e3166644041408279198a4ab2858c7b1156e42c477c8735259a440476287292052383480d8db31b8a3f245849213175e346c73d9017162649a480f90231ff6381c9238ff917964b8c6c58b2726962c7a956d2ad1f3147e68398ac125d22b54912936d204640d48fc4e579cae1e929a5d13b05260a34741934a9acb1edc3c587af023a1e9473687a7023e1d2c03f8117023636fc2e293e517361ed45e981a1274624b44cf8da527c628c47ff8fe113de466c9ba8ce9159a51748b191751d4605940b58d6120e6376c3d68a03245a34c47818d650f622adc73d8ef90e6a2b048058e0d0f0a1e1c6b88caf223612948809123202e246c8c292db191e2c54934901f1fd21de493e85fb0bfa3ba27f4cb1f164e362c8018e2d136a3fa26b8c7b10e6a1a346538d71195a44945d78e731d8a3afc8b7901727622c7c81a901f20463fec70392471ff22f2c971923f1b162d2459386851626494c584922f0c923b8a9d8c59d0d464ec26b2c78b0f5e046c6b08165125a1e94736899f1b4a4f8c5188fff1fc201fc0d089ef23364dd46748acd1d4641cc6ed816b22ea1edc08e87a7023e1d2c08b85c527ca2e6c3da8bd3274651748b181c70f12359458f90431692455465791011d8a405448d92252362402c871923f23ba43328aac78b0f5e1e9408b816b20862d2451881a11cda1e9c4cf945d13de1edc08d811d17a6047c3a58dbf0b8a4f948ba892d1b4a3a8c0b293e31ffe3f848cd937519d22b348398ddb1ac21ed40e387891aca2c7c3d68f03245a280c5cd9163123646c48c2900b25b640645619225206a48fc8018daf22aa1e2c3d7811b023a2f4c08b8dbf0f6e1e9473687a7023e1d2c03f85c527ca1e2451881a1133e51744f79175125a3694751816502d64f8c7ff8fe123364dd46748acd20e6376c6b087b5038e359458f90431692458c48d91b11736402c80c92250f5a3c0c501918525b62b0c81a923f1b5e4e8c0ba87b5173601fc108821518c24d5c8ee8ffb1c0e491c7fc8bcb175e4b8a8aacab91b362c9c58a91551916082c57050cd9ff6381c92390cd1ff138565d792e29b37488c9bc8e37265a366a8aac7b5159a45526d7d0030f6a05ac91693011ac2071c5cd87a5034201fc9d192ab1f3a2ebc6d787b5245a1e940d0807f274638541d583b5050e0a446d38f132676349c06792549b5f4b8c584902716263fec5938e072446491c8898daea2ab2c4c58a8b0919160eac63a9192a1971b6c5d78bc5219537265668ad5163e267c3d38b33166a444c71b91010ce64a2458494331a364db481a8b13247e2c9ca25932d190e26d49b34f098f6a40fc1d58f0916123b4c68d936d220f438c7e6cb131b9748fc5938dca9f232c7c5cd87b518ea3e445d7932f232646dc9b68fd1206a150c91f900325c6488c8138b271ff62c4c7038b09248e3f346d7cdaf1ff142de566874b17a627bc39486db175e2f148118ffb1c0e491c7fc8bcb25c648fc81a891b23613aee3d387350e9637742fa85f10cfa3a0c6628ebb1a52351c2c090b7220e178a92ad24918e9410e8c790429acb1e9450187ad00fe17143a5859d0ef2186c351913b24fa4ec47418d650196495477f8d3727363724144827b22aa3db277fc59d0f4a1a8c3bc861b276201fc89d8e831aca032c94492b50e9636fc2e28cc71dfe1ed4781892d1b4a3ffc7f0919b26ea2b348398b9b22c643a486a8d4715724d2c56082e3051a2b545a48e15136a4db49368b091236514480b8fed24d240ac9128dd51c5a400a82ec53d20b9402e80592152041376e80d930d242b3be490a545d8f12517278ac36f1e295176a2e878b0f5e1e9403f87b30342376c1e490db02d604746f48c9124ad39463d2807f05be03447154c919e32) (ReplayFast.packedGroup 6 0x4402957c7b10ed61ad495790ad26a64faa6c6d2090f161ebc9f193af0f4a01fc0d08d7f00ca3ccc3d687b728ba39b43d38cf51e6e4ff43da8d3109561dac39886b50e963cd484d8ec325de4afc6f48d5922ba363267ac7af022e05a48f64d8d8f4e36346b38cf4a50305a43d2804b034201fc17292811ba6316471580a724514f8e9048acd28ba24b47ff878b0f4a39b44cf8da51fc21e9c3d781a100fe458c51893e313de466c4fc937519d21edc9d18d65214637a470191ed22ba06443d68a03242645d478190731bb6417476787b1156e39ec93b868d158243642dd9135173643e458f92e9206a407c8b783951032096c1268f1516922c2472b923f1626477448d8b27230a4b6c6478fe326f22e8c8b48f71225e32b47fe910127be40b47569246a1f316743bc861b0d464ec487c51358f624cf439f90ab226945be3c587a51cda1e9c3db945d1d9e1ec493b90d905ea1ebc0d08d6523da05ac0b48a31125a267c6d2807f13de27e470192131ffe3f848cd9375159a41cc73d900b156e2b046f4915d0f5a45d482e93e319d2376c7818a0321464e8c8b18ca70e6a45a43c48cad267a44949808baf22023b145cd903f22de3afc80b8fc727620ed458f9035203e408c8e38b49247e4b8c5e58ffd27be491c6c48bc7176e2e8c9118b27162a323ca2d92daa38f01fc171903924e60d141b591c6a1b31e2c518892d0f4a39b44cf8da50f5e01fc0d089ef13f2359470192131ffe3f848cd9375159a41cc7678e7b201651743d8868d0f4e1edc93b8de922ba1eb48f6917520ba4f8c6748ddb02d605a49d18bd3194e16ec39a90d9195a4cf4892853f22022e6c3af8fd1202e45bc8858d710a7e1e2c3d28e6d0f4e1ec439a945d0f5e068417d902923c2359c8bd80d3087e39a26b8cd7104b609346df8b49161234ac9128b1321d249a458f8dca9ae31ec493b87ad0d1a16ec39a90d9224a1d7c6538e7b159a41cc8058bd322de442c55b8ac11ae139a631c93b49d9f1e2c3d28e6d0f4e51743d7807f034235946f4915d1c061eb48f6917520ba24b44cf8da527c628c47ff8fe113de466c9ba8ce9159a27e490990731bb63c0c0b5816914064e8c3db916320862d2476783951cd209741268dbf07262c24695903d008a00b4a178bd327c2479c48d8ca7173646c48c290e916264b6c58f8ac320322c9c81a9225247e400c9118d9b265e083c1098c749d9f3b3c77f878b0f5e1e940d08d6523da05ac81e8e7f0f6e05a46e6874b244e01fc6f4819128ba39b43d3927725da071c3c4836b06de490c9809341235243f46fe8e8305ba4cec163943b04fe480a767ceff0f4a1e2c3d781a11aca47b40b4903d244e34c40b587b70e9645d403f8e030f5a37a40c8915d2146517473687a70b8a1e2476787a5207a39fc6e6834d25da071c980836b06de490c77793a1268237f412192849d9f1ed43b586b5267a3b3c9ae4cf58f4e12ac3b586b50e6233d2901c6011f093bfe3c587af0f4a06846b291ed02d205ac8218b491cda1e9ca2e807f1bd2457470187ad22ea4174496899f1b4a4f8c5188fff1fc227bc8cd937519d22b344fc921320e6376c7818a0327461edc8b18bd30f12329c9f087b517363bfc26490e9163e480c62091e101964d5c48d91b1230a402c96d90191586489481a923f23ba3fec70392471ff238545e55203925a1e2c3d28e6d133e1e9c77f89b526ce51743db87af034201fc6b28e030f5a37a48ae91ed22ea417465384c921d22c7c9f08b9b0f122f4c0b4816b20862d246d293e314623ffc7f089ef23364dd46748acd13f2484c8398ddb1e06280c8b192030f161e9473687a71dfe13243d781a100fe359470187ad0f6e47b4496899f28ba37a48ae917520ba329c8748b1f27c22e6c6d293e314623ffc7f089ef23364dd46748acd13f2484c8398ddb1e06280c8b190cd2016246c8c292db158640d49a5878b0f5e1e940d08d6523da05a40b59043169251743db807f1c061eb473687a71bd245748ba905d194e3bfc26490e91462458c4cf8acd13de355c49689b51ac234c4917868d219a36947ff8fe123364dd44fc921320e63c0c501891b230a4b6c5619035247e10e49f087b5038e48b458f878917a64f8c6748ddb274636bc1098f90a4072ae456092e91e4a489481a923f2006246c8c292031fde366a7c8cfc11b4a3ffc7f089ef23364dd4566907320162c7c3da905d1e06458c8c292db15862b547c8903f07562c246828b13252e2c9c7f3944aa19b24b448d91b09dff1e2c3d28e6d0f4e51743d7807f03421edc6b28de922ba47b48ba93e117361ed470187ad194e1e245e9816902d6410c5a4905d125a267c6d293e314623ffc7f089ef23364dd46748acd13f2484c8398ddb1e06280c9d191631dfe34ac6208045005a47848f380cb26ae246c8d8918525b62b0c866899f1b4a27bc4fc92131ffe3f848cd9375159a41cc80587a70f5a329c6ab93e117361ed42e2874b0f1241748b1868d0e6a442c107821320524eb421c8c951f8246bc29f8fa91d762c7c81a934b216d433655c90e9206a4ba480f923f23ba433277fc78b0f4a39b43d3945d0f5e01fc0d087b71aca37a48ae91ed22ea4f845cd87b50f122f4c0b4816b20862d2470187ad20ba24b44cf8da527c628c47ff8fe113de466c9ba8ce9159a27e490990731bb6280c0c890a32746))))) (q (q (q (q (ReplayFast.packedGroup 6 0x280c3d68f031b2228c49ba90070f6638dc58587b728ba1ebc220905b26c249742b089b5263639ac6c2899f19e140be95a927b23f23a8c4da8d849a3f51743d686a90e9617143c287871d722c2c3c591a120024a545018f031b2228c49ba900719d238bc3d98e37202a48948ba8baf159a4e7c9858d5f0ac220bc73589b51a92267c6c293b723963a8c68f8fa1285e4c6c23890e32046246c495923f1fce46c49718b151fbe3f8c5e59223205a3ff45d1902f1b114b660458d8c9a971ecc12683ab23a617143db874b28ba1e2c3d78e132082340467383b51db605ac0b49175175e1aa458591a113de400494a8a030f5a3c0c6c88a3126ea401c6748e2f1c6e39d49948d4b16924b643d6878b0f5e1ecc7098edb02d205ac3db874b20824ca46a58b4928ba09341d591d30b8a34049b482cb1f0e0a0c13e8b1f16161e2c8d089ef20024a5450187ad1e0636445189375200e33a471787b31c6e405412682cb1f0e0a9c7da8def03a61edc73a87af02d605a48ba8baf0b8a5174354874b159a1e143c38eb918fa39542ab87631236427c9638ea3285e438c91f8d5120464edc55c8ac115aa4db45898b2724464bac5e58ffd1ff22f4c1a68dcd2882490a96cc7b11e864e7c8e5901726163b7c6af8d53136a36147518e7b162649a491f8d5120464b640bc8e810392473c141827d163e4124593922325d62f2c7fe92f91ff14b663d98baf0f6e39d471b878b146246843d789ef20024a549ba8b0b1e863b6c6c28ea31cf62c4c9348a030f5a3c0c6c8900719d238bc80b923f1aa2408c3d8917528ba1d2c2e28e1320821aa49cf930b1abe39ac4cf8ff1190e4b6c6478fdf24464bac5e58ffd1ff236245e98bc7023a2edc9288ba527764b6297ccbd31a860cf497c53b78f5a1aa43a585c51d724e7c8e58dff261611049db8fa09a971ecc1d5945d0d521edc3a5824d0f161ebc0458eed0f62472c8d2c5c50d0a1a0c8819253245e359c8d24eed9dda09e46c652c7a5a24b1c6a550a185b60a72887c1a31a8943ae3d98d4f1ef63e0a6fcd15d0b8a1aa43d78df921d6443c8508e89098a1c7c20a8cc723da3adc67e8d5f0342456c78f51b9882e35a2710c61b1df544ce1a2913305ae49ca7edd3771a7e3bdaa1cc16b02d250e2765c73322921aa42e28d251d96105c6b485ef09ce3f6c7108eb09cc30e2c3d7816b02d2200404582c1231e428c62e8e60a2bf444c95a4fffa31e3172862c7af10022d2491290231ff6381c9238ff917964b8c91f926916264db456a92d11d462b0283dc6690f0a1e1c788927720f543de3d88e2121ee43928b3d167218932a622f8ca923ea3ce479391d0a8571ecc12682cb1e0e41fc7d2942a9b3b3d2c3b38763178a2e64566942f202e48948118ffb1c0e491c7fc8bcb25c648fc8719269163e2c4c224878723ea39ec165939d1bde45c48618ab915822b549b68ae115c650cc95a860f1c4236728d0d1a11ffe4b1e4cf8e6d125535ce6b992d099e33fc47454deb8f5a37ac67892c69bf345740c68df8a8471104a115109a212457a6f5c53f1bd53b2e9268eca9aff329c9268d671d954f8e3d684b11a9245d49a2527985fe48e28bcc7ad236a456c92884b322f13cbe3d78fd31e5e021c042922ca6fb1ebc1e5937ca88b51143d8538587564e128edc7ad1de23b2c74190c11f86476c93c92fca4ef15842b387c4a0771ed435d903a9a3336247fe4ce38c96192472a4c9f993e0b6493950a79e32429aa04cc8728124fba9ffd2db202a2b0c912940f27fd38263d887ad0ef21124355939f193a35242b0856720da38246718d191ca93d1e23091a4a88f141c28293531ace105c7784ffd9ffa511a6d1d36d18a6368a6e5d2251b953a2e566929526ea33a49668e2f202a48948118ffb1c0e491c7fc8bcb25c648fc871942f1d16346a7a4c74b0d6a4bbc90491eca0ef2b3420b907715722b0456a93bc999f333c7a48f469ea71aac23084171ea53b2e8ad8eca9b1b0b048c782b8a8bb48243c587a51cda1e9c3db945d1b1a1ec493b93e30f5e01fc3c481a11afe01948dc80cf1ca247ec67a92af1bd2028c79983711e320bd41a1916b226636fc9804f338f161e9473687a728ba1edc9f18f330f5a36343d7807f0f621a342dd81a1255e37a48ae91ed22ea41748b187b10e6a12ac3b586b5215a4cf49a7516397362adc518892d133e36944f789f924262b047818a0322c646e448d918525b637b47ff8fe1252a4dd49ed9281169235748cf930d1b564e8c93b93570f12034c5e9910d27ce45a2886d2e9206a48fc6a891dd1ff6381c9238ff917962ebc97152af8f1628c44968fff0f4a39b44cf8da527c63ccc6ae8fe1252a4dd46c68ab7233e1ebc03f81a113de27e49098ac127b64c3467a91fb1b564e8c3d387b728ba1ec493b93570b761a3439a87ad0f1235fc03291b9019e0ba40259163023a046c8ce922d1b7e34c498092af173644349f1878b0f5e1e9403f81a11afe019467a811b1b7e39b43d387b728ba36343d89277245a3ccc3d687892372034c174804b28924f9c7e49175273645a2886cb1f25d244340ef938b221249cc84d836d23a944365a4922517a6267c6d289ef13f2484c7ff8fe1252a4dd455b8ac127b61e9c3d88a030f5a2ebc8118ffb1c0e491c7fc8bcb25c648fc88689ef1e06267c76c92db12364612886d0e3221a) (ReplayFast.packedGroup 6 0x345408e8fa09c87482c7e992932346511c757516d9a961ed439884ab0f6e1ad4a2e86a90f661e2c3d7874b0f5a09348d0916d236a01fc72187af01162d24043807f236a1ed439884ab0d6a2e643d987ad049a45d46b08d311b7a1ecc0e282cb0b8a1aa458589ef20024a5450187ad1e0636445189375200e33a4717874b194e093471b9041070a50ac764827d279e1e143c38eb9239536f67e7903f1e961bdc37e86f91d61390e7e4929320823d2c9948cdf1abe1e1ca1f8eb7082a15649928e4323f945b63d982cb1a961ed439884ab0f6e1ad45cc878b0f5e50143d6824d22da352c3da873109561edc35a87b3049a1e2c3d791751b7a352c7dd87ad0f6e1d2c3da86b520824ca41c2878b0f5e05ac0b491750f660b2c39884ab0b8a51743548ca7049a463c6c6904304f2473c764909b1ac246749fc8f4d1a2600b437b8f731d064acc9528cab0dca456c76f943f1d5249da7ddcb49070a50ac820878b0f5e05ac0b491750f6a1cc425587b70d6a2e642e2945d0d522c2c8d089ef20024a5450187ad1e0636445189375200e33a4717874b194e1ecc71b87850f0e3ae48e5811d1b9a1c9c7dd838520821e2c3d7816b02d245d43d982cb0f6a1eb4126945d20b63b7c928915d18fa3d046f792a9273a35848f386e525653eee9928415281a35fc6ef844519a63eec87992509b7b3f3c81f8f4b049a1e2c3d78fcf207e12ac2e2945d0d521edc3a587ad194e1e143c38eb91f7e3abc6de802d266a34c48ad8fa1023a4944670905b1da945b69058fc91fa64a4c1d49041076a062c8b691ff1e9637bc84d8f8321d60a0c82a8b1f243a1edc37c86f70f5a1e2c3d78fd322da06348ae874b26561cc4255945d0d5246844f790011bf2141c876811d21b61c9c1b5940324323364220941f268943b63c387850f161ebc7e9818d133e1edc3a587ad26562ebc39886b51cea1714a2e86a9252a46845018f031b2228c49ba90070f6638dc5858bd319ae4bbc7a48d67136a500c0d085990af650346c2892b27922ae49b3942321da3a2a66fc7af1e9204748f64eb78df21bdca118ed49d631714354874b194e1e143c38eb91f7e3ac46f08eb7086e337c9904eb79d523ada876c685169134563d6853f20b6499e75792509f431cc435a874b0f5a335c9778d6724a23cc268fd1750f660b2c3da87ad049a51743c587af0a7e416c76f925122ba31f46f792a9273a358437292b323e1472e5d791750e621ad473a85c50d521d2c3d68bd319ae13244da8d851d4650bc80b922520463fec70392471ff22f2c971923f21c62c7c8fa8449227649f42ce8efd25823eec20a93c9228e1be433292769a971714a2e86a90f661e2c3d787b70e961eb476d8e1322ea41046a586c1239651743db87ad1a961ad45cd87b30f161ebc70990411db605ac0b49175175e171458591a113de400494a8a031e0636445189375200e33a4717874b049a38dc7da82cb1f0e37bc02e8283054e09e458f92d9202a2d249128d1f24f6408c3918fa117a6025c7fd89411236381c96392471d46499a7d0c7b70d6a2e6c3918bd3205d472e3d8939f261615842b3882f1a92472c29f8edf0dd217d46519309245e10dc7d08e551a2a1e146ff52679ff250bc9334d1f8f5a110429f905b1dbe3e843749308a05f2c7c3d9824d05963e1c1538fb500ba37bc1d5942b23a62ebc2e2945d0d522c2c3c591a120024a5450187ad1e0636445189375200e33a471787b70e962b343c287871d7240bca2e86a90e96347c76e90ed1a6e472a817cab9205e32d4a18927b136a47e46c28ea29a971ecc12683ab23a61e2c3d78e13076a410476d816922ea1714a2e86a9161646844f79001252a280c3d68f031b2228c49ba900719d238bc3db874b280a38dc6808ce71a962e6c7338d4b173651743d9824d0756474c2e287b70e961e2c3d78e13208234049b48edb02d605a48ba86a9161646844f79001252a280c3d68f031b2228c49ba900719d238bc5668e370596074c7c3828304f209f458f901525b22d249128c5700fe3a0449593cf12362f4c96387850f0e3a8c75c942f21c648fc8019223164e2c4c8d8899f1f7a13a426b872898af1e2c3d787b3049a3b6c0b4816b1c260b2c7c3827925b22d241418b1f054e3ed46f781d31a962e6c1d591d30b8a1edc3a5945d2082340467393690d5246844f790010f5a1e143c38eb91a3e2ae462b902e9ccf1ec47a1939f202e43049858d5f105e26d47e18d491b0a354c8e58ea31cf62c4c934901f1cce022c0bc8e811692072491f91cf050609f458f8f9d164e488c97c90029ccf357c3c58e6b133e1ecc71b8b0b2342400494a8a030f5a3c0c6c88a3126ea401c6748e2f1e86405c5cd945d136a36147518e7b162649a480f8d530ace15843d88baf0b8a1edc3a587851cce1cd43c587af02d605a43d983ab0b8a09343db945d057e1a143419253226245cc08e90391a86428c62e4e67969248fc97190271fe2321c96d8c8f1fbe488c5d18bb7225e3ff46c48bc717862f146c087090dca399a62ecc5d22664e849fd51319abe1d2c3d9824d1d12359c9288d310b3244c40c88d6125663b448e74c5797a60d3462b502f963e1ecc12682cb1f0e0a9c7da805d1bde0eac8e98ce722ea2ebc58592950f16468450187ad1e0636445189375200e33a471787b7159a40bc94a878b2342)) (q (ReplayFast.packedGroup 6 0x401c0b58d4b02d250f455b919f1c5e1edc6ff87b50e621ad43d88ecd22122d248ba8e751732093471b945d070a2ebc8ed807f02ee3a044958d31189a32849b48ce7163e4054912902312364b1c75194151582438c91f92e3179634645e38bb71746488c5938b131bda4b6c64389b51fe9476e3c587af0f66352c6ff87b50f6e1ad44f7816b02d250f48ed92ef175e0e141da904116164684800929514061eb47818d9114624dd48038ab7233e38bc39887b11d9a16ec8848b4922ea12ac73a8b99280a329c1268e3728ba428c8e88f1906e20d0c94b85bb2382398c8ad84c91fb14a5e58f9015244a408c94b878b21461eb43d9824d28ba1ebc220853f20b63b7c92e92511aa645740c88e0118fa41546498def1ef63e2294bc9b5175e1ebc0b487b302d644245a48ab70f6a39d45cc8e3716164a5c3da87b3049a3e9455b8a31053e0a9473e9289133e36147518ac11bda4b6c9b98c869f4b473c84d8f4d1bae414a94bcb13164e488c5d18bb7178e34645e592e3247e438ca0a8ea31b0a4a5c99251d1975e0e141da85bb169245d43db8e75194e1ecc1268e370f164684a2e93e50992398c58f9015244a408c8e889c920fe3e9494b921d099e379c8608f7b210e31f2770d43d22123f3c3d8903f23463b842dd878524e2456c84d86f70df2350c9778d15010e49fc9f28d67088a499c829840b1c46416472a856124ee3354832869f0d0d499e29f84371ca934563d887850b761cc43d687871a2a414c2058d7f1c4611143d6926720b1388e71187b09a871ec43c285bb0e621eb43a486df0dc23b7c829840b1afe11147e18e238a764ae48328f0aa3b71d2c3db4ca1a08216ec3d68ca70892398c65084c923b547a6a0a8d1b1d46314c6738d849bff1e2c8d087b30f5e27bc800929514061eb47818d9114624dd48038d4b0f6e329c1268e371616517476d8e1307562ebc0b4816b287241048e991090f622adc5a4919f1c5e37fc5cd8d33163e405491291e900fe021c0bb81791d0224ac71181c917a6473c152912b1a862e6c5859001252a280c3d68f031b2228c49ba9007156e467c71787b31c6e405491291751dbe354c4da93431b0a267c7519367282a2b04643911e9a8749ec81191d0a3d337fc5cd878b0f5e1ecc76d81691a9605ac8848b49161646844f79001252a280c3d68f031b2228c49ba900728722adc8cf8e2f1c6e51743db8ca71c261ec46998b1f202a48948f485bb0e6a0ed45d783ab280a09346a187b30f161ebca1c87b10e6a05a40b5910916922adc12683ab23a641048ba8baf1c6e2c2c3db91a128ba047408f919d17a64afc0e491cf05060a9458f912b202a48946b790231ff6381c9238ff917964b8c91f90e3282a3a8c4da8d849a87428c6a1878b21460ed482091750f660eac3d6824d28ba1ebc29f905b24a2361c0c8836d25924f446a78f7b05b607247078d610152028491d82271f09350e81291eb2046474478c8d431c46429491d92c927a2353c7bd8d5b05b6426c7078f3b013e513288fd0e325b648fc6f6911f200547463d98e3716162f4c7fd8e07248e3fe45e592e3247e438ca0a8ea3136a3612699d1750f660eac12684490506473c0e48d611a5634cc6548e5aa3d71ecc126907f1f4a48747bd908a9a6716ec22482831952382e70591cea04b40943d94d6f978a49ec36e8edea3d31d2c3db50259d5649ec7bd91169cc711241418ca91cc5361e8ba87b307561eb41268d5f105e49447e181911aa6361c700804920aa40946b05455963e2c4c81a94549bff1edc35a87b30f161ebc6a58edb1c2641040b49175075651743a592ef1bfe05dc74091e9039208bc1168c6f1ade4e346a98d331dbe47aa6ffc78b0f5e1ecc6a58edb2872384c1da904122ea390e3c587af0f6e1ad43a592ef0f5a4ca43d887850b761cd41d58ca7049a51743c38e430f5a51743c587af088214fc76f925d1aa651743d6905b0ac214fc3d883ab0f161ebc12692511a2a38048ae81910ec6415463e8dff1bde47447ca4e439bba4c946eb840b0af646ec785915b1afe19d48b6c4451e4d4bbe08e92ee9a9748243db874b0f5a1ecc126878b234251743d786a90b8a352c3da86b5095645b43d8939f1c8646d4045807f010e2d2466f8b990f6638dc58587af13de400494a8a030f5a3c0c6c88a3126ea401c6748e2f1e86405c91287b50e621ad43d88ecd095609348ba8d611a623ac469885c50d521ec49cf86b51cea1d2c3d68ca70f66093471b8b0b20820e149928baf189a408c67389b51b0a3a8c73d8b1324d248fc9718bcb1ffa36245e38bb71746488c5938b1f260a4ada758cfcf207e3d2c84e86f70df23ac266fd20b1f92337c8d190411abe511c9854e438f5a1edc6a587b50e621ad48b687b11d9a1714a2e86a9273e4304255878b0f5e390c3d687b71a961ed439886b522da1ec476685c528ba1aa49cf90c109561ecc126878b0f5e45d46de91750f5a1edc6a587b50e621ad48b687b11d9a1714a2e86a9273e1ecc71b8b0b0f1646844f79001252a280c7818d9114624dd48038ce91c5e3d0c80b8e7517321d2c820932926162ebc9928dd912364b1c7518e7b162649a480f90230f16357c73587b70f6a39d45cc87ad28ba1ebc8d28b49247e4b8c5e58ffd1ff236245e98bc7023a1c9c5db92511af648845d14dbd9f9e40fc8d190a91d5e) (ReplayFast.packedGroup 6 0x1cc466b84c90d0645b488193529bc72d246f18b1f0892430c8fa859d2582397e1538ca89bc739d43d98e3721c6407c91f91dd1ff6381c9238ff917962ebc971514da3da357c0d08fb505fe0c0419c8e811c9a4534a238599234632ac2bd85f52792386c7488e831a2617ec2fe8441227a387c8208de31cbd45363d6914d201a4c2a7dac7b50f0a1eb43c3873109561d2c6538cd7099245dca238f31275945de35487b50b3215ec8bb918d1e994eee8ba87ad08924eec9289058a2db1ed43988cd7099212ac3a586830d0a46948819053275a45b49ce51738f6e1d2c3d68ca71a9641d43d9824d1c6e2c2c3c591a128ba28c43d782f507560bf417d8baf17a63a048b987b115723ed4a0b82cb03a64024916919d1f0e27bc695802d21460a9c14f82a320021aa42e28f3d163e482477687b728ba1eb43a5878b0f5e1ecc1268d4b05fa0bec8b987b1282e1aa42e2878705ea41d43c28eb916162ae48048a31234227bc800929526ea33a47178e37194e48b469582cb1f0e0a9c79e8b1f202a482456692cd005a3ed46f781d31d022f4c5d791751c522e6c95f91491cee3dbc0fd935b169240bc91291e9178a318c3718e9ea3d3408c7fd8e07248e3fe45e592e3247e438c4da91e8a57f51743db8d4b20ea0bd43c587af05f60bf474087b3049a45cc3d894170f5a1d2c35485c50f0e1e1475c8fb51bde45d47148b9b16162ae48048a31234227bc800929526ea33a47178e37194e0eac9168d2b05963e1c1538f3d163e4054904802d00ba50ac5e98acd257e26d47b98d8516923a8c8179225285e2b043b890e315aa48fc8019223164e2c4c9b68ae115c64d8c95a860f24ee416a776d37f23da3cbc962899f0342068c0c880a120823bb449593d120aa49247248941123634045a48da51e2e3dbc6cf8c551d4232347458ddf1cbe507c5cd8415088a11047d851738f161ebc6a582fb05fa3a043d9824d0756474c17a8bd30f6e1d2c3d68ca71e06280c83a8e3716164684a2e8a310e6a16cc8b98e89099226d490487870d521e149cf91eb0f6e51743d6874b0e6a352c83a82f50b661e143c386a91d724e7c90489b522e613243c587af05f60bf474087b3049a0eac8e98bd3175e46847818a031b22329c71b8b0b146245d41c789ef20024a549ba900719d238bc9f48b0b0f1646843d789ef20024a543d68f03140636445189375200e33a47178d4b05f635840b591750f6e51743a5873520ea0bd42d987850f0e1aa475c9209136a45cc26482fd1d022f4c5d787b30756329c1268e371f6a0b2ca15802d1bde01747c38d85054e3a8ca1790171c522e6c7b98b49244a3cf458f902f21c61dc491f92e3204e3fec70392471ff22f2c6c0927b220a49dc2209360a7d33d0c80b93e922ea1ecc12683ab23a62f4c5d7874b0f5a38dc5858e7521324cac71491cf19ce37bc1538d851f1a3cf475182bf163e39ec5a49456a7d32e6c9f48b49244a445c81b91451b0a3a8c73d8b1324d248fc8019223164e2c7c918913b23ea4a1c23b930aa22f1ecc71b8b0b13de400494a87ad1e06280c6c88a3126ea401c6748e2f1e86405c5cd8ca70e962ebc39a85b322e613243c3878527d22d2491291750d523ae490489b5049a0eac8e98bd3222e44ac6c28ea31cf62c4c934923f2006488c5938b1f2462112493e91f50b3a196468085fd1c1147ae9bf91ed28064b144cf89ef0342068c82083b3200224ac680930b23d64a549f8936726d2141c9a993751aba27e46438e0b0b3233a490992db163e17d47d58fa71c5e50bc561901521c612c49bd8b13164e362c6a88e310f6638dc8718d8b12561aa490483ab049a2c2ca0b85d31dda3f5c48d8b490d023f9c75b944a9c6338c4830918d8d023ada9f4c7b31c6e2c2c4f79001252a1eb47818a031b2228c49ba900719d238bc7a1901722ea48244da9173049a0eac8e98bd3057e1a0c33d9117228a36147518e7b162649a480f93e9054e473c8c6909b1bde3f5c8b893aca7d31aa43d68f3d163e2c9c6c592e3204e3fec70392471ff22f2c5e18bc51b0249ec882870924ee44f49f44f3d8d5248c422491f50b3a19627b9ce890e961a0c8c791711ee6359c2cc92b29c5339543a587ad18fa1b1c8ae8e1b0b323e826a5c7890f161ebc3d98d4b02ca48247144d4b8f1248246a54c498f660eac1268c489c170a0c7054c4997862f1493d8e350666312488b840b271a40dc79e51eb938e27240ad91ea9a971ecc3c587af1a9650148d08a030f5a3c0c6c8824d1c6e2c2c3db945d146227bc800929526ea401c6ff87b5173239d435a84ab0e623b849058fc925262ebc1d49041076a47fc8338f4b21361bf437f8dd91de21d2c3db4ef1a5de47b40d0819b12563bc43d88ab926a24f1c8cf8b4919ce38bc8c58bd3136a4fc44fc9213282a2b0480b922520463fec70392471ff22f2c971923f24d22c4c9dc9069190d462e3d891810f660b2c8c58e87226e43ac6a782db013e3e12778c1a11abe1ed435a92ef0e6212ac7a586f90dee419c3d68787194e1e148d1915b1de206846af87ad088a141c6f593d524b93bc66928d671de24afc8578e8306e21104a118e5f0d3e348470f4ee19bfe1ed439884ab0f6e1ad43d9878b0f5e51743d68d4b0f0e329c126917502d205ac7708b0b0f1646843d987af13de400494a8a030f5a3c0c6c88a3126ea))) (q (q (ReplayFast.packedGroup 6 0x2b04871923f1aa2408c7fd8e07248e3fe45e592eb24462c9c58993b9190e453468f840b1bae17fc2bd8f0b23764eb433a8def22e131265cd8c4917362c2c8d08d9114622adc6d6919f1c5e2d243d789ef22ea13243d887b3075617141268e371abe20bc8a691fb261e3bcc7518c87282a2b0496d9017188648945899269247e400c9118b27163e47d479e9323054e354c65491309893416c6248d8320b2150429d92b91a0e102c20a8e4523764b4c33a86790b323c9c9d64d07a182165470d87011a0e43da8cdd1ed258a4dfca018fd30342068c820899f13de06444958da52002246c9b39409233627e496d937524262b0c621919f282a4f6c9868b13202e49a46c9878b0f5e352c17e82fb28321ec43d987b70e9641d43c28e8128ba1aa43d687871c86511c2cc9103231a386a6c9cb9b203e364c97190271ff6381c9238ff917963aac9e993d09b2738dc91f8d8b16922c9c8848d931fa9360e3d9824d1c6e2c2c6a38449163e360c80a82a5244a4a248118d851ff63a8c70394152595347e82d87ad218241649e484450b324eb28a6cd5f1cd650da8b9c7b70f5a329c7818a031a9641d43d9824d1c6e2c2c3c591a128ba28c43d78acd0e9645cc3da8b991cea12ac39892ef241245343d88ab90596402468f91ed1abe06844958f3106820bfc1808baf26564dfc740899f13de39346d29001233627e49ba921319d250bc5608e2f202e33dc8258507211e166465589b527923a0c9b38cb31dba47c46608d2316263f54934901f20464a2c48d8d769e631e2c3d787b70e9645cc3da8d4b20ea4bbc2e292091a3e47b46af945d0d521eb43c3873119ae1e142648eb91e621e2c51891a10f5e1edc3a591730f6a352c83a92ef2412347c8f681a1125626d49f88fe1252a4dd43c28bd31abe4534a2e86a90f5a1e1c2cc8f4f0d521ed434186851fae3adc67f4f4f96923d3c8da8eb71c353d3e5858ab9201233a471789b50f161ebc8f681a112561ecc3da8e7517322b345018e37146235544f7899f13f24d9c909942f1582405c6608b1324d2407c91f91dd1ff6381c9238ff917962ebc9714f31a75a4d4c798528b8f6638dc5858fdf1b164b8c5e58d19178e2edc5d192231c5a2d247f1928b051e2c7a847c6a922b6423c692504b8f5a416c3da90c120a631f46f7939c99ef1714354874b195e503420a915b287d347e8a687b10f161ebc3db91730f6a1714a2e87ad0f0e1cc4255874b1a9641d43d9816902d6347c1a082ff066e39fc7408cf7005a47c484d904b1e9e4acc9fc8f4d1a26182c307861124ee41f268fd14d0f62352c1c4942b22ea2ae42e2945d0d521edc3d6878722e61ed43a587b3049a38dc3c591a10f5e1e1475c8d1f0f5a1d2c35485c50f0e1ed439890750f0a3ae44da8d8517a62c2c8048a310f5e27bc800929526ea33a471787b3059648242558e751732329c045807f20d62d244958baf2656472c3bc891b163e45b268fcd1f281a10546bf8fa11bbe111475786090c1a320c82c4d1f8f6e51743d6874b0d5217143c391730f6a352c83a87851d720e243c587af22ea1ecc8a687b105964bbc1268d1f0f6a1cc466b84c90b8a1d2c3d687b3049a1a0c7c68def18fa45c48ae84cf1ace49449ac9083263d3e3634286830f6a12ac9ce8f8d20a6425c8584d1f9692347c2cc8cab27761edca2e87ad0e961aa42e2878722e61ed46a587851d721e2c8d0914d0f620e24a1589b51b0a2f4c5858ab9201228c44f79001252a4dd46748e2f241239d45cc8ca70f6638dc6af94111cd6267c5d7932b23964d9c7a18e8aa777416c9e44d1f8f6a1cc466b84c909561d2c9d68fa122ba31f46f7843720a64e72641c76324ed45b67fa8e8a9e871de458f514d8f161ebc3db91730f6a1714904874b1a9641d4977945d0d521eb43c3873109561ecc1268ecd273e1e14860914d16163be4566878b23421eb47818a031b2228c43d787b722e61ed42e292091e861eb43db91730f6a1cc46a590751d9a1714a2e86a9273e43043c2878b0f5e1d2c977878709561ecc126914d0f660b2c3c587af0f6e1d2c8b987b51a9641d497785c50e6212ac126945d02d60e248b683411cfe47c4043802d20964acc01e85d319063d343718d1ea2db2c2c3c591a10f5e27bc80092950f5a3c0c5018d9114624dd48038ce91c5e352c1c4942b0f6609341658f0702d245d43db91730f6a1cc483a8ecd0b8a5174354939f21821e143c384ab17321d2c6538e3717a6335c4da84c91b0a3a8c8b68b4927763a049548ec9175e472c6f782a70ee231f46ce85570dee483a9ddc7b31c6e2c2c3c591a10f5e27bc80092950f5a3c0c5018d9114624dd48038ce91c5e352c1c4942b20ea45cc3da8731136a3614751942f202e2e64a2e87b7049a1714354939f059645d48b68b49244a2f4c76690c10e964bbc73a93bb163e438c91f91dd1ff6381c9238ff917962ebc9714f43956e36b48078e2f0e62352c83a8ecd28ba1aa49cf90c10e964bbc73a8b990f6638dc0b4816b13de400494a93751e86405c6f1834105fe39fc5d78e812776454458f90e3203e408c80687b50f5a1ecc12682bf234a320a806cb49247e4b8c5e58d19178e2edc5d19223164e2c4c73d8ea3136a35ca6f1cd4b071245d43da85c528ba1aa43db939f241241d43988b99194e1ecc1268bd319ae13246f182bf0f6a) (ReplayFast.packedGroup 6 0x3a043c28eb91e5e45d46b08d2b1aae34946718fd69e5f3a44797904122ba06440c58d011ad648b48ce8d2b25b21ec46b5878b0f6e1e140e982cb22e61eb4a2e936f20ae329c341868523de1d2c2e290411a020ecc1da81d30d521eb43c3936f07563a246b3940327ee1664a068fd70bea386c92f8c9d0c92192c68784b10a5647f49b88e53236e508c67687091ed20d5c9248d4f05ae35d28f7ce85229247ba96cd4031aae34942cc940d19563f5c92f8c9d0c8a18f4258852b266e4dc423593b4a75b1e2c3d7945d0f6e45cc81487b10f5a4dbc82b86a90b8a1e1c3a58ca7280a384c76d904122ea05a40b593ad076a1ec4165824d0f5e022c96c918f249e0b5c14391c3209249248ce90a2a75b4eb48a4873310763b9c75c91b71fa2457427391b91a62188436093470f161ebc0b5816922ea1eb4a2e8e811ac2467469592511a4a503464e53ad8d5217143d6878726de1d2c65387851d724eb423084c9194645fc74285950dd2392c64e53ad8d5217143d6936f0e96329c6ab8e5b275a4d1ca068cab1fae327423b8645266d35ae16583ab049a01646b58281253146e6653922f22b646e282bc5c50e9641446b393e4a0531eb49b787350f0a3d2483a902920ae359a7a4c5c50d524e7c3d687870e96384c76d904122ea4c2c2b0882f1a9241b421d91250eca18fc9db51738f121e2c3d9824d22e61ebc0b2929d076e06743db87af02ca3d243da816524124b128b9c78922e5443e1b9910ea2e71ecc3c587af22e61eb46a59075049a1edc3a591d30f6a4bbc904942b23da068c0cd8fb505fe0c047408fd3032247fc3c587af0f6e1ecc3da92091a960bfc1808e811fa61d2c83a92ef1c9a4dfc9958371068247b40d08d5f0e6212aca2e86a90f0e329c126878524763a043d993fd1a5a3f5402c908f2346476291dd23b0f6a1aa43c38d5b015202ac9ce8eb722b6440c33b8e58a47748ec73f8d2d1faa423c6a38599234615ec8818ccf1c3637cc68993931a521bdc75b828b052244f433b8f211d0646528ffc7b127fa3f5402c91d9207e0e948ff909b23153ed63c587af22e61edc3a58d4b20ea474c3da92ef241250ac8f681a11abe1cc4a2e86a90f5a1e1c66b878509923ed48da8eb72782386c67f85e9275a11149034fb5961651743db8d4b20ea1ecc3c587af22e6474c3a587b525de4824a1591ed1abe06847da87b11572402451891a1125626d49f88fe1252a4dd48cf8e2f26a22d245e98e7517321eb47818a031c6e35544f7899f13f24d9c90994151582405c9128baf2656408c7fd8e07248e3fe45e592e3247e438c9348b1f16264f149dc86ff2622321a8ecd1d91be550ae3c587af0f6e1ecc8b985c523a61ed4904874b1a9641d497787310f5a329c126945d22ea05a40b5838928560d041b882ff1cfe3a049fe8d2b0092397491d87b118de416c86985990af6375c9e4542b8f1646843d789ef20024a543d68f03140636445189375200e1edc3d9917323a61ed4904816902d644245a48d4b071245d43988e7517321d2c6539075049a38dc585945d17a6335c26489b528563b3468f807f1d0224ac7da8d3118f631349f8882f175e4eb48e793691d460a9c92c8e2f20be1e2c3d7807f125646d43d68f0314062c2c5188dc123e6246c58f8ff528124ffa82fcab7282a405c91290231ff6381c9238ff917964b8c91f90e3163e1de42ce905e9a3f1edc8e987b50e621ecc3c587af22e6335c264874b1a9641d48d089ef20024a543d68f03140636445189375200e0e3c8ba920925de12ac5cc945d0d52329c1268ecd1a3e1e2c3d787b30f6e1d2c6a5907525de428c4da873119ae13243c28bd3241205a40b5910916920e248ba8e7528ba1aa43c38ca7049a38dc58591a11abe20bc92891fb22ba06448a6945d105e0e243c587af02d605a48ba87b320ea09343db82cb27fa34c463d92a91d924eb48ad93d11bde0a9c7938d3f18fa19d4872913f2572124c7cb514d956e45348cf930f1c5e3a8ca0a9017244a2ebc8118ffb1c0e491c7fc8bcb25c648fc8718b1f0ef2430c2ce8e5f20bd347e7da8e6d19c2457468f84150bfe4254969859924de45daa15cbd30f5e05a43d9816b22122d248ba824d1c6e2c2c8d087b115724ff4a15919f1a624aa46c28baf1c5e4eb48ad8def1d4647cca1450d3a0b6356c3d886a90f5a1e2c8ad8d25088a385c8698ddd198646ec0548ce098df1ecc1268d5f24a231bc05480ab27e550a6a0a8b1f25d250a28bbd15b09113ed63da87311d9a335c264874b0f0a12ac35487ad0f0e329c7da917721824eb48ad84451985474e3d9878b0f5e45cc3db91a10f5a3c0c5018d911a96093471b8b0b28ba28c417a83ab05fa0bec5d78bd323a63a04a0c92090f622adc39a90291b5a3a244da90a32336352c3d9878b0f5e45cc2e282fd05f650643d889b50e6a40a426491a10f5a3c0c5018d9114622adc6d687b70e9641d417a878524123a045e98baf075651743c38ca7049a2c2c8ba816b071e44244f78b4920024a549ba919f1c5e3124585878b23421eb47818a031b2228c43d791731a960bf417d9419156e36b44f79001252a4dd48cf8e2f0f6617143db874b20ea0bd4904816b22122d248ba87b1136a1cd481484c91d0209341d591d317a62ebc6538e3728ba39d4188932b239e339c1538d851e7a3a8c58f92e9282a)) (q (ReplayFast.packedGroup 6 0x328c6ad8cbb163e336c2ca90191c6a34a467d89b527e227e49098ac120ee2c4c81a8b27247e1c8c3c2871d1aa243bc3f480851d022ebc8118d9b01d2421409a81329b37500496d8d9b19164bac7f18bcb1a322f1c5db8ba3174a2e6c81692b11fb543be252878b0f5e0f2408e8d631fa639347a290ef0a5a33ba961c3c90116096c16092c29e8f05a40b58dcd1e8d389635482f50e9634c412e81c71c4a4f3a742d2090f6e517435485c51d0a26d48b986210d823f5c2cc8d31219e2d2475987ad262e2ae4804936f20ae2e6c5e9902916121d2c5668a030f16468451887af13de400494a937519d238bc652911b0962361492f89f9258a484c12f942f1582467456a91ed034224ac8af91f70c6e4ef459a92c11626405c9348b1f1b95457e3c587af1d663a1469887b70f5a1b043a5859913de3294258925f258a097c8ce91ed034224aca2e9173262e2ae451891a10d5217144da911b1b0a27e49099001252a4dd48148b09281a32cc71a87b1201233a47178621268e433c5a4936f20ae2e6c5e98acd2402267c9b38baf26462c7c8fc915f1d1532968148b0928ba1edc8b987ad262e1ec455c90090f1628c48d09001252a4dd46748e2f159a1d2c2e28e850d821e14354940d0c424d1c86089b51fae34c465290cf16923acc9b7905717361e1c5e98ca70f5e39cc8748d29163e34d4220907900fe3a048fb892b187e1a2431b93f123264ed44fc848b24264c6c5d791f8a0f32e6c55c90090f1628c48d09001252a4dd46748e2f202a48945668a030f5e3f4c0c681910316267c83c92c504be46746fb81a112564fc49b389f9242650bc56090e319823f3283cd001252a4dd49668b9b076a0ecc5d792111a36438c91f92e32006409c9118ffb164e381c589924726da3fe456a8bcb15824d5c909907f20f13a168678b491d6640a458487b728ba1aa43a587ad22e64dbc9178ca30b2a171420b8ddf12364c1458f87851ace46e46bf93171572402482b8b9b0f0e2f4c3c591a1146227bc8008e850dce1b6c3748baf178a4d1499c84f709c234444da8ef7133e35cc67853458f5a51743c58a310f5e39cc6ec8d29258e11047459345136a0414a1b4e85a52a4dd46748e2f159a1eb498b8ab9259a1d2c3c385c50d521e1475c936f245e328c2ca9305163e359c8dc8d7f20ae2e6c5e98ca71d0a3ad427584e709ca137c4cf944125a238d45d78e5b18964404a1a8e8aa19f3acca2e87b722e61eb498b8ab920121aa42e2878720522c243a58acd0f16468451887af0116433c9738fd313de0ed41d9915d031a06440c59001175e267c9089295201e4dd471792cd1cb618843608599281a3f5c9a38fa7262a451c86087850cf61a1425893091a52149c295843b1f361d9431c94269f373e6c9ca843b1f3647f47888ce509b633e29cac66f0e524e54a114e5b9a3627bc3d6931715724dbc82b8b9b0d522f4c3a58acd140635fc6b3922f23724c146518b1f0b2a406496889f924262b0456a936d162640d4593901f1cb6432c6c58dd516662cd48898fe30ce64a249f6932c9cb71eb486089ef262e4dbc82b8b9b0b8a1e1c5e98ca714063a1475a84e509be2724a208e3520463fec70392471ff22f2c9718d8b1baa3f8c9f6932ca8831e14220843b23fa1d9489e907b27693acea2e86a90b8a45cc3d6936f0f6e1d2c653878b0f5e45d40b4816b1d665104313825d1b7e3a048ce8d2b1cb634942cc940d19563f5c9a38e3b218234a482e915d24a241647fb93370c86190472a54418f5a3acc5a4878b23421ebc4f7900102d605a48ba945d0f6e45cc98b8ab926de415c5cd86a90b8a1e1c5e9902916121d2c6538a31288201fc04387e902f246d4740892b245a34c43c28d7f1ace48bc8dc9305082e328c48d8b1f1bbe46ac2ca8d0d1f9e4a543d68f03140636449ba9007208232745d78561105e4c6c4da8d4927e239cc6ec916c9f9f3f3c81f91251d9634a439484b120ba1b6c26e9338a8831eb47598b4920522c243c591a113de400494a8f03140636445189375200e33a4717917528ba1edc8b9931715724dbc82b8b9b0d5217143c38bd30e962b34a2086210d821664a068cab1fae4d1c4da8785175e386c71d8e351a5233ec25284b10e0e36148919323213e3a8c8fc54418f5a3acc5a4878b23421ebc4f7900102d645d4a2e87b722e64c5c55c936f20ae2e6c35485c50f0e2f4c8148b090e9635fc6b3922f237234ac9828ca30f0a48b458f85951d7251043db8595252a1e2c8d087ad1e06280c6c88a3126ea401ca2e9041193a2ebc6af882f1cd626d46a48fc3133e35cc7f88e730dca2f1474554419f9e40fc8928d290962417427384dd0e521b6c99c4e3b8f5a449482d864108ee4cda984c7ad21821d2c2e293150f0e410492f9147193a12c42b0882f261234a478893b49d671e2c3d7816b02d251743db9173262e1ec4354936f0e96329c12d918f1e8e34c417d8eb31c4b48bc6fe8ca29e8f05ac0b48d61233a34ac0168d2523ce3a0c6555317a6de4c5c2e28d671e8e48ba90dd21b0f5940a63db874b0f5a45cca2e878b0f5e093481483c91c4a0bd471d816902d64104354936f28821e147a454418f62074c1a68dcd2882490c9d28dfd1a62328c9835029a412517435485c50f6e1eb43c3917326de1e2c3d783ab049a1d2c65390290f624eb483a82fd05f6) (ReplayFast.packedGroup 6 0x129438187071bc23a62963c7ad2182517469492c70882314288dd45d0f6e45cc3d693170f622ae4804878b14624684800929526ea467c71787af0336068c6af935116921aa49b78d67245e46e420b8f531ab6246c66d91ab163e38d4963911b136a36144fc9213282a37948809377008603647f2515da8ba1edc8b987ad17a64c5c3d88ab920121e2c51891a113de400494a9375233e1ebc6c89029275e2ebc9a88b4926de415c5cd874b1fa645740c681910316267c9c28b09288238bc6578cb3094a12c471a8cb70c421b042cc8fd72646497c58f92c525a2097c4fc922d2426371ca0a91fd1bca18ec59a4cb78f6e32cc6578e350f5a14f425884a51a6e32dca2e9173262e1ec455c90090f1628c48d09001252a4dd48cf8e2f133e2ebc3d7935116924dbc82b8b9b0b8a1e1c3a58bd31ace46e43c292d113f2484ca0a8eb50e3248647a28fad09ee13e46b54eb59ab62ebc9a88b4917a64c8c3948eb5163e137c6f28b33166a444c98e91011dee0ac46dc80431f6e03647af815d26ee4b2485f83731a8951063d68d91205251743db917317a64c5c3d8878b0f5e4ebc9c28b091fa606344cf915d1572402451891a113de400494a9375233e2ebc9a88b4926de415c5cd86a90b8a1e1c3a594410c421b042cc93471c361e1496889f924262b049ed930d282a334c3d68d9120521e2c7e9944128ba1edc8b993170f621ebc9d79385161232b429f8e730f6e45cc5e987ad28ba4dbc82b8b9b0f161ebc6c893170f624d445a4862127622c7c55c9009146246844f79001252a4dd48cf90291fa606344cf92d113f2484c56093db261a40549128d350d823f5c84d818b275e2ebc892941505fa20748718dbf1d2248fc1da83b325c6514c3d88bc31d564d5c18191df288944963db917317a61eb4a2e936f20ae2e6c3c587af1b224c5c3d8935116922ae48048a31234227bc800929526ea467c717862127622c7c80a922508761b047eb909b0e9616648148e1b0b8a4d1c7e9818d133e45747818a031db6482c81f91251d3245246ac84cd136a06844e48d85125627e49b39213190e2b04a0a93b9220d45268db8d350e9617143948eb52292136c7b391af0e12511483d926099a734a420a92cf0c1a18246698cd121ca3edc98d87c51a2e4b046b54fe582ba3d7a963c78b14624684800929526ea51748e48d391bca4b1c7f294149ad72c7c77b8de49f6f15847db5385849a4e146b592c4a7631de49d854418f161ebc0c6899f28ba1edc8b987ad17a64c5c3d88ab9201228c48d089ef20024a549ba919f1b2240a45d7935116924dbc82b8b9b0d5217143a58d7f245e39cc20b92d113f2484c56093db261a510465a85951c6a4b3c6848d0b1c3641d476d8b09282a405c91290231ff6381c9238ff917964b8c91f90e3163e186c9605441a8ba1edc8b987ad17a64c5c3d88ab920121e2c51891a113de400494a9375233e1ebc0c6899f1b224ebc653936f25a227e49098ac127b64c3491784171afe39cc9a8915b1ace46e48ae8b4920ae17143c390290e964304694843b288241d476d920b207e449474c84d913922c2483a878b14624b444fc92132342400494a93751736517435487ad0f5e505480b922521be4b3c7f88529197e3c7c6df81a119e93fc696889f924262b043d68f03140626d47f88c8727722c4c934923f2006488c5938b1f0c364ec2a20c5c50e523ad427284df2881437e2ce90df219540a68b987b728ba1e2c3d79439262e1ec26c8c78b23421eb47818a031b221edc653917328ba28c43d78acd0e9640a45848e85023a0f2417a89ef20024a549ba900719d238bc9b787870b8a1aa498b87b115720d349668e251e8e47b490581a10346066c1d383a31256484468d92c31692406431086c10b324144a068fd7268e4c545cd909b136a4fc44fc921315822b549b68b13195647dc3c286890c6e246c59a92c1202e49a458f9225247e2c9c9118ba31ee244bc7638cb31c6a477468c8bc7175e2eda763c78b0f5e0bd43d8834d079204748f6819b24160e9c1d192c31692068c9088ab9146227bc8d081a112564fc44fc921315822b549b68b13164e488c800929526ea4b3468d9269247e2e6c5d18f71225e1eb47818a030f6e51746ec8ec71fea155c9f7931b25b647746459110995740a4584878b0f5e3a141e4811d28ba1edc3d68ca70e9645cc9b793170f6238947a391ed0336068c17a920b074e0e8c9088acd157228c44f791a1034224ac35485c5203226d49f889f924262b0456a936d162632ac74191f10c421b047eb909b20a22e6c2cc9315268e50341a692c31692400494a9375259a346c81f8f03140636448038ce91c5e358c726899f1d8e32cc88d84a5280238d48fe92db0c8618ec645891b266e2cd49608fdf08d6405c9348b1f1b16488c4a1922523ba2e8c7b8912f1d25444668c8fe322213a4e7498d189d8f430417a878b0f5e0f2490583a3207e04748f6819b03461ec41a68d291a6a10ec74c91b71ece386c1968333235e477c76393cca0331e2c3d78e8505ea51743db91730f5a4c5c3d8834d07920474653874b26de38947a391ed0336482c1d383a325862d245668a31234227bc800929526ea2ae496690291612068c9088d1b034224ac81f8d5f0d5217143c38f03140636448038ce91c5e456c6bf8d67245e46e46959305082e)))) (q (q (q (ReplayFast.packedGroup 6 0x27bc4fc921324b238bc9498fc7266a3cfc55b94150f6a39d45cc8b491c6e405c9129023125636944f789f924262adc560903f14061eb43da872f0d6a3b3484e8dd9156e39d45cc89ef16923c0c71b89b526ce321c9dc8b1324d248fc9718bcb1a322f1c5db8ba324463f7c48d8df4a5271edc3c587af22e640949df87b50d6a517494187a7031a461c3d68787208246d40828e6d0d521d2c949917523da357c7949325082a330c8d5852b0922124c8508e46a52751743db878b0f5e45cc81293bf0f6a1ad43978ecd0f4e06348c387ad20821d2c9948dd90f664a0c3548787161628c48d089a11cda24ac6d28fe1252a4dd46ae89ef13f2484c92c8e2f1cea2e640458b49236a02140438f0314062ebc71b8105222a4a4c3c591730f4e1ebc0c691870f5a41043db9025277e1ed435a874b265251743d992830d521cbc5858a3123422684736892b1b4a3f8494a93751aba27bc4fc921324b238bc73a8b9901162d248da8085010e2ebc1268e37020a05a40bb8d61070a50f46268ab7282a4f0c9928ddd082a4b3c8d5859d19922c7c79d8de521364f2a949d1ed2526357c75e8e8d193a330c643841508924b6c8d58b1f15861244664940f1bca2f4c9cc8f3b1e16426c832933124fd3ca63a586a90d6a1e1c2208cdb1e5217a4245848d1f5642863c28e1ea78734d476f9045278540963c48b0b0f1628c48d0917313421e9c736892b1b4a3f843d7818d230e4a549ba8d5d1fa6499492c8e2f0f6605ac9418169287a2adca0a87b728ba45d43d6810524a2416c73581a321462ebc12690250f6a2e6473a872f0d6a42843db878b0f5e45cc3d39283031a3f4c81287b50d6a1cbc766945d230e1eb4082925122ea410464e90911cea1ecca028b0b146246844d08e6d125636947f0929526ea357493292591c5e38dc0b58169287a2adca0a901715824f6c8848b4913de39ac0d190a3049a1d2c75e8d9f082a2f4c96791bd24723b94761859d069239f484d8d4f05b64f043728ef4a1433f1c81f90a9213a09347e3940522122d2471b874b1bba10549678dfd0b3a2c7c6f28bd324723b947618e7d04ca4282812c78b0f5e1ecca028b0b146246848b989a10f4e39b44958da51fc206348c3929526ea35747e9926524b238bc71b816b250605a4a1e8ab7282a405c56093db22122d243db945d22ea1eb4082925120b627bc73581a321462ebc1268e13214e40948208bd31b3e2e6c6f28b1f1a661b0c8a9501d95aa4db45899269190a40726cfc6b521222adc82d87ad1e06280c5d7874b1d7a4ea49928dd9123610546cf93ef259e4ee42ce9454a5071edca2e92830d524e7c89687b728ba1e2c3d792830d524e7c8b987a7031a461c3d6810520824adc1c8850923da357c3a5930aa25b1e243c587af01162d245858a31234245cc4d087a71cda24ac6d28fe1031a461c94a93751aba33a471787ad1e06280c5d787b70f66093471b91151c263f2495b87b5173227bc93287791cea50bc58f901721c6489491f89b520464b8c9b38bcb190e346496d8bc71586389c89652b78f161ebc04591b516922c2c51891a122e626843d38e6d125636947f0818d230e4a549ba8d5d19d238bc5d787b70f6638dc88a945d13de27e4909942f202e4efc3da8b991cea489481193059cea36944fc92130f5a3c0c5018baf0e961ad49d493252182110491589b526ce321c96d8ac31c4e2c4c934923f25c62f2c68c8bc7176e2e8c9118b27163e4c148e092b6a77f021c3d9824d0f4e063408290bb07563b6c6b081c9246a4efc9c652838f1645cc3d387af031a461c3d687b7020a51747e992510d5245d482d939f25061e2c8b987a70f5e06348c38fd30f6e51743d6810524a21aa49cf929ca5074a0c3a59420a5071e2c3d787b30f6e09347098fc7207e42a2642c7ad1e06280c7ef8c8b190a4b6a844d2771d6d4f5e85d93d7271938467408d629aff1ebc082943d1e7e4ebc0428d629b1f1e9c3d9824d0f5e04140c6925b06b600dc94f90a31cd6068c9e88d4f2136363c64d4e9d8f6609343d3818d020a4a7c92d821906b64f4281dd179198536469cf921b20d93a9e6f28283163d368e566878b1462368a74bd3671d2d4a768ba90410e964c2a8b9c5c524121e2c3d79173033a05948f6811b19ea36fc08f929d076e1edc3c4874b1d4d45ce8b987891b2145ce3db87ad22e651743c587af0f6a1ad4255876b0e6240ec74e86f70df24dbc6bf8e11211210ec941924d023a0f246708441245e359c653915b0d5246e420b8cbb23561e142469276a49b1eb4220936f1ace329c92687870df21bdc9f287850dbe1b8489e8fb9276a19a493b4d918f161eb43db917328ba1ebc6c89029023a0f2478d93170f6149d63529274a0ff2e6c5898b271b16400c9718e2d204e3f8c7fd8c8b1c0e4b6c9238c871ff241fc80953e38f5a11243bc93e2a0af2c7c6f25029a4121e2c3d78d910f5a40a4a2e87b722e62f4c98b87b1275e4dbc82b8b9b0d521d2c8ae807f010a46d479b922d187e33d476d920b1abe068c0cd8b09207e0e9c1d19181200232bc65884151afe3c7c2cc92d2a00351743db91730f5a4c5c3d88ab920121e2c51891a113de400494a9375233e38bc3d79351236a1e1403f8baf16921aa42e287870e96446c31086c10b323f5c9a391f71c36430448d86890c8618dc9608b1f258e) (ReplayFast.packedGroup 6 0x35fe8128d7f24121edc3c587af22e61ec496a87b50d6a1ecca028e751572402416587a7006e4a7c1268105161646844d08e6d125636947f0818d28ba28c48c387ad252a27bc9ba89f9233e484c71794151d4e340c5e9909306aa31c482691cd1d1e4e646978cf5263205446338d5f03464a8c9ac9041275233dc6948d351b6e4b748f14d038f161ebc8b987b10f6e4b543da8e7516162ae48048a31234226843d38e6d125636947f0818d230e4a549ba919f1c5e1ecc4f789f9242650547538e370f5a022c5a48105236a50145cc82cb006e4a7c6818f3f2166357c0d1819b23024a8c5d7829f05b637947c28b1f01ba4d22681c78b0f5e022c5a4878b0f5e45cc3d3818d157228c48c389a11cda24ac6d287b313de27e490987b125aa2e64585900923423f8494a9375233e38bc71b94150f6e1ed473a8d030f161ebc8b987a7020a063456687b125aa2e645858ab9201228c48d089a11cda24ac6d28fe1230e4a549ba919f1c5e1ecc71b89ef13f2484ca0a9017244a2b0450187b70f6a39d4a2e93e3136a4d9c7928b1324d248fc8ee8ffb1c0e491c7fc8bcb175e4b8a681cb1f175e3792640cacd0f161ebc8b987b125aa2e645858ab9201228c48d089a10f4e39b44958da51fc206348c3929526ea467c71787b31c6e27e49099415202e48945608a030f6e1ed473a810528ba4f8c4da93671e4a2c4c934923f23ba3fec70392471ff22f2c5d792e29d4f022c5a4808725aa2e643d982cb049a38dc3d3818d020a482c7e3925b1ac22ebc1aa8ec917a63a9a6bfd02524122c2c3d88ab920121e2c51891a122e626843d38e6d125636947f087af1cd6067494a9375233e38bc3d99405253e041485181a324221edc96a87b51cea2e641658037049a38dc0c691151fa627bc0b4816b24ca35fca178ac1159a405c56a936d162649a4642901f1b16477464092a31ffe2d249118ba31ee22f2c68c8bc7175e2eda640c7a7031a041492d8baf06aa3202951c7a725461f0c1ad8f60a4fb416c3d687b50d6a44ec93e8779082a414c64e8d031f5d32069718bd3190140963c49209204a41d43db87b31c6e2c2c3c591a122e626843d38e6d125636947f087af031a041488a945d1462461c3d68a031aba4a54781937524f2022c0438085236a2d2473f922d0f6a2e643978ecd1a6e40fc1c4909d23da27bc6af89f9242649647178dd91cea2ebc5e987870d523a343c28c871d6e4b6c9e28ac3163e503a69bc7b7204a41d43c587af24f20214043922d0f6a1cbc7668e7517322ebc73f8bd301162d248da8a31234245cc4d087a71cda24ac6d28fe1031a461c94a93751aba1eb469b87b3049a38dc585810528ba1d2c3c291fb0e961aa43d687870f6609343d7818d278a368437b86f91d6e354c8448d5f268617ec34590b32286473a8fdcb1f23f647b486e8e9103463a748208ab72652246c8cf8dd91fe63132a07d40f1bc931367179213282a37928fdc085010e48b45cc8baf1cfe2f4c0458b490f66093471b8b0b0f4e0634082926502ee358492c91fb18f6313471793b3246a473c6f282a5208e50547b18ab7280e3a746398f54a4f31e2c8b987a70f5e063469b902520ea1edc08290a31cd63f4c0d1816b07123a7493c87b3049a1e9c8908c47245a4f44015830b061e3d7293cc7b517321cbc766878b0f5e45cc3d39025031a3f4c93c8bd30f6e39d49328a3123422684736892b1b4a3f848c3929526ea2c2c73581a3020a428c1c48e9d156e50546ae92591c5e1ecc0b4816b22122d24a2e87ad24a245d482d8e370d52470458f8baf1bc949e60b5816924f147063d693e323821de4224903b1a5134de81290750f6e1e2c3d791730f4e06340828e6d28ba1aa43a5939f2412461c69b87ad010e02148da8787245a1ed43c2900f207e0e2485491ed0882357c9038eb720b6105c9c68e1aa01f1edc3a5878b22e61e9c3d7818d204a48248c387ad1a6e0214043922d0f6a4cac73a8b99175e39fc5e98b0b159a3be451891a1134239b44958da51aba403c717808b16923f8494a9375236a5174354939f0f66093471b911520461e2c8b987a70f5e06343db90252412461c3d690c11cea2ebc5858ef9146246844d08e6d125636946ae900f1c5e3f8494a937520ea1ecc1268105222a5174820838f076a4ca499291ed21ba37642208d5f1d3a481c92e922b136a2adc48d84170a0e382c6cb91f8a0473a444f79265285e405c6f29225163e408c3bc9304a71b16649a94d3796162b3477c878b146246848b989a10f4e39b44958da50f5e39ac0ce8d5d201e38bc7f0929526ea51743db87ad0346357c08290a30d524e7c3a5902520ea1ecc71b818d222a3f4c8ba9265071227bc82d930b285e3a7489c8e350ef2405c55b8e7b1a6e2c7c5608b1321c632146c58d51271a2c2c3c58a31234245cc4d087a71cda24ac6d28d5d201e38bc3d98e37202e09343d7818d020a445485d82f521162f4c5d782bf169240729c6c7b517321cbc829935923ba4f0484d938d25420cdc5e98ffb1c0e491c7fc8bcb175e4b8a9ebd35f1eb940969049024988f42ec3d9824d0f4e0db41ac814f188e4f5c846908b271a3d946ad903721363a847c950258f121e2c3d7902501161ecc9418087146246848b989a10f4e39b44958da51fc206348c3929526ea35745d787b7049a2c2c88a945d277e)) (q (ReplayFast.packedGroup 6 0x39b44958da51fc24a549ba8acd259a3be46ae919f20364b8408290b913de27e49098ac11cf61edc3a5945d01161a348da87870f0a1aa475c939f21763b14805928d163e40548fb8b49010e4454905921b1f8e45d46b08b0920822ebc80e930b1b222f4c2b0882f1a6a10ec1a7940b0e4e48ac88c8d570386105c6b48fc11bbe3dac2fe85fb23123efa73cc7b50ed6161c3978d951cf217ec20b91ab0f6e1ad468e8c769c5b0eac584878b146245cc3d387af031a461c4d08e6d125636944fc9213158244545d7901ca5c341bc3c591730f4e1ebc0c691870f5a35fc082945d1aaa49448ba868d25c251743548d7f0d1a1e2c8b987a70f5e06348c387ad020a3554932906f156e28c48d089a11cda24ac6d28fe1252a4dd456692cd1cf6402c56089ef22ea49447358ef91aba467c80d8f031406445485d90b9202e1edc3a5905b273e41b46c88ec527c6410458f90351c263f1c5848fc516262e6c642901f1b1647747168bd3069e39bc1a193871692488c5d18f71225e34645e38baf176d38b68018e2d1fc6323c96d8c87136a4d9a970c7b727af416c9994e6f8f4e06340828c65224e04e484d831d1cdd3f163d385871f8a1cbc19093d6a04f405c91192251746409c5db8bcd25c141be6bf878b0f5e45cc3d3818d020a5174346906f232e1aa45e9904d239a189c12d825d23ee39c46b1813723e147363c587af22e61e9c0c6810520de465c5e991cd236e35fc8c38f9f207e4edc04380850e464e0c979831d1b9a31949534f9fa0de486c7cf506f9afe1e2c8b987a70f5e04140c691870f5a51749b78037275e4d44837862704be206412e824d1b7e48046b18d610f0a1e1c69787b70f6a46d46e392330b0e1cbc35a90330d3e3cd463c8c770a22144c70f8d1d02a23eda837c78b0f5e4ebc6bf91730f4e0634082803720de02143db92010f6a1dac2c3872f0d6a3cd463c91b71eba08646da90b31d0235847c7506f8f161ebc9d791730f4e00dc6bf818d020a35546b194391b6a1ed484d82190ed61cbc7ae91b71e6a1eda7c7c1351f1d48069798f36a32f35fc3c591730f4e1ebc082868d006e06348c387ad28ba1aa48cb862704be096c12e8e7123ee4cdc90087850f0e357c8ba87b70e964e7c885930b20b63ae48ad883920de44e482c92d7211a3fdc0a886e31f01465ea2e878b22e61e9c3d786a9232e3be43c58a31234245cc4d087a71cda24ac6d28fe10f5e06348c3929526ea35746748acd0f5a3c0c5018d7f222a517471b89ef0d1a1aa44fc921320e6406c90d903f07561ed45cc85870e5e3de4045928d236a47dc5a48b1f1cf21e143c384172356487c74b939f0d6a377c8378c770bf6498a74bcacd14622ec46f289b51d2e402a7bcc3ab0f6a1ebc3d3818d1ef1465e5848d7f0d1a06348c387ad1cda3e7c81f93b7236a47dc31087b7273e465ca2e878b22e61e9c3d781050d524e7c6bf808b251a2c7c5a48a3123422684736892b1b4a3f840c69187252a4dd46ae8ce91c5e42ec86392f11d8a4cbc4f78b9b13f2484ca178baf1bc9465e3da906f0b0e1cbc21d91971d36105c67291aa9a830c5c9c053b7a07e51743c591730f4e1ebc08286a9006e06348c387ad1afe428c7358d5524a2068c8ba87b70e964e7c82d906d20de14f49809381211a46dc0a78fbf23be43c27cfd45d0f1645cc3d387af020a1aa46bf868d031a461c3d68e6d24163f1c8ba90410f6e1d2c3c3939f1b224c2c220843b0a7e357c2b0925124564e5c73891b51aae105c8d58ddf19ca12342e985fd23123e7a90dd45d0d5235fc346824d0f1645cc3d387af031a461c3d6810524163f1c8ba90410f6e1d2c3c3939f1b224c2c90d8441087614fc76f8d5f0ac248ac9cb8e710c6a18b46ab878519464edc3728d409aff17143c492091afe40943c587af25aa021c0428e7f20114b56a2e87b70f161ecc12687af22e61e9c08290250f6206348c387ad0f0e41d496a87b5059600dc94f8e6d214639ac6aa9251034645d40b4816b07120e3c82d925b22960d6c6c78d4f27a21d9c764909b041a358c7c593c123ce4d9474191610e963c8489d8f0ea0131e2c3d78baf01162d243d991730f4e04143d891b516162ae48048a3123422684736892b1b4a3f840c69187252a4dd48cf8e2f0f5a41d43db92d50f6a39d45cc82cb006e4a7c71b911528ba2f4c7838389074a47b486e89ef1abe068c4fc92112546484c14f94151582405c6f2901d163e2b342ce927526921d2c8c082db2792123c7c24f078f161ebc043808b16921ecc12691730f4e04143d891b5031a0b2c94f925b1e0e0d6ca0d8e91010a021c3d887a7006e06340bb8d6118d631ec8c88c6d25e93a468f690dd1d224b2416d81a30f660b2c6a793d11f12085c719541b8f621ecc126878b0f5e45cc3d3818d17a62ebc5858ab9201228c48d089a11cda24ac6d28fe1230e4a549ba919f1c5e1edc96a87b51cea2e6471b8acd0f0a506c1da8e9113de49946409428a83751743c587b3049a1ebc8b987a7020a1ec4354818d24b60d6c8a58b0b1572402451891a1134239b44958da51fc2461c94a9375233e38bc3db87ad0f0e41d496a8b990f6a4a7c88a941b175e1eb473a87b3049a38dc58589a124ca35844f79415158231ec80b8de5203a4f4458f93631a76387c9e2541ba3da43746af93d11d6e506a787cd471e1d) (ReplayFast.packedGroup 6 0x4c343db81050f6200dc84681512176431c997836125e61eb47818a031afe44547358d5524a2449c8ba816b136a416c9b38c872332402c80b93f517a6350412d824d16922c2448d921716263f7c9348d8b244635448018e7526b2366469c8ed31ff64b947204d418f161ebc8b987a7020a41bc3d892f306c200dc6aa8e6b224e05ac9fa8bd3146246844d08e6d125636940c691871aba3f8494a93751572467c4f789f924262b049ed930d2176431c9978acd1406445484689b526ce321c8cc900b202e1eb40d1945d24a21edc0a793192602477c6a0878b0f5e45cc3d3818d20de1ec401b8105211a053c1b093191cd6068c98091df27024bc41918fc7246e3dbc9648c891eed35065cd8d410f5a3c0c5019367190e4b6c8ba905b15721ec4820838521222ebc91b8d391da64b246458fff162a2d249714d419c263f1c58483a71a8239849088bc3175e4312971d269205648fc9719026a057246c815506f8f1235fca2e906f25c2189c12d824d0d1a41c43c587af25c235fc346862723ee41bc55b878b146246848b989a10f4e39b44958da51fc21ebc0c69187252a4dd4970824d161227bc4fc9213282a2b0408290bb1aba467c717825d2166357c12d8b4904be35fc31387ad1e06280c88a945d1aaa358c8ba838b005642340a48151265e26d480b9367190e4b6c6f68b1324d248fc6a88d2b214e1edc5e9905b1f961a343b5935923653f2e8019223164e2c7c7e58efa9a571e2c3d791730f4e04140c692e104ba358c015908d230e1eb4859825b02a2355469591751afe517434687870f0a357c9b786270d524cdc3db910b20b61d2c6928d9120da3ae4259849f1c2e3e042398dfaa0e341c42308e38a5c341bc3c591730f4e1ebc0c691870f5a35fc0828e6d28ba4b8490687b50ed6161c39793d7010e4dbc34691b524824d7c3db878726661ad479a8d3518ee326c8db90451eba077488792e1241a35fc3c587af20de4f5c34687b7266645cc3d387b50ed6063408285870e5e4d7c35a8f35236e3d746be90f52482021c8c387ad1cda517482083b5076642b43da876b0d6a31dc37c85871b9e1eb49b7872f22ea358482d8edf1a621b849a68cbd25fa39f43c28d3ca15b42b4905510f9f8e443c99a8c991a624c0c9a69165197246ac3c294249a7b34f493b50ad8f6a1a34856872f225246d435485e71d8246ac21d8ce5091e3df474d53d79afe1e2c8b987a70f5e06348c387ad020a51746aa925122ea1a349eb87b6a41b4b843c591730f5e483404290a717a641bc55b878b146246848b989a10f4e39b44958da51fc21ebc0c69187252a4dd44f789f924263b141d58b09282a5174906808b1afe46d47108b1f020a42e48718d5d233e2b049ed930d25d22d2491f8d510f5a42ec97087b70f0e1aa434687851b023c0c50191151f8a1d2c7108b1f0d1a2d248208385175e47b46f28d5f17363ca4856924a9f8b3f148019223164e2c4c6f692db190e26d49b350a78f5e1e9c082834f214e33d494780e9026a3d6a925c6b526493b163c587af22e635fc970906f156e28c43d3818d230e2684736892b1b4a27bc4fc9213158246847f0929526ea4f6c6ae919f261a4834a2e808b236a1edc3d6936f010a021c0828f0324163f1c0b48d612082429c5e98d31175e1eb43c38e21163e2d2455b8ac127b642ec501892b0f4e44544d090b90d521e14762874b0d1a161c397924b19ae4e2465e93069d8b2e6c6c08de51db24b6c64389b526cd36065e18bc51b023b143848db0a41b45cc3d3878b0f5e04146aa917528ba06348c387ad24a24b8473587b720b605a40b590a717a635fc34681a3214628c48d089a11cda24ac6d28d5d1fc24a549ba906f156e467c4f789f924262b049ed930d260242ec90690b90d52377481f83a707560e145848fc51a362e6c71a868d0f5a186c9f190110ef2112481d8dd09c6b2c7c5d78e351bca2d2485e90d705c249cc6b18359029e4e2c18e8f589bbb41bc3c587af22e61e9c0828d7f031a42e46aa917528ba461c3d6925125c239ac3db905b02d205ac8538bd30d1a4dbc0d190a3146246844d08e6d125636946ae8fe1252a4dd455b919f13de27e49098ac127b64c349808f03222a3f1c8208baf212237746ca8b9b22f2280c4958c87136a4d9a8bcd2db1bda3b648bc874b202216747a99306a2f32c7c81a9179169242f464f90d71e1a49ac6b1908d25764e2a8bcd179031a44848848efb163e37947558e4924f63dec06a805d1f4545e691f8b0925c62c4c8bc4e358e962f0c5e28e351c920ccc2ff841505b6317c9695179964e409a77dc7ad0c363bec808844922f14b86837878b22e61e9c3d7818d230e1eb46bf8e6d28ba4b8434686a9236a47dc3c287871cf21e2c3d792e1011635fc346945d236a47dc31086a9251a2c7c5a48ef9146246848b989a10f4e39b44958da5031a461c6ae8fe1252a4dd48378ab7233e2b34966901b0f5a3c0c5018105222a42ec85c89ef202a27e49098ac11cf6402c81a923f1aa21edc3a5939f1d8a486c1d58b09162632149118d991c5a2f4c391912f273e1eb48208385175e47b49758d5f17964c2c68c9353178e105c5db8cdb17464c945cd512f9f8a2e6c5d18f71225e34645e39031205a3f8c64792db190e26d49b3521b8f1645cc6bf87a70f5e06348c387ad20de2adc51891a11342))) (q (q (ReplayFast.packedGroup 6 0x3c8a6d4d45d0f1645cc3d387af020a1aa47368d7f218e1ed43b587ad006e4bcc83a818d1ec23d8c97d8367236e15f47a587b70f0e1d2c37c86f70f0a36a482c91b527223adc84492df105e19a424693b4a0b31aa43d687af031a49446aa8eb722ea456c82c84b3257a3fda9cbcd7f218e1ed43b587ad0f1645cc3d387af020a00dc9799075031a51741e5808b04b64e5c9be82c124a245d40b4816b21e236348c790631f7e04dc8a08c7b0f6e3dd482d874b229e4b7c9938f509f7f1eb43da876b0f4e3d847b192fb06ce46dc84d85871f7e3d4429f929b264e1eda863c78b146246848b989a10f4e39b44958da51fc24a549ba87ad1e06357450187af020a00dc9799075031a4454a2e90bb05ea0bf417d90c7270242345e98e8113de4cbc18983091cd627e45e18137242626d492c9367190e4b6c56193db261a450471387af0f4e3a0473581a3031a041401b908d06c2431c9d793fd1c2243841e191e326064cfa713cb49146236944fc92130f5a3c0c96d8ac317361ebc0c68e8124a21edc3c48e270e961aa4805920926fd4cfe0ee933ea6ff2ebc3db87ad26fe37948ba8b1f20b650743bc859d26e145063d78e81079645047274fd3871e0e347e952f3a41217143c492f29c2338443d752f3a5e61ed43db86b528ba1e2c8b987a70f5e041483787b1031a461c3d6878727ea4ebc6bf876b006e39b435491ed0f4e1ebc08287b520a21aa435a8787275e4d4401b818d1cda05a40b58d611b7e37c40ef8db52556426c7d792fb208a34d4829841518c246d48d5878526c931860a7814b0f5e00dc0c68c610d220b1c16992c918b6186c8a98f38a3db47b47e98d5f236a1e1475b8faf21363f243138dbf23063d5c7a591b71f1e48127e4cd7f0f6a1dac8b987a7006e1e2c3d7818d0d6a51740828fd3236a47b46af86a91cda461c3d687870f0a3adc7d78585213602143a58fc91b6a410470293fd1f564cc4994942d0bd21c6c66d91ab248a35a29facd7f25e61ed43b5878b22e61e9c3d7810520de1ec40c691870f5a39b4a2e86a927ea021c8da87b70d6a1d2c9c88f2b0c4e09741268dbf216634bc6af942d082e328c66e859525be34a48a5935902a24daa795d45d0f1645cc3d38e6d0f5e06348c387ad020a1aa49fa91b50f6e4e443a592f30f6a1ad46bf90511e5651743c591730f4e39b43d7818d230e1eb4082906f0f621aa49fa91b50f6e4e440458d7f0f0a1e1c3a58eb925e61ed435a8b49010e2ae451891a1134224ac6d28fe1252a4dd456692cd0ed62e646ae919f006e280c8ba92651ac227bc5608ddb1b860d9c1aa92df17a632cc21d8fc70e961ad473a90510d522b349b787a720824ca45d791ad274e33ac6fe859d23f22b8462782171f3946b65d793291cea2b348d68f7f23264dc42ce91f89f8f26d47df8fc726ce46dc7929205201605245d78cb49b871e2c3d791751afe1ed43b591730f4e00dc0c6810526d63d747bf8151236e4d646e14f2ba3da3f246af90411e564ca464e943f082e4d4a9c8c4152722377a65acb49196632d48c991c923ae47e480b90c527ce2c246768f7ca7eb4bcc3da906f0f1645cc3d387af031a461c3d681051cda51746aa925122ea1edc35a874b20b64fd43a587b50d6a1e1c3d78d5522ea063492886a920824c9420a8cf71bbe12cc3068e3f0f0a36a29fad3f51692096c7e391730f4e1e2c3d781051aaa45d4a2e818d230e1eb4928905b02d605a473581a321461ec43548d7f1cda0b046c6918f1ffe31fc1b3836506b64b7c3e18cc721f6325c6fe9166a7eb51743c587af22e61e9c0c692f3020a41bc3d880371afe1ed43b591870f5a49446aa91750f6e49f482d86b51cea28c48d089a11cda24ac6d28d5d1fc24a549ba8ab9233e2b3496692651bb62e649fa836706aa4b7c5e99433175e47e29fad45d0f161ebc8b987a7031a4bcc082906f0f6200dc6bf87b50ed6461c3d692511aaa45d43db927d20b639d451891a1134239b44958da51aba3f8494a93751572467c56692cd24ca376c0b581691cd62e649b5815102724d649fa8ed317a62ebc8fc52f3a0de1ec43c587af22e61e9c0c692f3263250e49d78fd3010a3cda98cd45d0f1645cc3d387af020a41bc3d8818d230e1eb451889a11cda24ac6d289ef13f2484c8d08fe1252a4dd455c8ac127b635748cf930d0f6e1e1c01b8361263242ec863932f25e635fc88a8acd0d52449c0458087010a3a048da8b491b7e071c9808c650f0a4fd46c08bd31db641bc3c587af22e61ec49799127010e36fc74081c728ba28c43d3818d230e2684736892b1b4a27bc4fc921323423f8494a937515722b049ed8d5d233e4c343db87ad020a1e1c3a586a9011635fc8da87851d72384c98091730f4e1e2c3d7818d020a1ec401b908d029e0d8498c8d7f25e2482c7e3923722ea0ed496492f723be37bc97f8c891edd384e5cd8361010a31949fa8bd3217636049808b49159a2b5401b908d029e4c64863932f1e06280c88a8e13159a1ec401b8ab9076a0e145d791df246e3dbc9649211048643248fc4e139c262c24a0a9017244a246c6d18b1324d248fc8019223242e3f7a76dd1ed1db6482c0d18b09074e2ebc9089415202e4072893cacd0f1651748b9906f14621e9c3d7818d230e2684736892b1b4a27bc4fc921323423f8494a937515722b049ed8d5d233e) (ReplayFast.packedGroup 5 0xbf417d8e811cd642344da9367238a484c56093db261a04140c690bb02924cbc0d18fd328ba1eb492887b70f122ebc17a8bd31e06280c3d883cb04b64df47868e1113de45d401590d722b2321c82d922d159a39ec15b92db17361aa477c874b2016322c9cf9139202e2c5425893e31c3249a458f8d47203e41fc78e8b08a11b1e2c3d791730f4e4bcc17e82fb1d0204140c6908d187a48246b1522d86260c347ae508d8f4e4234015922c9b531e2c3d791730f4e06346d49209230d36a69048da91e0a1e2c3d793af272e431c8b987a7020a4bcc3db92fb1cea0bfc1808e109ceb1e2c51891730f4e44544d08e6d12563694a2e87ad1afe1ed44da9367238a484c3a58149029a4cbc3c48e7516922e648d08fe1252a4dd47818d5d14064bcc83a8bd326b246d45d7932b0f0a4ee43da90510e961aa43c3876b26de31dc3978ea50df21bdc9a69089197a17ec9c753b995724ee435487850e961e1c77e90ff0df21bdc3449088a7732c7c8cf8ac127b64c346f2900b2772280c495936713de321a9acd45d22e61e9c0a4815126b234e40a6932f1afe1e2473a8f0325e641d43c58e6d12561ebc0829115134228c47358d5513de49944da9259175e4d9c643891b25b62b0c9ed930d1dae4db48058de5163e454c7a9942ca5f736a4863939716921e2c51891a122e626843d38e6d125636946ae8fe1252a4dd46bf87b5006e4bcc83a876b0f5e04140c692fb0b0e2ae48cf8f6318d2426c6328f6106ce46dc7a5857d0b0a0d6c1b2904d17a651743d687b70f0e2e6450191150d521e144da9367238a484c56093db261a3f748da8eb71abe3bac6368d6c9fbb2b04a2e86a9175e1bdc3c38d7f0f1239d478192f320ea1e2c3d791730f4e06340828e6d222a28c47359251034627bc75b8fdd190e456c9dc91532016415a6d4d2090f6e45cc3d38da902a20524a2e878b0f5e1aa451891a1134239b44958da51fc24a549ba8d5d19d22b349cb8b49218e2e643da87ad25e641d46bf91151cea1e243a5935923264e0c55c92cd203649f40438085236a39fc9c88bd3175e4cac69489b526ce471490993b123f149f68b987a71b5205240a890c70f6a1eb49ac91930f1628c48d089a11cda24ac6d28fe1252a4dd46ae8ce9159a51746bf92f320ea1ebc082939727062ae4966901b1a721e2473a814d265e2d243b58b991e06280c01b818d222a49446aa89ef22ea49944da927d15824d9c9748f25190e489481a92db247e322c8ee8b152056488c5d18f71179634645e38baf176d4ec630d93b0a7071ed4828874b0f0e1aa43b5936f18ee4e0c397906d0df21bdc251934d0882456c20b8785227a)) (q (ReplayFast.packedGroup 3 0x161c3d7818d020a4d548db935f1ec642d469a90450f6e51746298f5d066e39d2a2ed1730f4e1eb43c587af031a0414a2e808b26fa49448ba905b0f6d46866bf8da90f621e2c8d0917313421e9c736892b1b4a3f848028a31156e36b494a9375233e1eb47818a0325e61ebc0c68105222a517485d87b70f1242340a4932f136a4d9c8e2921315824f6c9868e81169238443d687791df5384658f92090f5e0bf417d8baf05ea2f4c3d3818d020a44545188e11005627bc9168c8717364b6c76c8de517860c0c18491a69d031e2c8d0917313421e9c736892b1b4a3f848028a311b522adc6d6929526ea467c88a87af25e6) (ReplayFast.packedGroup 1 0x1eac3d187a922e61e243dc51738b8a1e2c3d791730f4e06346bf9209230d35fe9048d7f0f1645cc3d392f31b521ec48d087b50e5e1a3485590750ed6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008008000000040001000000000000040008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008008000000040001000000000000040008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008008000000040001000000000000040008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 102, 156, 174, 207, 219, 235, 251] 0x800080008008000000040001000000000000040008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
