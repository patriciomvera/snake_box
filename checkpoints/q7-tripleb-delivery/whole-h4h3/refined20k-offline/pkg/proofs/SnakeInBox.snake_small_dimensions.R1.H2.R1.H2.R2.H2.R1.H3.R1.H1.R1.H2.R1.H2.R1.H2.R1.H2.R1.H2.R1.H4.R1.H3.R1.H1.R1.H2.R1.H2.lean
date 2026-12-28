import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf3de0258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11d80a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x125643484)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1338b6)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdbdb035e)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ee76282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18620c21803)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xcd593242)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13466127c)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c6b8c7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1368bc)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe65c5250)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x149e8c288)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 43 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5d03a)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x109145) (leaf 0xfb5ef3dc)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11f88e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d653278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1722644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x110e1a432)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe0dba24c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x144e82502)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19a2744680d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x106605262)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xd4da2246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1408d0)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb5563234)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x10815d) (leaf 0x11de34270)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12a8a4)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14f69752c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 10 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x11e88c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12964b276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xea1cc32863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10e615266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12689c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x141e7c4f6)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1035ff3fc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd159b244)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x136e664ca)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb155b2b4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1378be)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x129822)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14ce9228a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 34 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x610a212422843084)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfe5f525e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x120890)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13165b27a)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x113e2043e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe35bf37c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1448d8)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15a29416825)) (.fork (leaf 0x14224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd85a9248)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13be70280)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb956b236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12b8a6)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15369f28e)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023f47d8bd)) (.fork (leaf 0xf61cc3583b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf5de4258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc05792f0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13b846)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10d613266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xdcdb2362)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x140e7a284)) (leaf 0x1f63bc768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19222424809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xcf597242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f84e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9028a)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x72064)) (.fork (leaf 0x14622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc758730c)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12f65727a)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1b22e44c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe25bd24e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x145e84506)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xf616c1d81b)) (.fork (leaf 0x13e2444788b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x132834)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xd65a5348)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x11b806)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11fe38270)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee5d5254)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14785e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5602c)) (.fork (leaf 0x1021f43a86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12e82c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xc3d802fe)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13c8c8)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10fe18268)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdfdb824c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x142e7e4fa)) (leaf 0x1f63ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x137e684ce)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb355f2bc)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11be3026e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea5cd252)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14685c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f73ec)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xcb58f240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x13365f27c)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722dc5a8b3)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x114e22442)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe45c1380)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x148e8a288)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10a60d418)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12581a)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13d673282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xbc5712e0)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a844)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1488e0)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f636c5d87b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf4de2258)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbf57723a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x126645274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x20230440841)) (.fork (leaf 0x1aa2744c895) (leaf 0x154878))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ce12266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x142854)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1322240c809)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xce595242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11762726c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x14585a)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x6704e)) (.fork (leaf 0x20220438861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc6d8623e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13d84a)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722844c889) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11161b434)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12781e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x145683504)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x107607262)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd5da4246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a66d280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb6565234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11ee36270)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xed5d3254)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x15069928c)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x4e01c)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14a864))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf8dea25a)) (leaf 0x37c3f8600bf1742b84f03e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc357f23c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12a64d276)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c440871)) (.fork (leaf 0x16e27c4b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x134838)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdf5b724c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14267d4f8)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd1d9c336)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1376674cc)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11ae2e26e)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe95cb252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14d69328a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 20 6 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 34 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x640a813024043084)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfedf63ea)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xca58d240)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13e8cc)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3ac568ab)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x114621440)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xde19c17827)) (.fork (leaf 0x1a224446889) (leaf 0x152874))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x109e0c416)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd95ab248)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141852)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x122e3e272)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf0dda256)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1546a128e)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12d8aa)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc157b2f4)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xce19431823) (leaf 0x128649276)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e2644b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10de14266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdd5b3364)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14167b4f4)) (leaf 0x1f63b4758ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x102dfe3fa)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x122894)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13666527e)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63cc758e3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c69128a)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 34 3 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x79072)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f82e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13065927a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x13e2744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11361f26a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe2dbe37a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x146685508)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14227c1081f)) (.fork (leaf 0x11318f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x108e0a264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x124898)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13b66f280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb8569236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1398c2)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeedd63aa)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15269d28e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x5a034)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xfadee25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc4d82302)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12c651278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110619430)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe05b924c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x144681286)) (leaf 0x1f63ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13e25c0f817)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x105e04262)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x123896)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1386694d0)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb4561234)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x138840)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeb5cf252)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x10a175) (leaf 0x14ee9628c)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 21 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12620c09803)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf83ee)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x121812)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x133e6027c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668c5)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x115623444)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2644a893) (leaf 0x153876))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10ae0e41a)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdb5af24a)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13de744e6)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xbd5732e4)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x124e42274)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12c828)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1566a5290)) (leaf 0x1f63cc758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac6d87b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf45e1258)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11d88a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x125e44274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10c611266)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdc5b124a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12222408809)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcdd94242)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63ac6d8cb)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x116e2626c)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe65c5388)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x149e8c516)) (leaf 0x1161ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 43 7 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x6604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc658523e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12de54278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1b22644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11161b268)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe0dba372)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x145683286)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x106e06262)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xd55a3246)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x139e6c280)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb5d64234)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11e635270)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xecdd2254)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14fe9828c)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x87)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf85e925a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xc2d7e23c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x129e4c276)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10e615428)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdedb624c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14267d284)) (leaf 0x1f63bc7586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd1d9c244)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13766727e)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb1d5c2b6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a62d26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14ce92522)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2402803004003004)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf625e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc9d8c240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13e84c)) (leaf 0x1ea3b472865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe3dc024e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x147e88288)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd8daa248)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13be704de)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb9d6c236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf05d9256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023f460881)) (.fork (leaf 0xf61cc2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d82a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc0d7a2f2)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13b8c6)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10d613424)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdd5b324a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14167b284)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2444688b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x122814)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13f8ce)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac738e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11862926c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14be9051e)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x73066)) (.fork (leaf 0x18622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12fe5827a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14227c4e89b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1358ba)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe2dbe24e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x10c16f) (leaf 0x146685286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1422741081d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1328b4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x124818)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb7d68236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x139842)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee5d53a8)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1478de)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x5702e)) (.fork (leaf 0x1021f42e83d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12e8ac)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc4581300)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12be50278)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e27c4b817) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110619268)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdfdb836e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1438d6)) (leaf 0x1f63ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbe15c0f817)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x123816)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13866927e)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11a804)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c63126e)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x108175) (leaf 0x1468dc)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x11620c05803)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xb212422809) (leaf 0xffdf825e)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xcbd9031e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11562326a)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x128820)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x148e8a512)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10ae0e264)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12589a)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13de74282)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xbcd722e2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a8c4)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf25dd256)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x155ea4290)) (leaf 0x1f63cc758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 47 3 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x110a1f)) (.fork (leaf 0xf61cc3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf55e3258)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbfd782ee)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x126e46274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1548f8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ce12422)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdcdb224a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1428d4)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15222414809)) (.fork (leaf 0x15626c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xced96242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728e3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14b68f28a)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc758723e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13d8ca)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b22844c889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x111e1c268)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12789e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x145e84286)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x10f18d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10760740c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd5da4346)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13a66d4d8)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb6d66234)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11f637270)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xeddd4254)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x150e9a28c)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 39 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x4f01e)) (.fork (leaf 0x102a03) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf95eb25a)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc357f2fc)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13c848)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023e440879)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1348b8)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdf5b736c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x142e7e284)) (leaf 0x1f63ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd259d338)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x137e6827e)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb2d5e2ba)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11b62f26e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe9dcc252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f725e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xcad8e240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x132e5e27c)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac5d8ab)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x114e2226a)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x148689510)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x620bc1682b)) (.fork (leaf 0x1a228448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10a60d264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd9dac248)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1418d2)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf15db256)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x148860)) (leaf 0x1fe3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x85)) (.fork (leaf 0x1f61ec3983b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf75e725a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x11e80c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128e4a276)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10de14426)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12681c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x141e7c284)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd0d9a244)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x136e6627e)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13783e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14c691520)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2102202402803004)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12f8ae)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x120810)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x130e5a27a)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da394568a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe35bf24e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x144858)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xda19416825)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10960b264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd7da8248)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13b66f4dc)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb8d6a236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b826)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x152e9e28e)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x5b036)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x107145) (leaf 0xfb5ef25c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12ce52278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x110e1a268)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe05b9370)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x144e82286)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2744680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x105e04406)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xd45a1246)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x140850)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb4d62234)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1388c0)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12a824)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14f69728c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14620c11803)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1005f93f0)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x121892)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x133e604be)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8c5)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13683c)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xe5dc4250)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x14968b514)) (leaf 0x3dc3f8780ef1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x133836)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdbdb024a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13e675282)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbdd742e6)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x125643274)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12c8a8)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x156ea6290)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 43 6 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21d41fe444198ca0a44633443f90fe071a21ec82103d6107a035cc3b187a1e043c1823e80d301a4035881688772e0c5cb443997ee0a3c5fc4435990210d205dc81703e202ea21bc5d5103d10962128c8a886b109464444338eda1dac41c42f785ee2092218c6550cd110be3b2882a885b17642ea416b9032160c0b58580885712b423d44298a6e08fa213cc3b06ba30f2212cc850532321a210c5491055106620c8814883f20840d081c482f705ec40d441b829205f411f4419899622ac2644413829a08fa0e4c1c910410f5e1eb8826838b071441041cf839e2082203c24b048a08e2202c48b104d100613d85310ac614aa1ffc1cf110207221fec17510350fee2fd860310710fa62678814877f1b241df43e58de21bb441c43d7840e1abc1dfc6cd047d0eee269881487671f843ea83ce87630fcc1e343af878e0eb614e829b0471081e41386ab040e1aba1cec281050e08f21cdcca319650b861708af6872f0b8457a438b85c22bca1c3c2e115e10e161708aee854b0a94504437b854a281a1bbc2a514090dbe1528a0286db0a94500410f821e27ea1b5c10f13f10da608789f686cf043c4fa4361821e27ca163c2c713b90d7e16389da868b0b1c4ec4343858e275a1a0c2c713a90cfe00589cc867b0b9c4ba433985ce25ca19ac2e712e10cbe173896e864b0b444a942d985b2250a186c2d912810b7e16f893485df0b7c49942b5924a0bbc15a891686170bbc4894305901e119207cc80d01f10c0e40b806706030bd405b42ff8a1a143c41c42fd8176205a174cb09161608d611a882485c32bac0008aec85ab05c440d41119022043408842d39036012c412406b893601ac40f42c793a209ec4e9410f93de27c4086c81b021a043c40f854b10550aae4ef887113c10aa65058a0d054f04ec40d42a593fa0a344ff4095897a025441040b3937a26ec4c7886b132102c64d280b1134d002e00589b7134a269c08b800b05c60b9c4db80b312ca25d44c3800b05ce0b444db80b3137226744cf898f1322260c4b982fd12c5045e4bc886712f502ce4d389a512b621744ae400b85fe02cc173897705c625a4170895905b2252408b82a705520aac16382a5001632c465788d88017002c47342a5854a23d2163c2d311fd0aae163890c85530aac48e42a7854e24b208bc2d5127502ce17382e305a20b6416f898b131a25e44bd897512ca259c4ad895d12aa250c49a80b3056a0aa448a89171222241408b89028167249448f892101660ba217fc2e705c60b444d089a3131e2644178898712ea259c17ec953129621644a642f19322263c4bc886312f50bbe17789010482240a177c2a912090ba6272881685cf25ac13e896c85c70b44170895685a30b8c17382d1056a0aa449389291242245448b8911120a045448142e785be24da171c2d912890b8617082df05aa24e2170c2d9128d0b7e497800312610b6649e8257127d0b5615382d112550a9e15582a712350aae16382ab12150b1e16982c711f90b4e16982d5195e32b446b42d580162392169c2a511e50b4615382b512310a9e15582a712110aae16382ab11f50b1e16382d1195a32ac46a42d18016238a163c2a511e10ad615382a9120d0a9e15582a711f10aae15582b5195632a446942b580162382155c2a511dd0aa615388f705520aac6538ca5119d0aae00588dc85530a9447542a7854e0aa46548ca711a10aa600588de854f23b4152c81111d1002e40688da8013002444d800a8547002444c800a8533002444b800a8523002444a800a851f0024447800a800f0024442800a800b00144248006851b0014423800684fb0014422800680070014421800680030004420800284f7000441f800284af000441e80028483000441d8002847f204c4078834847b204440688328477203c409883084732034408882e846f002c40580088453202400542238fe2002a10fc7170015087638a800a84331c4c00542138c9e001a106c64d000d082e32580068413192400342078c8e001a102c645000d07a6321800683b7190400341d58c32002a0dbc55f000d06b62ae8006831b156c00341898ab2001a0bec557000d05ae2aa800682d314a4001415d8952001a0a6c4a7000d05262528006828f128c00341458942001a0a1c49d000d050623a8006827f11cc003412d88e2001a08fc46f000d047622380028237111400141198886000a08bc4410005045621f80028203001c21e800481ef001c21d800481db001c21c800481d7001c21b800481d3001c21a800481cf001c219800481cb000c218800081c3000c217800081bb000c216800081b3000c215800081af000c214800081ab000c213800081a7108400440cf883e0022065c419001103261fe8008815b0ecc00440a784820012052c23f0009028e11e8004813f0834000409d84160002046c209000101ee103800880f3047c0024077823a001203ac11b000901ce08c800480e3045c002406f822a0012036c0ed0001015e075800080ab03a4000405380f20012028c0750009013e0398004806701c4002402780a60012012c04f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2b621b3c52f15cd0d0e1c58343064a2b5a1a1c52f15c90cbe1c3832f064a2b52197c52f15c50c361868377022e279c1b4430d8552284a185c30b06de0d9c1a189e486170aa450842ef865e1434202830d05de0c2c29844ef8a7e207222fc45f00722052268cbdb17b21bd441343af905a0fbc1d7448b905a0fcc1d742f1975e2ec426882f085c720ac1f782e288ff0004277442b8ed61db4245847e81df09ec09a810901dd095e12b842a87631e943dd879e83ff07bc0ff429f905a0a7c1d844cd902a133445283ba83972084222887b03950f4640e85bd114e16ea1e5c82d07a222041e543cf879e20b21e3c3c7105916ce1e8882c868f0d1c41545ad8ba6207a2d5c5cf103d165e2dc881c8b2716dc40e45918ba2207a2c7c5cd103d001e003861a8b0f000430e458585221f222c1c761105516063b4882a8af71d8c415457185321fca2b4c75f105510763b3882a85470a8c20e44cb89962052264c4c9102915962668814895709f425545618d5a209a107c001041d157e35788268abb19c4411455b84f603ba2acc28d0ac1016612b8058815302a440a40ab81562052131c2631045153e120802882ef05dc40d426184c2208a121c00504850d261a4882a86a30d44415434f869e20aa1a6c34d10550ed614883b482e705cc40d415982b220620a9c1531031053e0a7881882ab055440c415782ae2062295c27b0a5506ce0d9881e836b06d440f427584ea2092134c2691045099e133882289f7161440c44f98b02206227bc669104509ce139882489eb1f3c41644f38b6a207205cc0b9102d02de05b881687930f24416447b839620820e6c1cd10410ffe1ff882088c713dc40b442384ae11ea1a2c4fb102d0cd6279881685bf13e440b403b89ea205a004c009084500e601d80391046118c40c4117868a045c4e289c7137a26ec0598335022e271405989bb137a271c2828817134e26ac4ca82df12f202544bd4335902a033440b89a51356265416f825b92f213144bd41178a9e0cd44d389a5022e0cd44d285590a9e096c16f899712fa0cbc2868405061a0bbc298830b121e213c4884559866a26942a788151322265412d82de822f263c4ca811705bd096e4bc808112f505460a8881884ab095412d823887eb20ac1fa882b02160a922abc8150bf212241f445559036040c0bf817a86270c4c11c40bd817a205a2a9c6d10db220e2298c53112450cd619a89ae8a33146463d45518a3231e22a7c33513611016202894e8a1b14344af454d903e019c0fb81b08a9719ac4114543903a176c2dc454198ba1ef462f453d96be0a245b044c784fa121c36e84aa88932a542ef8a96867f2ebc3678bb08673001411e432595a207bc56742fd95462a9454a8a971512220c54042f18da620e2173c5cb103d0996132882285c708cc1a8417982f2206a168c6cb0d8e20e2093c399024e0dd20fec65908aa19a20fac5630ace08ea0f7c1ef03ea07f440d41f58c1e205a0f7c82103de07d440f8613102d0b1e41081d70889071e41081d7038e0aae0d581a9047109e613c8824854b0e7c25e410f84821122060c81d0b7a22c42dc409f8a6616d2036c06d013e08e2058c68f0d1608ea057c81705fa216c060409b96be0a4c5b0400b855614f4152810f05b227b41638339064a002c16882e305ce27344dd89cf12f20bc4057897b12f226f44dd894b129a026c2638814815f254c4b380b112f625e44de89bb12b6257405784d7102d02c64ba896312e626244ce80b113650c961928983067e02cc4cc4339867e02cc19c899d136a002c4e7453d8552285a155ca2b145214f450c82ab143514f616c89e906d60dec1afc2a914290b661af853d066a26d416c8339133d14f64e58335135e26944d389c9137a21b44dd433585b2266c4cc82f105bf0ad44bf42d9856a0c944c242b5866a14f42a082d905be14c415a4541880a254229ec50d12c114c6412881b1242013448f452f95ba001c56f4529962e001458c4527964a197c593451f97d20bdc5f5451d8a3a315c3db8c548a3b208c28e8c550f72315a28ec81918aa0e3c62b451998ee129463a451799260a8c64a433d9936002464e4339864a262419e850d05c62592192c3390a2e101419245178a1a258a202c94b103a10144a642a994160aa44108569141906c60d8881e8a1f14ec2da450d92b601a44ae4175937626f4290851b047d05c641186570dee114c3344071903605c4038817489df08b412a820e89d316ec40e44e58a7616ea26fc7ab0f3d050e40b8143095a12bc11d44dd8e8222fc3a144d58d52209a269c5b3103913465d78bb10db6209a1e6c3cd1059133e40b82d30602209225ec233068d12a639187250475129e1538565104112963ef881c8287205c27a8143094713fc11f44a189a220521acc35906b608f224fc083010a08e224ec323064208e21bcc379070220da24dc6770d0208fa24bc7d10919124e41386af117e1ac20a1c81709ea050c279448d8d56209a245c51d0a3e20e223fc7710eda1dac3b7823f0a2e146441c447d98761dcc61e44798dae1b7411f4477904207c423ac12307fd11ce415822b06b20d2e1a88875069511c62c88597107111be328823a88db31f41fc8c7e88d721cc0bb44658e561ca411d427784ee209222dca4714b902fe05f8816888f1acc4134445838e2082221c81b02f6)) (q (ReplayFast.packedGroup 6 0x7ac38546218c42161a3b3cc2f187d063e520818f14851d960b386928ec720742ed848705690c2e5c78ba317710ad640e8593115a165a059c2b501660c2a114c1d7045220723b0c39b00720bba3afcb690ebb2cf45a947579482061c52142c5975e0b145d84755903208f433280310d251d0660e8c2e8e5f29ac539452d83e20722233c20308cd11e60fa852c833f2ebc23c8bb0828f111c0a3848c833b06740cf82388e5b20840eb812303911cae57c863315f51c7e31787468e2f2a542f48a968a5b14b42954715919a13d2384c6410cbe190c5e88645072e1c22388c5d70e211c4e389882a8d3314e43b8873a89cb207c2ec8698845314ec40c41d583ae20640ee84e51039038e0ea82291071037e4de89bb01be038c11e471384620d2a388c5dd1071016e5d38bbc80b3016c02c470d904207c4385c1390389107e0f6841e827f13e409f84fa8e13192460886f10e073084380cc3318850e8662e83a118bd1bc62f585d5084a15441af843506791b9e41081d708ed1b6e2ed823e8db307cc41b425984b2094c15546d394e62a22367c4870d69062639e81890e891b1e41081c510f211ea361c6230281113e227810e8d7b208c3d486bb8c5e050627b81410ab91ae622c84ff09411ade3d487190d510dfe1bf81268d67209c31787dd09191ac640a86f908ba1abe40a84890c02132a356c7e1104d0516279814509d11aae40a84fd09060fa2354c3130ced16462c8881e8d4314e43c3873a8d33151c2d641d183420742349c81902a621bc0ac46898c5a1cea340c81508560c4c22b84cc80ff0bb403f82ce8cff1154087431f8e5e20b418f872d105519f61f7882a8cf7209c24087dd0ba3209c31785d08cf3205424284fd07d110b640f8547085919de3a287430c5619d629c823e84131d0c104873c8ce314e42c9466f8e3a1c7c11d4591891e176c235c437116616420e8c08903a10c4e3b78771047d0c4640d846b07f904961888312810f00ac04381250a9d19b6118820e80ab015c02a83c6834f069c0d282388cd7085411c80f3062e0694334c1070ab5199e18e831b0471053e0a7887702a119960bf8183047907460f581d7024607421a5c34b1055198e40c803503060552330c6f5104d197e5df85d397462e145c745d1904e1bbc24645cf983230b21c5cc0b17be0e2a2e6cbb517910cbe1978ba48b972e2c5d245c197162e7a2decb6516f516ee1748b4e8b732ce45a7452796722d521c2c3850a4d16de54d8aae8b6b2a6c55a456f87522a1229fca6f150914c65378a8a86db0db452e42a9855228e2297ca1f147114a61548a328a3f287c519451d8a3e14742e98c0c8a3f147c60d451d8a3a0e2c2e88be08a3b14642e78bca8a330da42e68bb686d30cbc2e58ba0865f0cbc2e08b8c865f0c942de8b7c864b0c942978b66864b0ba42948b5085d30ba41978369064a2c02174c2e916750cbe28c832f0b762b1a28cc5170b722ac228bc4170b6e2a7220bc3a90b6a2a1a1d4c3a90a7e29c21d4c36d0a62297a1b6c36106da29221b0c2a906c228d2154c34105522882014c00f001a0904023840700510dae17b870a85f71f042b74203900e1c32100c2030401088617d822081fb0ea407e40fb882e03ea15ac2b506d50c2e15a89ab061614744e14341856a0d0428b89ac8883110428c45eb8bd61462327cc391891193661b8c488c9730e46234649986e311a323cc13184d19166098c248c872f542024641975a2f0a31fcbab178518f65d68bc08c772eac5e0463197062e62312cb5b16e118765ae8b708c372d745b94619870e2d12170cabb05c1185e55e82e08c2b2a4c553461395222a9a307ca931551180e5328a7a8bff299c53e400b801629521bdc00b14a50dae4d58340856b0dac15a898086d725f44cb433d991a0cf21afcc8d1921045e08b8a3c861b045c51d400b822e002c51f42d9861a288a08bc5ff06be0dec1b5811705b227aa2ffc30d144d17ce1868a24867b323c19e44259906109228ccc710a31154663785508883314c22045eb98a21102286cc4f0a191756626850c8a3f174c604440597ce10121cbcbe5072d10e65f184390a3e2fc221cc43917fd174e2e885d317ba147c5f645d388722fea2e8cbc70b9f2ecc2e6cb9d0b972e242e0cb790b7b2d8c297cb4d0a530ba459b4387960e0e1a1bbcb0506ed0dbe581836e8a4f2bfc1b442e9864a149c2948afd05d22c32294c5291635149e2938b2885c32b34170436795960d9a1a1cac906850e16562832e864b16ec1c2852f15860c94569452f8a5e2b822ddcaad0b732a642dbca830b6b29b429fca5b0a6329141b6ca3106c30aa450e434193820c2a154c51d05520db41b089e3137e0d02154c2a9141d14764d4851792fa264a177c91105dd0e6e48782ee867b0e6c19e851719310cf619e8ca087370e6c28e8517192d147619e8c9e88831104631851d18b511062208c6a8a1b1434630851d18b114362208c68880b101428f8bf4880b10e46014397872e147c5f94397887230021c5c38b0a3e2fba1c5c43917f90e1e1c3838b05d22c521c5c52916450e1e2938b3086ef0ddc1c382e916250e1e2948b2086ef149c597436f86de0ddc1748b1086ef14a458f436f8a4e2cb21b4c36906de0ba4587436f8a522c721b4c52716550b861708369064a2b6a1b4c52f15d10d9e1cb8367064a) (q (ReplayFast.packedGroup 6 0x1dee37c88748c73038431c44f9870613e22d5c5ab103d13a6274881c8c5717e43bd41d1881607420fec1fd10450f662a083d8817f039405f427984f22082160c2c1104d17be042862a894b103c25287cb07990a9e05482a70bde071210dc633101a086a297c5f30a5d221e0f7860d07fd2216219842b0bfa0fa2395c72b103d21fe32e865b047521ee31787a909ed21e6096823e90eb122431787dd0d6921ce317882290e32f441cb486f8092153a151c38d054521b6333822e8f4b20b434387d50b3e1e92435c099047121a618985390e7d219e299852a90c720ac3b786370af518e606c86850c72211a38ac7151059214e05f823a907b0c5418b82388803207441e84f283bb2074302853b107a077206bc1eb103502fe06e80d70b36100204ac08b011e08e2040c081012a205205ec817017a214c05f485f8c86191242ec47d1055216e1b0836d08b61d5c516404d809a206a42ccbb910ab1fac5e6843888e329042388a4281a303442828816909f205c02580ba909b20541f4889d094121260f8881a835b06b411f401f8042007c4de89bb01be034440a87d1102d211e25486270b0d17362e6838a908b1a44413446f8cae11ba421c04b103520be41683c9111a0f3a402c81b027220ba207c40f100a2082356c81902b221440ab40cd819a146c40a45418d5a207225fc541097e25ec05989a7134a1f4403e898f0681150640a8991010225ec2a04841825604bc11c483f8a761eac39e483d9172134a052c0a5047920ee40f8a7f08922a2454f4835902a26442a047038baa1f9438142b98572209a17ecaa505fa29fc5444279839a21840e24277904a09e44438276906708e424f854e8bd32a542f48a96833320640eb8152832f065c0cc883690631f94610482f87320b52414c485047d0d8e1b18773105502de05b885f0171204e277873a90230bd4412480f8a6a08fa405c7bf000608f2404c73f115e1d12403c6dd06261ee600182bf04791ec608483468b5b18e42c345a183de16b20d1c1f705a905062778154810302042628816815715740a080aa8337208c31787a90aba1af4055c20b047d02a62d081a3103d01460548051015506565208a43032a066c11e44a385ea019c15642df89fa128a01dc817007622a416f44f9903214ec3dc84f8809b01344124769902a12d41f44671805e04bc0a8454181660d043d889a4851b0a3411f44d1904e19c42b0439b873613442a08b6f17022da43b442d9874228bc40d881914361d5c16c8a3714951c261cd84d10a821c22378c39b0de1190e268864287171504268838a8a3b0e842a084d105de125428e8c308873134421c45f3874217ca1c2c49507090ba61d0849505de0ba45aa436f892a0dba28bc3a105de145c55a4377892a0dda30cc4950c310c361d0830c8fe70e8416c42a985de0e8415441178742045a2ddc2ef074212542dd456f87420bbc2b7441787420bbc20b436985de12541d08368864b0bbc1d08495064a2dea294c2ef074214a23f8c2ef0742145c557436d87420bbc1b6436187420bbc1b0434187420bbc1a040b387420bbc05943a987420bbc1d48a8a8c07002c30145ff801617fa197c3a1092a0bbc19745eb873617aa220c39b088114361cd850c8bab0e6c2ea46478a82191a322c5410c890e5e2688396880b13445eb84048fd7150460747e58a823042319c633104d1f8609a8137047106d608581b4839f20840e68869039d1f7e2d188210b3e207c0f587c510d207323ebc2fd14d229ca3c9c7a10f4e20e22f4c5ed0bd208fa160c5611176157a15cc6f30f25093e15c82c1106d0936126824f04711f464de850513751c6e38d83130e851f3e41081390f9b07ac0e647c985de0e84517836c8f8f198416b86ea889b0a0c1428836821f11a4226810e8f8b167c2d1881f034607ac0e747c3969620945b68b6f0f8314f45a98b3316791d865b48b6b0a7a2ccc2dc472b8b1e22e417345a18b4220722d5c5db091e16aa206c40d082a20b43fe882086cb1dcc1b2882a88470bdc139437b8c4e1cf2005c3a106f61cac516854b0846002a395c30d0015152e3ab8a188a83301418f8c068743277c27789e08737150441583a110350bbe2a582ef08be0e6a2a5c8190a960bbc3b0881508c20e6a2a5c823073600f417744958e56209a211c2d9022d0e4e2608495084508a6410807d03e21cb2102c82308aa07f4102854a826304c41c9837483bb077411484f28c5704bc31542a5854a20aa3dfc7870f0a08fa373c82100fa1b9a157c06909320aba3dec2f70e0a0aca30fc61f0c6a161a3d8c9bd019a26ea0f4c1e908391eb611982eb056519de26084c30475100611d84650a921002315c02b0a9d047e231811f06690836411823f0cee18ac106855c8f4b20b43f587148acb205427f84590d72228c2b2479d8a02140c41c46b98d7220523cbc8270c661e4e244848c8ce3229422344e989d2228c338478b902e13f42478462872b0e541ba4257892a095a338c81d0bb219c2274c81d0bb214e427447838a96081427b478188c211742a7812f10311dfe40d804910360e7c085813705a91dee41086090c020724091881882fb13cc0be8596845f08bc10746fb8df6209a02ec02f0a9d016602e805883d307a42b447798a12141c41c477583e2205a3b4cb7f0e132e545d3870885170a2c11e470b9042) (ReplayFast.packedGroup 6 0x20b41f7866d12030aac1e348ff8d7a1ada475c48911d5084e109874491fb0b1411e82bf975e0afc5d847619696209459f8b530ec11ee65d78bb1058a1ee40cf48fb83c6073238dc0e901da14e438d48d18c5a234247cc4d107ad1bee37d84f3104523de16f83e8906b22d410382de8df7133422f84f30df60fa22cfc59f0fd21c520a8c84d094211840a841e5906a20820e9c82103a607940e648d991ea16f244ac4b908a6132a447c521047d216e3ee84e8906b074c0f381cc84af167412b48298fba1cc415c454f8c4e0ae20e4c82103a6079c0e44265904600bc2a7827104c9193e5c282ee8aa30eb423f44358aa210d228cc8c30de61a0c28c45bb87a60f5441b451989661c14375425b91b2096c4c78815102e26943e885ba892b096c41a446d91b220a221cc46d0c9d0e8646c825b10b50e2e44788d904b610e2177c88f04b6236444a838b092a0bbc1d0851917910e6e447846d07351f2646c825b0f911c2623687088de311b4378451d911e236412d88950a3916f644785bc85d3236412d889505d1145e12d88d90a2d18c644786308877223c21d42a984b60aa247ac25b11b216ea2b7c25b11b215ba20bc25b11b2105a1b4c88f11b2096c44a83688a53096c29447f184b623643f8436d84b623641b640b384b602ca22dc8d908b50ea646c825b0751180e46c8602801723640058a6514f90cbe44788d904b62254197442588da109221ac46d086923ce4478b7e91e3236453148ef91b22982476c88f170123ae37c86b291d320ac22c8453047e11940f448e7905a0f4c1f085b291cb207424487dd09a2106a36dc5d90db500a601780288df71bec13148c981e6156a048c02f012200a2192c8d9111e096c5a5832490270d8c13e87be8e7f13bc39f88c91025238e5508a6b0a7d11a63db8152889f11a422745b58b6a0d0a470c819006e237246fc88b04c1237640c80f311b70e240a848b98f561e7a179c2f30011227e19883528bff18bc45c446d88da17fc4158c7d0fde31fa236c46d103d17fe63e83f718fd177e46c8a630bfd0bf654782fc8b2f106c279c3e9113e0eea0dec5df037a207a094c1291035106e279841b0b2d19a6079866891b3295c0548a588faf207c5408a8d0fad235e416829711ab0fcc448c82d11220f1a469c831186523463b78744919f16dc1c2445f88be00f440c48cd904207b404a86c6918f17042e647c5952a06e454b45a38b462084044812303ae1f12460c82103da024c36348bf87e615321b0c25b102e26943e883608683096c1a0883484b725e44bd825b0102205a2d2ca751512202a054c0a90b4a20822d4c0670b5119663048b568ca7194c32c823a917b1ea43a2489191220f3245dc82709aa23142b04341868202cc3e889a69173209c37784468f3f230c3cf47b19056199c11987b081df199c07748b7885e230420e48b589420fa4426803d03c60542146c2bf0dae0a32458c4ef080122be1a18a9f156517862f0855880f301e411e48998de62262456c53f0b6e0e142a1c5270fc905f62a1817c9133122435a4439912a10e41d0849505de14645e74343912a0d0a1c2c89507090d9e44a83668c2f225430b42e1912a0b822ddc8950b750c9644a8324851b0a3411e47b78f6e22644114225844a083a092c12506fa0dd2327cc291056211c619864f0de211f462148a9904207ac0e24075905608cc1718075068d1f3e41084090f9d229e3488826809f0acc02782ac914b01243c044f5905a1f5434384f490cf2d643e148618e4a219a397c33f1735168655182fd08921cba210c3f307de108440f443f902e012c0574365839210fc2d0436386c60d9411e47cf90421f3c430870a8b2b29042ca8a4290172a84534853e8b070d9440541ad827e06b427d4569905615a4463858281372d7c5b0809b0515195e33b823b0cae1baa451c1e30c290f5e1eb882690170d8c4054073903e07b40d9807303610d4603a835090531fcc51b8a4b14c229a453943d790520f5a364c1e309e5134641386c909a116a60f681b08b4f169c2d4823a91432d7c24d8b60913b20941cf804b04e5226e295810d0a92206c415839f068d22661c787ab1031225e417881d0a820ae20eec1d710321f740ee48959582078c55f4117822e28bc51b488f96ee2dd43488826874b0e9441247d3903a1f4c27948898a7618bc441c73b118e1cf2344c7dd0bb617641898689047d142e2858511047d16962d2881c90eb06140c088368bbb20e42ee87d90b2d21b6155883d0ab521ae50d852f1032292c5268757145a147a434c8210112075c21fc821087e072237ac8270dea157a20fc41f104105f60be823e8b0f188c05885868b8f2ee45dd833f173617022e2c5c7102e151c2e2886889a318b4268486985be0d12432c815090a13f425047e596d214f441246159042111443281cc8c1f18543078a95152e2a34540888314fd191e17b82ad045a2092322c817134a096c05946438c86191a202c4050c8d0dbe202864486870d0c1b7430d861a293a08bc11714a1191e3f28646908f1f94611438788722ed45e7437786ee12541c38b468fd70ddc5a1460986ee2d0221cc4390fd50e5e5e983968c0b025c43543a5874a206a25ac081096a205a262c081098a205a0f1c605103a18240f188148c0b2064302881c901b03a443447cb802a21b2070c0e1108d)))) (q (q (ReplayFast.packedGroup 6 0x23ba06bcb3514361fcc08b85df11e229dc30782e10c3211245468aa3156e0d9c3048b3d16b2186c43388ed0c6220ac23e8c15104630a46258bc50e1223cc49b88ac80f72064094882d10421e54207807b01ae076c04986c703e2206a06bc819105a103c03d882101ae024c36381f11035035e416840f00f620ac23e8c1518522aac40e844914d220640948941131e0d0443588ef14e6286c4d28815102e1f441d08531153e2acc1a1882d052e31b441088231896209443c82eb048e29fc1f980d704de09c41438281055a013c0d785550479035e13382c901ae1b1a0edc819103a205c416840f104625041d286df0fea1fdc374882b105a0a5c44887ef0712205424487dd060a0cac45a842b09fa13fc20e85810a8e08fc31681da860b1f74415882d052e22443f78389102a1224417833b1052243c41a41ff90460e2440a848910560b3416482630fba117c103855f09420b7c2a3841d044602863bb879c80f720b42078819025231b4410882305b223bc03d8821105a103c3fb878d0f321e5440c8129103a1224379894f014218540f181d7074e206441081290c2a075c0f181ff104220b418a8317012a1b1c0f8881a83ff20bc2a0855f0432131436381f1103501ee40a803703ae0b1c13c8615010602140ff869311c220f40b3848b00f507fe40e8a69178a1124614882b08fa30544108b351556286c3f9811711e229dc53985df0c1e0b8430c8823189620945a5853d03fe29fc0f5881a8433208c40c86eb09960fa410c8119007a04b41b5846706090e9e25983a70dd5028640c88230f2a1e643c6882d081e253c1c4881d155629a416c88ef14e62f1409484491736205c4d287d1104a02844c78b3514361fcc08b85df11e229dc30782e10c320bf455b83670c12208c412853d0c3a2d2c5ab8b6d11da18c4636881918960e842988a9f15660d0c3af88f3172a2e9c320865f10e2101421c8855123e16f42dc8385128e16da050c823006e0b1c0508260929f20742448b351556286c3f9811711e229a453b882105b223bc53982fd156e0d9c3048bc5103204a463685df0c1e0b8430c8449185220ac5cd8c4b182a084c3ee847d129e1bcc2448b351556286c3f9811711e229dc41082d911de29cc17e8ab706ce18245e28819025231b42ef860f05c2186422488231736312c25986eb104a2d2c29e8b570c3a2db447686310e1223cc3af834315662a7c29889510c2a138c0f181dd07d125463228936929f205c4d3861503c60774200898f0a7205d41d08531153e2acc1a18b3d10ce2d64476861b0c621c243af88f2929b0464265494b82fa240e48184ca929320543e8882b08fa263c2248b35104630a450d8819189620945a5875f0a7a23cc5ca8ba70c82197c1b786490de2310c6198831072e247c2de85b9070a16dc4a3c81b145e1d5c20b46fb902a122428085fd0df5251632283410dce263a49bca1b1032206c5178757126d236e40c81d711b5250e410849f058d21e659a8a1b0fe6045c2ef88f114d229dc3078aab05c2186440e8449151a2a8c55b83670c122cf45ac861b10ce23b431888191282263c40a84890fa21f744118b9b104a2d2c3af853d11e62e545d386f30966190432f836f0c921bc46218c3310620e5c48f85bd0b720e142db853f0742269430a81e3040e1004355841907d214e443c49419042022416342c396a624e215dcbaf17620aec161883691b7206401b88da927f20641c48670814b2adc1b34027809e009c052493d949623ba130c26104c524ee20387ca872712041c947cb875a1f2c11c493996d223ca181c037033109b60fb830284c309b413042ff85fe0c4a49bc51f08b50996411824b04c900e601c803709ed16760b38152872716741c94197975e2ec447e82c30576065a121c28104851536083854c926b151c3b885390ab317642ac49338f6e1372498c45b14e91cce39b8733091924be22d853e851b2ebc5d882c5051924b659f8b52851b1b7414648e38a7e233a45ecb6911e62e3a1d5c76111e5034e31788bc80f7034c1d2807a874f138c1f4420194fe207c4c78815102e269449387d10fe216dc2248a6a83ff2e6c54685a1156e0d9c3048a89153e18745ab8ab316da0d0c4768b3d0c622d4c1cd40ad94ea238a03dc0ad00f60e9c0ff8201075519c6338881891c729fc41d8a8911c524ae55983429253116c53a8a88924f263c40a8817134a1f442b7426784ce208a107c22d041d2496411824704ca00bc428c2c904c509a63af88f284cf09a4428826692471e9c415879308661f8c20e47018c9220c438086f0924330ec4098c3c923f2e445d18b850b8d02f602f80bc923318bc3d489188cd3069433446b78fba1ada3edc53507a115462a8823885af0a5c16b8089059d02de03380b68fb31f6c3ec8838923b18bc3d487dd0e7923d647a83250b7a246e29e8b32923314e43a349178b7216f248ac6230b59244e2cd859d0475244631687468a1f20743ee850e837b2a540de8a968b5316a440f445788ae18d627f84cc8c4318d4310407f852e0b5c03f490f8a8e1072486c62f09a9242e0f78278921320743ee89078a76100244cc81b07322092364c81d0476206c2cd85330d9211da109c7dd0c5a084c44c4905897612cc20f881683b7076c44c4903825a0fa204fc7dd013d1d7e5a5882510462cd429e875e8cdb) (ReplayFast.packedGroup 6 0x224414d8081006e075c27e4081905a01ec40f840f103204a45408a6905b223bc59a8aab14361fcc08b88f114ee1f5c55b83670c121fdc461881d189620b441081a1102a12243798467131e2e144118bc5166a286c3f981170bbe23c453b860f15560b8430c8b9b104a2d2c29e8b570c4a2db421d88ed17262e9c32081950fa2205c30a841f03c6020410c87dd0abd150e29c84dc8a2b1d7c4798b95174e190432f836f0c921bc46218c3310620e5c48f8271070a16dc54a8a970e2e06e43dc85d3177113f646e8942832b2e145398aab18da286c40c819507422a5454b87170b4a06e43dc8ab3177a0d0c438875f080a10e4479830b86162152274c8c3105a103c534807b103e20840d0882b103a2e6c60a87dd11a213a413c81eb103513a6415847d178a2cd450d87f3022e177c4788a770c1e2aac1708619105a207c41081a118da30a46258815131e1224379846709d22acc1a18b3d10ce2d64476861b0c621c243af88f289d32a0450d8819153e202c38b81750741119e40a89a7134a228c1d342d7908e30ca03dc80100f501fe175824705ad01ee3fd882100fe2094233882d1046091c20582eb05ae207440a848900f620ac1d286f3035d119e40e882d1042208c03f8825048e102c17582d7102a122403d8c29105620641d28c150e321f7423e846701261e7c15c87350802078c23b881a88cf2cd450d87f3022e177c4788a6914ee183c55582e10c322d2c41188250a7a18944168821048e102c17582d7131e0d0443588ef14e60bf455b83670c122d5c5b688ed0c62207440a8c6d08922e6c40c83a51896205c4d287d1074214c454f8ab306861d7c4798b95174e1e7c25986410cbe1edc3d387a10df60dbc3fb864905e21bc46218c3310620e5c5dc8ba3170a2e3a182c1ab03520aac41e80d6859f078c200407f9032208c03f838900f620b440e8a691736209416788151322125401b886b04c223bc3308a73060a119c373881a88cf2f1422483a51896205c4d28195137a26ec3fb85130a2a20ac38c87dd0f3e1cdc3c98923088e1b542a3850a860b103c41642cf8de62074244807f00f620ac1d281af8e321ccc3cf4195966a286c3f981170bbe23c453b860f15560b8430c8b4b1046209429e862505fa2adc1b3860916ae2db4476863118da20641d08531153e2acc1a1875f11e62e545d386410cbe21c4202843910aa247c13883850b6e2e145c78ba317720b1415f8195145e105a03fcb35155620742248a1b0fe6045c4788a6914ee20b441081af034229fc5468aa3156e0d9c3048881105611f460a8bc518da177c30782e10c32208c6148b9b1032312c4128b4b00fe14f45ab861d16da23b4318870911e61d7c1a18ab3107629cc477886b0682263c373881a835f31b44168aab103201fc1678b3514361fcc08b85df11e229a453b860f15560b8430c8b4b1046209429e8625105611f460a8bc518da20b440e844918522e6c40c8c4b09121bcc20788c3035e269c059886b11de29cc17e8ab706ce18245ab8b6d11da18c438488f30ebe0d0c5598a9f126e14c2167c8150dce206a140c4c5096e12e4364426f824600dc0eb859d04f106be41084b30dd6212427186c7103601f43b4812311f501fe59a8a1b0fe6045c2ef88f114d229dc30782e10c322d2c41188250a7a189440e882b08fa30545e2844918522e6c625864510d623bc539840f05fa2adc1b3860916ae2db447686310e1223cc3af834315662a7c49b853080f720b4410807b103201fc0d7812904de2092138cb35104620945a5853d122d09be41181a90356093414b8389124a0aac41e820e835f20b4410807b103206bc094807f104a09964118389035206ac203826505360c54107426583520aac04a8264835f2074224807b0c8a2cd450d87f3022e177c4788a6914ee183c55582e10c3220b441081a114fe2a345518ab706ce182440e886b11de29cc41d8ab306862cf45ac861b10ce23b43188bc5110231b44118b9b189620945a5875f0a7a23cc5ca8ba70c82197c43884050872215448f85bd0b720e142db89370a7d035e1d6820e80ff2cd4555881d0892286c3f9811711e229a453b882d104201ec0d08a7f151a2a8c55b83670c1222040d481ab015231b42ef860f05c218644118c2910562e6c40c8c4b182a1f7423e80d7035e0a5c12682ed01260b3c03f8661102a263c5c282b909d20d04316862710d605d44778a7310762acc1a18b3d10ce2d64476861b0c622e4c5d3864104e2207440a84890fba0e4c25982df04de1b22138c9a7074214fc2db838503b623cc5c7865f17460dbc32486f1188630cc4188397123e2ee416282bf032a28bc19241af905611f440e8c1514d230a45cd81ae81af2aac40e8a69105a20840d08a7f110206a40d58c6d1046191443588ef14e620ec559834301ae093440e8a69155631b453f864510d623bc539883b15660d0c06b8b3514361fcc08b85df11e229dc30782e10c3211245468aa3156e0d9c3048b3d16b2186c43388ed0c62207440b89a5182a31b44168aab1042208c534882505d60b5c4a4426f823212820edcb350a86208a0d7cbc5166a2aac2248a1b0fe6045c4788a77105a20840d08a7f151a2a8c55b83670c12220463685df0c1e0b8430c8823189620945a5853d16ae18745b688ed0c621c24479875f06862acc41d8a7305b2)) (q (ReplayFast.packedGroup 6 0x10743be80a08177207c0f583f30342073404081e303d213ca023c81705da024c0f88477087a0724363862b03b2207c05484f30176207440a86e90912103440b809303e218ac27986f9099611640f487fb105a06ac05482ed052e1fdc3fa86550f1a035c06d82fb0522011c40b8093104a09644524047907a239c02388370b2e033c1d040d7902e024c427882481771e7c3d180d705f602ea1d0c5410b650bee40e84890a46149417d436b903a205437c84890996209412c88a506090bee2ee881c837f206409181bf0ec909b641582df11d2187c210823a81af215c4124091905a0a5c44840478356024c412825901ae0c1404880470f021e0a12bc81509121be431787dd0ef61d143b5842b09e612842fe84590aa61ada094c1a111ad007e400807b10560e9405a88210ff620b400f81a1081e01ec40e88190252206c0f58279102a23aa10ec26d102d086641081a1119a041c233420388922a020f4c6b7029a1dea00fc07b10560e9400f80b58f521c643cf401f9032208405a81d70f1a04a450d87f3022e177c4788a6914ee183c55582e114fe2a3440e881f08922a8c55b836706ee1fec416840f18da01ec32a86ef178a20ac5cd8c4b104a2d2c00f84c5058e0ffc05481ef145e28dc40d87570452059c5258817134a191449b88ef09661644056853f13222acc2db8343070a1fac59f876116ae219c479861b11da2e543188ba70c82197c43884050872215448f88f5137a26ec26b8511085a1adc28586930c5200e200fcb4b104a206441080b503ae1e543c6812914361fcc08b85df11e229a453b860f15560b8453f8a8d103a207c2248aa3156e0d9c1bb87fb105a103c63687f70fea01ec32a86ef178a20ac5cd8c4b0dd6007c03d881d11d5007e4c8849510d623bc539883b15660d0c3f58b570c361f0c476863110361d5c1148817134a1bfc51789370a7e16dc1c2876111e62e545d386410cbe21c4202843910aa247c47a89bd1376007c289862f0fba10cc01c811d123200143324175823a1f72002c0050a150476349815909de1cf206ac82104f20ffc04282aa816b2aac50d87f3022e23c45348a7714fe2a3440e881f08922a8c55b8367131e0d0443588ef14e620ec55983430fd6205424487950bbe183c17083770ff620b42078c6d104201ec32a8bc510562e6c40c8c4b104a2d2c5ab861b0f8623b4318821905ea02d426284b3023a12dc4d3881b0eae07c442782a70c5628bc49b853f0b6e0e143b088f3172a2e9c320865f10e2101421c8855123e23d44de85210fba1b2430f841a816b2e6c40e8a6900f62aac3fb87fb18da20b420787950432286c3f981170bbe23c453b860f05c229fc546881f08922a8c55b836706ee263c1a0886b11de29cc41d8ab306861fac5a58b570c361f0c4768631104a2054244878d103204a432a86ef178a20ac1d28c4b0dd6206c3ab8a2f126e14fc2db83850ec223cc5ca8ba70c82197c43884050872215448f80b5145e2d2c412881f089229fc5558a1b01ba035412b856b134e15b447a8203137a08741b540b5816a269c47a89bd13760874290851b06d61c3c17d862f0fba1dec18989190e8e05d4299820b0ad6114c33940b5904207c43758815103e20ac1d384e309e213ac2b281e30c56128430a83a1016a114c05480010536191c2c8842d04761fbc11f842103d1119e045808f012a03cc43643a1904211dc30a81a90129086650d87f3022e177c4788a770c1e0b8453f8a8d103e11245518ab706ce0ddc4c7834110d623bc539883b15660d0c3f58b4b16ae186c3e188ed0c62209440a8bc51032312c40b89a503721f4429f85b7070a1d844798b95174e190432f8871080a10e442a891f10361d5c51788f4816f02dc40b407b8ff601ea0dcc98f102a286c40c8817134a1f441d041af8a72134a090c1210cd1065633a84dc810320b40d0840b112101ee400882d10462084040840b00f601fc412407b966a2aac03d8a1b0fe6045c4788a6914ee206440f8081105a20840d0840b1182191443588ef0fae2adc1b386091056235c23e8c15134a205c2ef860f05c218646368a81185220745cd8c4b102a263c3e883a10b4a14fc5598343167a219c5ac88ed0c3618c428a4081905a01ec40f882103420fcc4118819032a020401b81d7081e224414e829b108213f2040c195010220ac40e83a5102a122437981ae81af04ac09780d710810656416807b103e20840d08819032a103c0dc812310350656415847d182a2f1459a8a1b0fe6045c2ef88f114d229dc3078aab05c21864416807b103e2a04614881d1896263c1a0886b11de1f5c5398ab715120d9c304840f032906e641081d7039a07ac40d419598da208c5cd8825169614f45ab862516da23b4318870911e61d7c1a18ab3153e2a5454b871703721ee431d885f0c921bc46218c33106221c45de8ba7170a2e4a040cb3514361fcc08b85df11e229a453b860f15560b8430c882d00f6207c41081a107e631b45408c29105620745cd8819189604a40408297081621a444888c1102a263c60a8817134a191423e87d110d60e8447785a50a7e1f5c55c8ab306ce0d0c3048b3d10ce2d64476861b0c621452040c819025220b403d881f1042068455583f315022cd44118a1b0fe6045c4788a6914ee103c3c6879505b223bc3eb8a73156e2a241b3860909d2) (q (ReplayFast.packedGroup 6 0x75c09181d10dce04b41ff41b98ff620b2043c01f103e021c3d2881c825b205c262811a810f20ac00f8819104203040eb803d1036048c3738817025a021a0b7c7a90c5e1cf2096c81f09321fb426184c509821194443840f0566072c2a480a905cd021e01e801f103e2064060881b0dce205c41081230236102c40e8941015220ac0eb8089110e1644396816f010e209208dc6ef0e0a055a060c03d102a207424486f90d6500f601e87fb105900f606088231032208440d81231056007c1d2840b007a075c0e88089006e1b9c4a083ff103e205c0d481ab103a07bc0b3816f0fda1264126872b033220cc2a487b70e3200043cf87050cee0e4c08d403d905600f438c40ad859a214201ec0c11042102c40c881b024620ac05681eb0342072421e81cf102e20740f18815091212d441186f3059a0b243b48679083213fc01e82630f6e0e2410982df0626150a056c81d03b6007c06088210816206440d81230ff61ba40568a69025a07c40e28265104904b659a8aab14361fcc08b85df11e2263c1a0886b11de29e430782e10c32207c53f8a8d0b422adc1b3860914e620ec5598343167a2d6430d886711da18c42248815003e208c40c881b0eae0cfc6258817134a1f44517832505d21f944798b95172218f45d48bbd059e2092056c819102a1fec63686f30912208420581230eae2aac05681f1038a18ac05483e9099604b447240ad966a263c1a0886b11de207c50d87f3022e23c453c8a7f151a168455b83670c12177c30782e10c32208c19f81b9015a28bc559820106860e1459e85270fca219c5ac88f311da186c5ca86310c7a0cfc625827103fd0b3e6368a7f166a208c3ab8aab169614f41978bb9072e101421c8387170a0da20ffcc1517222ea45de836f059e0e5c5dc8b850b95076e00f833f166a2aac50d87f3022e177c478898f068221ac4778a790c1e0b8430c881f14fe2a342d08ab706ce18240608821012606e40568ab306862cf45ac861b10ce23b431888231032206c3ab882b102e28bc10083850a4e1f944798b950c7a20543e884b5134a11243f6840b074a1bcc3fd87f70fea07fc53f833f1896209460a8c6d166a208c3ab8aab0a7a2d2c1388b9117522ef41b782cf072e2ee4534832e81830b6440c80c11042206c0ed81eb02460684207827885b31fec41640c185b220ac38c80c110390b663fd882c8183076c41081a1003e205428c88170de6206c40c8123074a122420787f70fea10f430a84c503c6055c37e882b044622dc08688bf0b92170c0604261896e12e411d41db8ff620ac38c881d1186007c40f8819105a206c0ed86e7102e126441081d710561fb40918261098a221c39585490c7219da130c819105a206c0ed86e7102e207c1c988c30fea1fdc16c801f0e0a208c0ab87c7104a1bb440f86e7102e12643828823006e20840eb882b0fda048c1d2885704c21edc1c4879f0fba18e408d81ef0c1603542198245116e1d14133810d0b7e1a7c144817b0ae2061c2c283e48237207c39583350a92046c11d42d9881e20b20edcb351556286c3f981170bbe23c416c88ef14f2183c1708619103e29fc54685a1156e0d9c304898f068224dc0568ab306862cf45ac861b10ce23b4318801f067e0bb440e8a69089214fc2db838503b623cc5ca863d18da2f1419f8c4b04e22e445d48bbd10e2101421c885517722e142e542ed881e20b2167cc291056305423e87008567194c48a823a8523116c298426d970a0c2a12bc82103da0684363422994d21fc2111c885102907a62d384f48393208420581c8839b1c1433b815683930684460417d848a083a0abc8c30dd5055636086bf0ad1050e40c832d0662055c425815482830b64477407f881601fa094c81903ae04ac47040e384062a7a013c027056502ee1d988b080f71ef4375401f904a007c1cf881a808f054c0a082ce8053023c014401f90022064023882103ae007c044881d00f602a405d88191042102c41685a3103502ee0e5881a80f72064023882103ae007c044807b1056207420a881b024608a40e5872d02de21a440b81ef103e164405d8825010f195412c807f0dde021c18280db8fba23fa023c801008d035e3d4862f0a661d1a067c5530d6902ee41687d50b3d02463f787e90121011e41587190ff620b400f86e90fee1fd420688191042206c091807b103a2054244882b074a011c00f87fb105a0a5c374840d1032208440d8123103a2054244807b0df220ac2b280bb003e206c03d882b074a02d43fd882d0dd21fdc3fa840d104220ac40e878d04ae04a440e882b0fea1fdc374878d04ae1fec416840d0caa208440a84890df220641d280cf01ae0b3404c83051049035e1b580a9052e206409188151056078c315888702ce1a4c23084a101ae151c272842d0fde1f8c034879d0eee10bc11a82ad05d6209206bc46105be20943c18259005e0c12067c81d10561fd43fb86e90f1a095c1c987fb105a0a5c370840d1042048c32a881509121be444887ef019e20ac416829711221fbc40e83930dd2205437c85650dc220842448093012e026441e8897105e18a431185410582035c2cd823b112a114c08d88650942171411f8503083a1ddc11180e281af207436d817d0b26078c0b481cd047607bc08d84e50285033e363844503de07c40f1878b112a13cc265826d0a8e) (ReplayFast.packedGroup 6 0x20622a1c633104e12343ee881c892f18cc24b88268a63207429d85a70c021f4a1cbc5c7072d10ae215881480f305e40128078844b1eac214421184220892021c04307f911e62a2847889af0c440bc804309ad00960bc802505a905ce43b81728a4b1eac3d48819006e208a291c825073e012c288889c8a4320641c18302876f20742a083b709a617b40d9451b90420aac04a870c899f20b414b808086a3205c03384ce855b005c00883ad07e60ab21a3c351068d145e043892a8a2b2eec42a45138e8e08d41ae834a8947207c306872a85a70fcc2514273904a0e9416982730a23222c13a4431904618bc41187a90861143e41683ef0cce0f2a23fc32108fd132e0f181d709950c36410849f0d8e06ac18644759042075c23a450b8472101c27ec7e110dd13ee53987d7151e1682186c82103ae0c3227ac81d0c02241a279c81509121bcc1f444a7894e22e21d4c23b0cee19fa027c2eb0466013a043c3410be628dc49e8a750752021c40e44819032060c018811c807b105c01e40bd902e031405e40c1950203020b7c31f061205ba21cc8270d1e19ea0c7c81d090224220b5ca411486206c0c7816a833b2084302819d115104c61c18130866310e41988c4089e315d42b984f688bb208c3da84668527205437c845d09910a2e149828a89d708d4139429585be2132129c29504a5019603281b0899b1eac38c84cc89d310ec31d44d7820608f2266c5370ee21372261c1e70db10fde38e83f6835b2074484853b0fba121c26e82090359130635d8822897f06b43a3418b8fba062a250c627107d063640e853509f606341e8449d8912143a214c3130e8623442144485835a1d0a23bc7ff1059062e3da888882d7062c11e40ff88aa05aa078c0f101fe0c2a235c23d073a010c13f4439905630ac2138766885f152c49e407590560fbc03a40b7902e012c0fb80b688571a0421584851099103624c83bf0c6e1fb436243f188a21332087c10f04750b0e05282c285ff1dac3b682fe866b0fac179404d809a012c19a43d78fba10320d8c81f07e2042c0d841b5903e0fc40da439b8dde11bc37543858706049a009c82b07de004a05bc81705ea02da143c043050e09da1a1ca9f04990c162c088b3085d0b0e3048384803f0e94400801e81c711ac40f401f9036007c1cf882481af0b9443a401f860a103c1eb8c4b060a007c555881910361d5c50d89450a5e24f440f8a7f0fe6045c53c8a8d0b42029440e8a6914e620ec49587eb0016183c176868d0d0631b45cd8b4b16ae186c3e182cf01c60f5c41580d70169038e4118b35167a0b0c1668ba70c82197c0718819128a24da071c34304e2038c1cb8405087221543728bc48037006c1cd43d790360e64412439b803200743aa432596da0b3a182c82d0d1a007a137c92704b7233c224881c803f226400f41ff903a15bc0ff40d781ae0c94346840f105907fe22488ce81af206c06b839f104905a60bf86ac81af207c24e882b01ae127437281fe81af208c32a881d118a1c643ee86bd0f5218bc27b81190162166c0b480d70ede0c4c36d84870b2507fe614882b1556206440d875714360f5c297893d103e29fc3f9811714f22a342d080a5093a24dc2d2892b0fd60d0c59f88670016183c1768b590c360b3c40e844914d228bc3468c6d105a1a0c5cd8899189620840918bc508fa1f74412853d16960b0c5a982cd07362e9c60a86410cbe09bc4388815080a10e4244885501c616f412d86e303fe078c23b8169080107fe410802903fe1852137c85710320e24410812904de06ac2038304893b226440d801f073e209224ac82101121cb2137c81904de20821ebc82101660f5c0f889a486070c0c40c4477918a2534058446790e613da182c5ef060907fe0d481ab080e0c120a3c1e303ae051c0ff425384a6083a22dc8210356022c3634459813609f4450444794e620ea161c825169614f4161422f84a608ba1a1ca7f0686207a101c48f086d051e2448814807b16d4101803c8157051c055844688af2ee41cb44258f661dac3a2441f8bea0fa220ec7eb16ad106e5dd8396882b12742a844138d9a1b3a206c23b0cde0fe6299873c86cf22641b341a5903e0fcc0d2854c87ef189c2d6433d8a72104a16cc2d906790f5e4108341097e1cb44c743a7907624aa1d0c9bd0a1626ea1c9c0b30a3d0e165ab837796da0aca1afc29706bd0dce3ee88f886d7208409187cc86cf209400f839f10350d7e1f783c686872074534844911c50c961b98324866330542e7432f97522ef2196c0ed01ce0f5a192c825003e0e7c40d430d90820ffa150cc3b0b0630f2117c2a1045d004e009800f0f610c2e00b801310d903be0d4801301dd0bee32880e50b0d0bb630b837685c30b841bb42e785c2186216cc42506bd0b3e4768630859b23b45ca42b391da2e4a132c30d11e1045e08b88f0849b2ae41b34229949a23ba10cc3f710561fbc1fc881e8427086420f415182a220520f4c1e91059080622b881483ff225440a41db898a24120e8c0ed1019038606c80e0839302a43ef41b98d1e0e4a090c317024104be4758826825b13cc40a40f989de03e2071c91f104d00a6097802881bf08a41c24005937a26ec00280de803f200400f409f813e2072060c7f10709021e07185a4807b145c1a1401f803e206440d803d0182021c0dc882103d6))))) (q (q (q (ReplayFast.packedGroup 6 0x17e40b805f01a202e21f3c47707cd0d0e53486d30ad509365408a89103e0d0c126801914d224ba2b5c3f7003222ba1fcc7dd0d1e02c425483f88ad3209411982f50a45149e189874685670ddc3e082b289072a241fb447390560c242394077861e01da030c81f073a018422640cd902a033424184c884a3233c00c80de842b2cfc293413d84a204f410a434d971e2e4448b8b870dde2cd21a4c82b0692224c1a6452d904201f429644cf9142208c29e88248137026c412446183760b3a1f3c2b303772d2c5a941b381ca08e2030c06107ce06ec0d9444583c617dc222445f905a0fcc26740c78342141a01fc817018e00fa19cc46108bd08a619c8229145e0cb22b2c821012607c40e243f794d20fdc40e455d925e1566517839287ef22bc1fb8449150224ba26fc3c7063e137a1f1c3e307da11322aac18d028a14fe11f8313122114be40d804b03e201c2284c817134a1f44294437d925e152c1be42bd8f6a1c7a15bc665056e0af443a445588aa208a27ac3e90fad12f6196892e8603012c18044978c5e1bbc2ae448d903a12243ee84f484871dc42c485e0842f085c12140b3816608a4517839283f7180c0fd421d80160fa43078079043902360088633092e023424685410a1d0aa60de82a885672dbc15942cd96de0b32167cb6f059d12765b682cc82831fac0a044778fd62d6220bc60902810936550824c87ef2a844954117822e29da1f4c11714f1002e08b800a86fb1f2429f43418f9229d219cc3410a5d0c1e1a085f2816702cc29742658f6a0992012c025103500c6091803080df01bc40d4077849201da10ac30706f9021e2038214807b021c01e42f9893a2072158c555104d092e25e882a841f0ac4410417b848a083a057c317015d0396125817a81bb039406e42e18d0a0fda007c135001d0a7e29d891c84cb14ec189862f0fba1d1a0fdc60f03f5087605282e083f7142417041bd816617ca03cc81f14fe112403c4019837a00642ca8338832f08b4211415b8712056a0c9c19710020fa4555819305cd065e5348603145e099453b860f05ce11dc55541938016183c5348a768323065c0c88193057507de03286668183105c060400983f60be400440c184b603020dac817009608720d1c68d053d05ce0da84328217206c1cf810b034607dc02581728aab1f7448644bd87de12f22a8c9011059153640e8487121112ee0c480aa8547131425d81c483f307e419a41e185ba078415141a39036012c1cf81a2805f08e4017850a8a4b1c6426f45178ed6161223dc5c10b961452169c249027201da0f6c8150a0217f428b407383c617dc23d4041969620940a0862512361822019c07d103e07b40d082d300ce0fcc17a822700e600cc11e80c70082030a28fc87b1045142627d80a48957142425545078ff620b20b4c62f0dde1a64055406f903201bc0b442ff975e2ec416288fd100e000c17f433587460cd2019c81f00c200cc0d941038206206a1eec55510310dae00b8011105a0c6c1d741418c362d2c5ab41058282200408242ad85ea019c11682ac865b0d0428f42d582160b52062c0c500be030a0d1c81b0216068a089c827016204ba082c821155604144954111946e24f207dc11101f203ec08942b183420daa110c22107b9004e415839f002506de29c81b70bce178c3c9874280f32a3455140538f5201e2019c03300a60ac217fc819058a0afc1468665006a1ab40a984ef126509ce416832d07de209c1e386f3114e055a131c81104e508de40f83f30b5106d611b850705fd06c6319855082f3153441540a7814e11aa081c10302fe05e203cc5250f6e098c4114025903e042c01281b5036200cc03c4555806a060c0a945518e7e20243a287b7029d0b5616a881a8777210c1dd454d8a8e20ac3b887190af50b561cf82d484c7237c1314395830e163440c400987460022131c7b70a4a098a19cc7c5067217a21bec37d072901de1be839906e901be03b806f02f1010e40d81830085054645a815110451516229887a8a2f12243b44199874a09da018c23d0cca00c40cc406580ca207a27ec1bd09f9117636a823e842b20f411c83ad041f085410741338266094402e4293902a1ac4300848911560a4a22ac45508b913f622485e9103e000c3e2823c89d71c6441f44a38946242c39544d78a6a1562223c48709550fa608b82650fe617cc5168945143105ee042802d07d105e640d817910ae05ea182c305105504160d0881d14d2111a03cc079020a08f2242c8190a761eac10481f5090902be0d488c8807f00fc057419b83360c2a093c255024d056e0bf80f502b511fe614874f1855119e41186ef08cd082629d87ab041110f641087e108790eee0868804825b0eec096845f88be208a23cc6f50c66098a237c5370f0e1d1a20fc1e30bf21112132c2651482045c3f98a1b143221f452143b7877a0eda1d4c4d710350db623783a8807b00f440e41ad835a206206ec0dd08f1021e1b6808687d3004427e438586da145a0c6c18d1031051e377814681e30fa440a400f801e03c21afc24907090a1e1438824865b0d7c41640f781ee0cb2185c5ff104d0bee007830a80b30a740d5808300b108be14d847e83a70bdc275416b863608ba077c00f01dd036606c82fa803b20840d081d28033007400c816a87d3140420f415187d2078c0a8414f829e) (ReplayFast.packedGroup 6 0x1a6c34e82b4827b207c24785910ec6136c2cd40078c16001a07fc3ef073e08cc18483af01de042444f83ce81c71ebc0fa80ff10a5018e1d1806280fb207c03e80e2823704e425340ab903e176c2c8807d83aa221a001c7fb00050196114842f0419000e001882b07de2004410840f06d602ac0f5816f04f204dc3f083ad0aa2019418f807c8157000c415840f104e0fbc01f881f01560c7c1e381b9095209041d68013104902ae40f807d053a209c34880031056103c1b588c3100220843ee87ab104a004c1cf81b310460a7c377862f05c611bc05540dd9042127c4a18445035901f6413803f0372000c415840f06d60fbc4008821094a0154448883f093e189c0e587ab03ea078c0eb81ac80c707cc17940518d06046a016c1ab035215d2001c8011042068440f803f0006159c01684a90372209a016c0030ac6159c3d5853b100220840d0881f10560fbc01f882703721f7405881f510fe095431380e10612144a001c8011042068440f81a9110202a441583ef007e000c41381b90fba1d8c028831f0e461c8439284a900fa09043df83ad005901464008821104e06ac0d4882b00a20c6c14f882303662092028c0a9100220840d0881f104e1f743b1803f0372000c3d5853b10560fbc412839f04660b8c44d835d0f7e095403e402d8e261542001c7fb104e1f7440088210342207c01f81b90f5614ec0d48881015220ac1f78003063e1c8c39284a900fa09041d6855104621c4c1e5818d0e761b6c31985930cda1a9c43f8455048a2092001c0a91042068440f8763091a1eac0d581a9110220ac1f782bd09ba1d1c41184730c5a189c0a2806306b60ccc1aa835701720a6c1d6849f0fc20354120802d0476037411f8003047a014416d82dd0985018e4158309110202a41f787130556090409e823b0f3e018c295414583c6075c0a241bd8fe606f4217ca190dce26921ffc4e709da10da1efc54b04510dfe247846286f7312c2ea429f863e0c2414f436390321c6429d84be80fb21fc03e4359817e21fc0fa807c869f310c286430b903e131433b88870a921caa153c82108162502131c60b0c2220e212ac72306f502de28680b6842309541bf410f821a128a064cc150e81031641583df0b6603241a540b78682163203ec677021d018e08683a5069d00fe2078801102e1b9c40c8827007e209405b881f018a208403e88230dde19540f8806307fe078c13c80a90b2e208c3d7853b0fba1c6435e854d0a7d06c641187190d7a153413240639002205c3738825016e0314410807d03e2206401f882710461954377881f0b02018c3f08001031f208c3ee871908aa1af4489856e818b103c4008821104a003440b807d03e2160403180b7103e00fc41386e7103205bc04381b3000208b429d87dd0f561c6413188830c6608bc253879f07fe0a9c0f180c482df208409a81a904f1031640c818f03ea10ba05ecb8506160ddc1348358807f06c4411882510560e7c4138801102e1b9c40c882103e201f43d7803f018a02f429d87dd0c5e05bc39d836305c506c6412880110420034415839f102e07c403e82f5018a1604119801300c60eb40d98667080e08440d8459b8d46111a217c8190a761f7438c87ab085d15ee20e8b3d059a2d4c42f89390c9211ac2bd45978bb21f6a1e5c3cb06660d2a1accb8f00b62e8c0adc87110b2190c16b86490b1102f6415839f102e056c17a80bd06b1152e2a581108b070d0c2c1458d86220b62007c00f03650836059854b0419145e31d805b10be145a2c4c3430b0f310c2c1c58305b11616197857b868621c42bd82d88b071754188457b8e060c4225dcc1d09750e2e1b48bbb07150e1e5dc83868ad7211c3254555908e30d229bc8310c9512ee4188c3488832ea45df4435974e18fa209cba7177d002e005861287db002c307434398da17aa1a0cc6d08810c466368434804b0e7c01242d58826208a046c015011905de188817680ab0154416403180622062011c1230045090e2bd881a8407080c40f412b8686207205cc0b91059039629b8242815f04ac057400d801a0392154c22906810836154893c8313062410641a7887618f20c6c62d0f0a1cea0a2c13f028a063411f417782ee0ff408681ef0e5505a62998592804b207c16a80250092069a004c3ed001104ce411884502d2209a022c045026510be09f8554818b0bd402580c48603018c18043f98caa208c169882483bf20640c081df02390c4e4118439104e18bc3ee86ef0f5212a41fc84ba81b7036c4114019860e28dc21785290ad600620cac7dd11a20c4c0ca42438a8e090a2c0c301102d15ee009882b103e0fd40f581a106361dfc03282388aeb0394043446b973611aa2b9c337065216ca235c65f03762e9a166cb9b0c7e2e9c5c28482837706ec16641b180ea11aa029c1b100a5056e415830905c5026e234811c8047075c01b815a8043008c010809a8ae3039c07484ce885f10bc1144497892e208a2b7c76304c9080e2ed82028a2f21c463687008a231eec3d0851685ef209417b8511084515b63b6876b0ef1104e3ee862f03121bbc34184c108260832231c77908c5015602a80ee85232a04148456b8682152c49842258e32089200cca8900310f5e31783d6803322bc00c83f686872a041a1881e89072cf41f342919262120a068c931052102e61f783090b65)) (q (ReplayFast.packedGroup 6 0x21c2a0834b0c66097c1ee814f09de1cfc48e881309521e5422740cf900220840068003103200dc41381d7024611d416381c7005a05f4319825f0fba1ea4181814f02ce057c2778883049502f60af855a80f704a4043407391a601a6625858880cb00e40a7403396a624e45c7832f02b6005e40f844914fe172c48b855d119d003e24f81c680171c1424c87ed0616047a001c8c31002002c4138003002e103c00740179046062c41081a103d6103c3fd8279026e005a007c8011042002c0f581a104f2048c50c813702de0eb409d800f0f9e312c1f98827000606f401f87fb0fea1fdc448848b09be30540c5831f0f761e2423e853b166a20945a584dd032614f403f876d08fe18945e28065027e17ec1fd807305e20f9437f84c500661baa032c8011042000c00581eb034209e409d83f30f9e04dc0b783ad0ff6137c412807f178a14f45a588271122062c59a81930c4a1e24245831f0a76137423f874b0e921db4517847d0f76133460a84a509d61fdc3fa81231432003c62581bd007e08940cf848700ca2aac37686f308e226445c2811108da0cb421d84f5049a1de4376869f07ca11c42f28291088e12442bd40658066019437f843307f617942694065904e121c5e2803f0006002c1f98801104206840f58279026e05bc1d68891099a13ac31683a10f9e28bc5a5818b166a14ec23e8c15079a122c0918a19001e312c0de8aab0dd612cc262899100e6019419683b70256134c27a8069167a057405286c500f500ce55588210d062e6c0198b85134a10ec059851709ea0b0a03dc47708c215ea007c00f1046000c413818b1002208400581a103d6103c13c81370ff6005a007c003007e200400588270372003c1ac8729000202fc43f87fb104206843e783f303d6103c13c816f061a04ec09b83ad093e137c44880730f1206b200bc3f3104206840f5816f075a2242007c40f1002002c00180bf104e00fc0dc887f0fee1fec41081a10f9e0fcc0f5827902de04ec09b83ad09be0f3444888cb0f761504112882509d614ec3d5848f090e176c03f862709ba1fd40ee86770eda1de40e58447098e127c34f8695045a01ea005c00f0ff6002a007c003103e02fc413803f100220840c587190a761f743d5882304aa1374275876b0eda18cc0dc87f70cee0d640fa885308521a24120848f090e077400781390fea10242968779088e20943688399049208bc13182ab01ba005c247877906fe0d1437f811507f613e200bc32306e9003e40f848f037207d405f887f0fee1db43b585250fea1d243a687790b1e111c36882628017200440f8003104e00fc4108825001604e4204830f00ee1fdc1fc8823028a1bbc007868b0e52188c3fa88230f5e14ec3ee81b10e8e09942fd876b090e033a007c801104a002c0018827103e2084204813900ee208c377830f07f2063a005c40f100206f441280d9104200fc0018827103e005c0a2800d14d2045c03c844914fe002c55580a505da010407f8c2900fe2f140dc83590e521a2c00080eb01d20e842ca8571017e21fc5a58c4b08fa14ec3ee87ab091a189c07082e10e8e26445178b9b0e96019408d8a7304f20e9c0f8841d134a0c94294892f119e2cfc1d5846b037621c421a84050c920d0c16c83110baa310c16b80e30106003c05e40e39556071c5c28a19171e236423d40bd8f7209b200bc003002e209c05e853501da1ca43ee87ab0c4e149a05ec82501b2207c0018827002e1ca434580bf007e06e443f8621047e123c394868b103e02fc0dc887f1002208429d87dd0f56189c07087470ea21d2c3a9811b0945005e001881f017e209c01f81b910fe005c41186ef031d005e4008821104a036440f8827007e06e40018853048203fc0fa80bf10fe1fdc05e8083010e20f40b7882f03e6079c1ea83d3089a005c1e983d503ce07cc09a87190a4a039449a833706660cec1d887f5074a0e5417d83b502da20dc14782e5107209d43f1823502f1005e400803f103e209c0dc800310a6209441080bd01b20904041883d105e1504071803f1002208440f88270372000c4298241104a02f404180d9107a20bc40f85db104e121c01f848f0372000c4298241010e005c0fa80d9017e21fc3fb87190a9a0cec1d887f50bf6043c2a987e309560fea071c7190a76063205ec801037a29a408b8079103e112453f800b1556029417680411042209403f853d01b2209c01f81b90006214c12080ff18522d2c0e581e303ae2e1421d81d501da038c0358b350cb22e141bb810101da075c50c81e314d22f1440f81b903ea02fc43f87f718961c643ee87ab091a07740728363076226443fa86a50d4e1a741788229039a18f45398b9b074e02f20eac8270006075441280d9103e209c40081cb03c615320eac7190a761f740c6c7ab0a7d04f638286830819043e01f88011042021c3f0810f05f5036640f8827000600fc4008821035200b40a2813d01b2000424f40d990461bbc3d78821035602a440f80bf037221fc09e80010d161ca431180d90c3e1f8427b86db031a208c377881f0b22221c0f183d109e21e7c3ad87590b55063611f85470b2e078c2bb83650eb21e7a0a2c8230dde1ebc05f81b910fe1b0c1ac413d90461bbc3d781ab0152207c05f81b910fe07d4429836d048207f410282ab107a18cc36d8253027a08fc2a383ff0cae) (q (ReplayFast.packedGroup 6 0x8e400882100fe209200dc801000620644108123000e0c5c18a88db064e20944108819093e11d40f981d7024600dc3498389004600340d9800f00b2100c01882b7044e085a00bc3c30782072a003c40f1002000c40c882103ae083c40f8827024600fc0038655104606e432d865d10fe2094489827b001a0eb4007817b045a05f431987dd095214cc39e879110c2108444d40078ff6001a007c00f1041001e4008aab037a000c50d88190dce2694059882103ae083c10e83e900f202940038b35082e048c4118037104e00fc0168c150fba20941af807f001a14f46258bc5003611f438c8b4b0cb20c9400b8279007622341d68a6914e60e9c01987050af630a4119839f021203bc17b835309de05943b984690e8500ce40088210006001c4118819005a209400d8017001a00ec1d68a69111a209c34881d70396131429e8aab037a286c37389a50166083c10e83e900f2029459a841716961964192871908fa0d7c625807f0fba305401b875700661f1c6148233073e0424077835309de1dcc02987428077200400188191042208c0eb80170a7a2aac0de8a1b0dce2694059820f043a0fa403c80a5166a105c5a58659064a11f403f835f1896209c60a8757078e0fbc6148a6900672cd45a58659178a26940598a73074e2cf4134857b093a0cfc31e8b850065005e411853d10022aac0de80031436206437389a5016620840eb820f043a0fa403c80a5166a105c5a58659064a1c6423e807f178a0d7c625800d104e1f7460a803702461d5c0d4810505560eb45348b3d04d205f45c283e7171e18cc00b809b088205fc43882ff0c7a216442f856b183a0d0c2aa85868037200441080071046209403f8bc5000620641af8c4b001a00b460a8aab037a286c37389a50166075c107821d07d201e40528b35082e048c40f844914fe1d5c4158c2b00260fbc119839f075a0ebc03185b30aa20a94062834714d204145c2824502fa120c21d801b10320e3412e83d907b603f407c86ad02c221d4172827e80370f7447e8a2f072624bc46783ab04e22e3c19785cb003500b6003882310022084001881903ae04a4412802d001a072c0418086803721c4469807a800f1fec4138007003600ec4008003103220840eb801b02460a6c06a88270dde010c0e1882f00c9010e00388010006206441081d7041e006c091829b01aa07bc4138691103e00fc16381c7015200ac34981bf030e057c412824b0b221bbc3ee8935033500ee18987dd0f52090409983ad0026209200dc0071002000c40c882103ae083c40f882702461b9c01f882500361f7431787a9017a02140dc86ef098a119c01c80430fee036c38c888304fa034c08e84ef0cca053c113803b104a006c41388011042001c05e86ef0086036c13e800310321f740eb81230c5e1ea401c8719023a1994113849702fe0a2c44184ef029e077c2338085041e00fc10c83eb07c2032c3ee871901a61db43178425103e06e43d480a9055616442d580010e9a0f5c08c80b506f21fd405140cb84f220bc0b381650196035c13a403b8b66018c2a880cb00020adc1eb87bd022a00ec3fa856c81470a3c1314043807e20044108007104a006c05e8089104e13140288003103218bc3d486ef0d7a2f1404180850fba305455581bd14361b9c4d280b303ae083c10e83e900f202945998417024620ac615801307de08cc1cf83af0a1e0d2c0628347020a070c3508b3d08b211dc2308b4b0146010c49040a38af6312c09384150702028c10d822107b102f63d488270c5e1f744008003103220840eb820f103e048c01f8475058e221c05486ef0d7a00e4067882b07de08cc152834b021a057c10181590f7e1cfa00dc8010006206441081d7104e1bbc00d8065903218bc3d4833b066e019200dc8011042000c4138825000e206453480d9017a020c41780b9035230a41088c4b16962ccc4008aab0006206441081d7041e286c37389a5016629cc1d38b3d16a606f41f48079014a087420b847708c200fc0448827098a014416686ef178a048c00d881f0eae1f7431787a90d7a248438c8039051a04740bf8187126a116449c849d170a00ca05ec6ef1032075c41583ef017202f206cc8010006206441081d7104e048c16386ef01b20ee405e40d99002000c41288191042048c163803f03ae083c40f888708ea03640d481ab0422312c0038a690b6602e410c8c2910022aac00188191042075c1078a1b0dce26940598a73074e06f41f48079014a2ccc59e8477015200fc2c884e5099e2d2c5a98939093a209c377821d082e1184091801b0eae1f7431787a90d7a248438c849700720a3408e849b037e18f40b2827704b22f145c2803281b320ac1f7823301720a941a5815f0285033e2c880da817b206431785730f520cec032407b8c7a216442f8c1d0c9a30bc6228582800f2094413880100062064410812303ae083c40f803f037200dc006807f017a1a4414e888d05360eb403d81c705561fd43fb827b002613141d9839b0c5e1ea438c85d10dfe220c0ba80d30b5e16c42198173030e001a05ec8011042003441380031032075c107881f007e048c0dc8037019e020c06c807b0fba18bc3d48719110605d4277814f04be05f406a849f055602f206cc03f1002000c40c88210246209c2628083001a00dc0eb882b00260fbc28782331276) (ReplayFast.packedGroup 6 0xdc412853d00da30ac4158a1b070a050440e8a690182034c1bb80cb00c60c2460a885f169624b445e8ba3001a104c07680e70cf221c40cf81e311a62164107864d013a01944634063806e209429e809b145e006c4c78815102e1f444d2807b060e0fa405b8801155602941c28a690182034c1f682ed02822e141bb80cb103a1124415881b073e209c071806d185601d41fa806314fe02a401e80ab117a1ee45d1805b08ae2164202800b85ae1934067800b05b1018e40a809b102e12cc0368013105608cc1cf8037075e018c139404f90562094036881b006e0a5c027831b01432094036801301c6026c40b8037102a12cc4008821024600b440e82ab0141038e207806c80170c4406a800b01b1029e400882080c7012417b404f90560e7c175823307de0b8c03a839f048e1eb402780a6801b2e8c220887111a6003406782d90622035406c82a100c61d0201ec03d01822cfc17440e181d6040409e40dd860e0f7c40d40db85de307c28e40d9988a0dea06bcc4306810356621837a81a72cfc23b40cf98960d0a065c325086903261678434818b10ec21a40c3859e18f205ec2a905f902de49882fc816b24e45c840b391ea209200fc4ff003d0096012881a8087010c410407f858201fa03cc40900f102ae42d881c8147165c40e40a1904e1f7440a84890de61b94302855f040e027e20f8082804f14bc221802704fd01f603e8814813b30ac60f8c2f188a0cc405b409b905600dc2b4881a811b08e4046893a80f30c6403c4089904e1f74345854e80770dac01d408583c6020e40a86f3103a122420084f312060cf203fc4790ac101f622886ae80f7083440d4079849204c2022c08f008901b63fd882c80cb207c53f844911b1016640d8a2f00b1018e162885880bb206440d8757145e205440b87d1134a286c555898f14d2030201bc80100ba208401b81a10a0d017601b88230caa207440f88270152205424488230df21f7431787a9025e0ac424b86bd02e202c410586db02d100ce517881b102a205c3e880328017002c06440598eae12f201bc0370ff620b202bc0950185014e2598775054500fe41382d1007d00de3fd8036809b0534407404383e21f840e2403b809a208201bc815103a230c02188270fee1fd441186f7081e1ea428f8497025e10e422986e30d2200dc01d867d112101460f18827025e12240a3868b0162244c04f404d812a07c4363404390461bdc413831308a610c201fc7d90abd00ee31787dd102a1be4244811309aa14cc10f82230e8d00e625a84b10e1500de41186f90e461c9411d86530a8900c616f877d006100ce4c789a500360df2018c0a105bd00b609182470092026402e402b970a0e2a010c4090041008e40b81f101160c02010c30f05a5007e09e82de8037263c2848814802f1a0c379851902ae205c2628256801f307c2aa400d8a6e193423e8c2a8017109c42e4007907e189c242400380061fec41640058ff620b2001c8c310022084001881903ae0014207820e800b103c41388010006206400380051046002c3d486ef09820c7c3ee862f1042075c091848101a6204c48e84ef007205640c4827d0cca003c3fd800d178a00840a783711896248416a8c15037a286c37389a501660fa41f68aab16660b9c03c80a5082e00fc0188b3d08ee118400b80850106199c5a58c290af5005e41080ab01520b1a007c82110560c7418d822b093e11d40b3815f06910036001881904fa199440f88011042075c091803f0816022424a82a7110e059c0af80a90b2220ac1158348801720040018007081e208418b83151032075c091800f00560cac194814e800b200441080031032075c002840f041d00162078801155606f40018a1b10321b9c4d280b307d201e40528b4b00621074412853d10022aac0de80031436206437389a5016608741f48079014a2084091801b00460034003802d0016007c0208325002e020c3338c29098a2d2c625803f02fe207c0c38935000a060c47e88270ff611f45e28c1514fe1d5c0198b4b10322084091800d003e312c0c1817f11fa00b423e8bc5182a01445cd8517170a0aca019cb3504d215ec24e87050d06146431e86eb145e264442f81ff0c920d342c2401790022aac0de80031436206437389a5016608741f48079014a2084091801b00462094006853d000e00b4005801f00822d2c625818302fe23f40c38185030200fc40f87f7104e1fec23e8bc50fba30542248a7f03ae1d5c23a8017058e071c0f9816702ca29a405481ab020a0ef41e2806d00020c6c04e8a2f032e09dc20e81e118520e4c144839d089a0c944978511049e0a6446782af075601f424e85d70a2e0f945cd86830fda0c2c37540318006286c40088190dce2694059875715560e9c2ac8930803f0c84191800e8017209c4008003103220840918007104a003401687fb003611f429e8023178a1f7460a8aab037a286c37389a501660fa403c80a5043a00dc18f81d7007e14840a981590136312c1c784ef00ae18cc31786270e86003c00f8b350eda1dac18d841718522d2c32c83250016131401880031436200440c86e7134a02cc55583a714d229ca018c57b0fea207c38286830fda126437581770dda098c026400b88fa305440f88211032075c44382c7015204142c8857b00160652016c821024620ac009831b001d)))) (q (q (ReplayFast.packedGroup 6 0x1f445e28a2f131e286c19680dd060e0fa440d88190eae02dc1f68aab014a0bb441081230de62e140068037182a11f40368449104a14f404081a1035206ac0828a7f080e05045348059119e034c1bb80c50196217c61483ef004e269401e8b4b117a02cc5d185c10882027420d8068810300dc412853d00da1124006847d182a1fec416882700821a4402e88150a322e6c25987d1178a28bc4c78a1b065a037418383e9103620643ab80b707da2aac05282ed10421bcc5c28a69009e034453f88af00b2050446780d306ee0314065885f18520fbc02a803b134a00f445e8ba3088221c429b80cf05b20c4406a84bb16960272013c23310360e7c0f8804b05ea009a034c4bb0ad601a2027c00d0fee209c3ee88150966208409186f3091222a410781ed03c61aac3b489030802140c0ca8735009e1e4a036cc150082017440a88270a322e6c2598bc50ff620b4517898f14360cb406e830707d2206c40c8757016e0fb455580a505da208409186f309122e14006881f0522031c0f5820f003a068c0a081e303b21aac48186b7166a120c062885f104a07e4053805b10e2004c614877f03ed0106040844900da00dc40a84b3104e1bcc02e88250a7a055c38386ff145e263c50d832d01ba0c1c1f4881b10321d5c05b83ed155602941768041169614645cd8bc50ff620b42448b85104200343ee812f09260ae43cb8207166a1cc439c83670cb20ddc062808514fe24a4457875d117a2e8c2208871080a020c0498607015206a40d5808d0b26101c02487110846074c3dd82330609024e5c28aab145e263c50d832d01ba0c1c1f4881b10321d5c05b80a50cb20ddc22488270ff620b440a84b30fba021453f8929115e1d7445e8b9b17461104438800d08fa00dc1c487d11042048c379848914d2020c0f1861507ba269403980c10c9e15ac06d800f019e03642c64085810a083a040c819006e01b440a882700ba209429e8a2f131e286c19680dd060e0fa440d8757016e0fb455580a505da01045a5851917361f445e287fb105a20840918b85103e2a0414880c703d6083c00e81f907e6048420e82b303b2224403d80c5014e0eb44d2877f01be30a4005406d806e205425988270de60174412853d02ae1c1c37f8a2f131e286c19680dd060e0fa440d88190eae02dc1f68aab014a0bb40208b4b0a322e6c5e287fb105a2e140068c1508fa04bc59a865906ee031442f8093104e1f7440a8489041e078c040806c8127207c53f8449125222bc3ae88bd1746110443880130a6e30a4067856905b209bc188827101aa170428a84ba810306dc0d7405d8ff620b440d88211032048c40a8037104a00b404086e500b9020640b81f10126095c2b2862b103e0aac00086e501c5017601b881b10422064412802d0ff620b402e808d170a00dc412853d155628bc4c78a1b065a037418383e9103620643ab80b7014a1fec040881f089229fc49488af104220b402e8a6900b2233c0698377005a0aac1f682ed0282205441386f30912003460a812f0a862cd40b58215185222f405682710b9611041b783970025017640d87fb104a2064040881f00ba206440a88270de612243ee812f05721e5c39c84011042048c0f28037005a091c416881503c6107c0e7809705960b240f9883d04ce0f2414282830b75017640d88211032048c2b2805d15561fec4128081103e11244c78a2f01ba1d5c50d832d14fe24a44578815006e14f441386f309122e143ee812f09261e5c1038b35042a22f45a582710b962cd43fd882d052e30545c280370a7a2aac517898f14360cb406e830707d2206c40c8757016e029440f844914fe24a445788210246159402e80d306ee085445e8441104e0fb41768141015a0dbc3ee89a5102a12cc3e8802d048e0034534808306d2107c20d8097002630a41f780550f9502b6061872f0191020640a84b3006e20840168247105a048c41386f30912031c454820f003a025c16582c903c6076426586ab12060ce4056838901ca0202056c815104e1bcc00681950d6e1f7405640e58cd60f8c13540e3902a209c37984890fba124c1038281010502b63db87970159001e3ee800d0e3220543008007044a12b400d40cb902a209c2448b85001a305438c87dd10be004c438805b08262ebc5d88ba30dba22f410a8b350f521ae435440c190321d5c50d8aab14d20272053c81b058a0afc0c882bb07220ea2050c82d0faa2054300800d099a082425082df014212bc1f840a1905a1224298409d9736216428a8baf17620afc2e086d709fa02ca04dc00d017e2054379826100fa214a048c8171042008c021408d835206ac043407b855a233203ac6f3102901ce40a828d11fa13fc07a815080db205410388f680c702a40484013982a11f4009404f904e22ec0e8845c803720543008200801b003403688011042090c412400d8ff6206c413800d006e038c412882b00da0c641af8819102a123200ac31105ae0352009c64900e5003640a800d10321234413400b81a60ddc02d8871080a24b445e8ba310b2002a006c81b001a026c40b8815104e14640538037104a00b43728815104e1bcc036882b0026028400a881d09120232006c827102a123404d8a2f0036263c40a88170fa2269403d830707d2206c3ab80b707da013c4008aab014a0bb441386f309662f145cd8b8501c6) (ReplayFast.packedGroup 6 0x1f4400489a51042000420482490042251c517825b01a60ddc06284b3001a209c3fd86f308fa01e4614835f063e30541cc8449009e29fc5a58287016600f405a8ba308820dbc3248a7f102a1f442448b9b131e01942e0841b11a6035c16c8311069e30fc3a0838700560a3435c8b348013206440d88011042004c41288270002207440d88011042102409c881f001a1c64004820f03c620540ed86f3091219e4481878f0329004e000803700422092000c0011039004640a844b0c69003e00687190ff2205441384890bf2155c48186ab01e2124c28181950d961e4a000c8010001002e006801b0015002640f8817036a0ab40d28094800f209c0068815099a0dca000c81b1042001c0f888150012180441386f30912003401b800f0022207c3fd80bf105a004c25a84b709720984232887f016200043108803104a008c21f8091015206a4051850b06721324066888e802700340048011103e02fc41387fb001e206c410800703e2005440a86010de6122401b86af00fa213448183390162200c412882d1042008c00b80130352025428540139042004c0214017862a0a6c0bd4013905a023c045883d105e15041038401009a157a008c013000e002440d882103e2005440a8601104e122400840138ff620b2008c3f3104206843fd88030022069409a8317020e02ec17d401187e620840d08891053a0a6c04a843c801f002440d8821000e07c400a8815104e1bcc244800d0966006c008807d109a141427184d909c2004c3fd8017103e02fc0dc80b1081e026c232887f02ae188400786db085a151c031858e802f07c422f806702ae02c413d882500960bd41568056802b209c3fa88150c021bcc244800d099a1c643ee87ab0a7602243a18209001e005425a84b701360d4440f4015801a205441386f30fee10aa007c81509660a52005c7dd0449001e4138009102a205c37984b30026180435588210016003c0088006801f209c00488150c02205c25986f30d56122442685010a0601f400d87f5001a005440b88270012205430084b30de61aac00580070ff62e6c5558293166a286400d800d00d6206c5c2882103d606841f9845f178a200c448829d05361f844128b4b001e06e404d8088801f263c1838a2f01ba0fa41f682e7134a205440b87d1017a029420b8659006e14f41bb80c510362a0400c875d117a2e8c2208871080a003c2e0891704a229a40194015903e02fc0dc87f70162026c232887f0c4208fc01885350a8e135c2c587d90801004e3fd882c8023205441384890de612cc42685010a061fd400687fb0d061464009845f103e1fdc00f858b007d003e28a856b019e0b6418880d505ae003c61485cd057e0092005c7fb105a205441386f3001218042448817083215f4259884d00fa1aac00d87f5001a230c3fb80111186200c0048827102e206c41088150de612cc3008489083215e42bf800d00361aac00588250ff6048c0f581a102420fcc107889102960eb402483fd074a1492008c81f017e06e4058809b08ca1884008823e8027205424486f3096621343fa800d0a32117c40f87f701c2007c008c0310a8e135a005c719032900264018009001a1c62004c7fb10362054413848900160024008881f104a208440b81f1103220b422d8037005220f402583890246205437982f5066a023404381e50546185441780f3015e0764265854107a6054419c844d00be011c3328163044e09d2008c00910362084005881710321fec4168123018e22a40908213011e0c5424540098ff620b40088821103200dc0058817104a00a41558b85155628bc4c78a1b065a037418383e910361d5c05b80a5024607c453480d107ee002422481a114fe016446780d30a7a0ddc40a8827015202ac3ee808909120a0460a83ed05da050402e8bc5001a08b40098037175e2ec43dc86d70106078c037401380260bd440d8523006d004e0d38c2910be004c438832f117a2d2c4964011902a1fec41688270fba022440c881b1042048c0058817091200241408c15145e263c50d832d01ba0c1c1f48757016e0fb455580a505da29a406883f7028201745e286f3170a003430a81e300a2240c0718401166a1a44341853909062e6c0cf81a700b6217c438801318520fbc02a803a8013209c40d88190ff620b441081230016205c0f8805d103e031c41281030216207c004804b1042083c0ec8123003a07c422d8037102a069411b806100f6101c086819902aa005a005c05d178a1fec4168a2f131e286c19680dd060e0fa440d88190eae02dc1f68aab014a0bb44108123102a209c3798489170a003401b87d1096614645cd80410d22009c034881f14fe112449488af028200d4274800b035206ac5348059119e034c412853d011a0ddc008802900b600bc4d28871038200f4202893f117a2e8c42c847d067615ac05c80cf1852005416c400b94d200dc412853d170a017440a88270a322e6c517898f14360cb406e830707d2206c40c8757016e0fb455580a505da20843fd80410d22009c034881f089229fc49488af028212243798123096600d42748bc500b2233c0054035903200dc1c48bb100e61a5c01a8183008d002e416889107de30a440c8037071201b433180731696002a036c32b06760f22034c82d018e2352013c7fb105a209c020869100ba205428c8b9b0966)) (q (ReplayFast.packedGroup 4 0x218c2fc85f10b32252a003c00b1036000409c8409102a20744138489001200dc0d0882500ee01d40038001006e10241af88010025001e40c88010c021c3426286831206001a005c81d102e206c00888150012209c34186f3103a000440d8139006e102441280770fba03dc26884890926205c2598519001620641af802d001e0c8419182ab103e181404f4011800220941cc803704920024413882d0d0e1f5400687e70272205424485190f4a1c543fe87270822207c05481c90f1e1e6c385803903c6026404b81250142234438d82e1103207a41c180110029003e40a80010812068401c8139006e01dc413800906be00b41908323033a1bcc0074015904e002440a82df025a0efc03f400980121fec4164009800200dc40d88011042002401088248013002440e853b001a205430080011036200441081390812209c379848905f21f7405484d300a6213448181490449002600080371032206c4008821081220941af80090027000419183211042102401b80450a35002600080371032206c4008821081220941af83230642008403c8399070604e400481a103560aac017804903860704402807101f619c2004cb9b103a206c4008aab131e0c1c5348117143608a40fd84fb014a20643ab881506c203441fb8141170a00dc412853d102e) (q (ReplayFast.packedGroup 1 0x441040038006206a000c0050016205440e882709120024000800d006e102440d81f1000e207c3f6882500ea0eec3ee848d10320d7c03c87190026) (ReplayFast.packedGroup 0 0x40e80031002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800082008004000000040000000000000000000009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800082008004000000040000000000000000000009000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800082008004000000040000000000000000000009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 174, 206, 219, 229, 235, 251] 0x800082008004000000040000000000000000000009000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
