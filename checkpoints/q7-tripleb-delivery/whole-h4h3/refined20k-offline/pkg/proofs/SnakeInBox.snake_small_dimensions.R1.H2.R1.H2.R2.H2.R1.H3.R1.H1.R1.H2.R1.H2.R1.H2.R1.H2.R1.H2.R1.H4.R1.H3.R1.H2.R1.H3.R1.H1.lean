import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4346)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1722dc1c837)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10a60d418)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1a22c448889) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xeddd4254)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xb6d66234)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x13a844)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12789e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63ac5d8ab)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114e22442)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12f8ae)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xc758723e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13365f27c)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xf61cc35863)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5)) (.fork (leaf 0x13e2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf5de4258)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xbfd782ee)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13c8c8)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc728e3)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11be3026e)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xced96242)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13866927e)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10d613266)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf1ddc256)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbbd702de)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13b846)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c124e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c678cb)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x117e2826c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130830)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcad8e240)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13f84e)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdf5b736c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x111e1c436)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x5a034)) (.fork (leaf 0x16e27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12e82c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x12f65727a)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x11018f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe9dcc252)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11fe38270)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x132834)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd259d338)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13ae6e4da)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x114a27)) (.fork (leaf 0x1021e43a859) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1338b6)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb8d6a236)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643484)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13623445883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe35bf24e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1368bc)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xff5f725e)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x120810)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13466127c)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12681c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf7de825a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12d653278)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x105e04406)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd0d9a244)) (leaf 0x1141bf)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x139e6c280)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 39 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615266)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc78881)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf3de0258)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12964b276)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe5dc4250)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1378be)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1025fd3f8)) (leaf 0x1ea35462895))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x121892)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13766727e)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18624c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe05b9370)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da394568a5)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x113e2043e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xfbdf025c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13165b27a)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12a824)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb4d62234)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x121e3c272)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10960b414)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd45a1246)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13be704de)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xba15426845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10ae0e41a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeedd63aa)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1922a444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe2dbe24e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfedf625e)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x133e6027c)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdd5b324a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12d8aa)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc0d7a2f2)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12c651278)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f18d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1101b1)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x138840)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x122814)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x140850)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12589a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d452825) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10de14266)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12c828)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x128649276)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x128820)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x118e2a26c)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x101dfc260)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xcbd9031e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x136e6627e)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdfdb836e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11361f26a)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x5d03a)) (.fork (leaf 0x115197) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfb5ef25c)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13065927a)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xeadce252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11a804)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1398c2)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1422741081d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x108e0a264)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x123816)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13b66f4dc)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10ce12266)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf0dda256)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x126645274)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe3dc024e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c668cb)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11762726c)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xffdf83ee)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x134e6227c)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c841) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdedb624c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11161b434)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf8dea25a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1161b9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13d84a)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1298a2)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11ee36270)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x106e06262)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd1d9c244)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13a66d4d8)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd219c32863)) (.fork (leaf 0x1131a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e478881)) (.fork (leaf 0x10e195) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf4de2258)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x11d88a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11ae2e26e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e6827e)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe0dba372)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x114621440)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfc5f13e0)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13e8cc)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1a224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xecdd2254)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb5d64234)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x122e3e272)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c629451883) (leaf 0x153876))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x109e0c416)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd55a3246)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1418d2)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ae0e264)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1a626c49883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee5d53a8)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x11b806)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x13a8c4)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba354668c5)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11562326a)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2402803004003004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfe5f525e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xc758730c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13365f4bc)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d875) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c440871)) (.fork (leaf 0x1622a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x85)) (.fork (leaf 0x16e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12d82a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc05792f0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12be50278)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe75c7250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3ac738e3)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11c63126e)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1318b2)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1386694d0)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12581a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b452825) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10d613424)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf25dd256)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xbc5712e0)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe45c1380)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac678cb)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11862926c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x12222408809)) (.fork (leaf 0x1762744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1308b0)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xcb58f240)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13666527e)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13583a)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5b036)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x104159) (leaf 0xfadee25c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12fe5827a)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea5cd252)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb355f2bc)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x139842)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd2d9e33a)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13b66f280)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e43a839) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10c611266)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16a2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf05d9256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb956b236)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125e44274)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13623c45883) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe35bf37c)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c668cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x116e2626c)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xff5f73ec)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x120890)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1346614c0)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12689c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b268)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf85e925a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1101b9)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12de54278)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19e27c4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x129822)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x11e635270)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x106605262)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd159b244)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280)) (leaf 0x1da3ac5686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x20238440861)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10e615428)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023f478881)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf45e1258)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x11d80a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2744680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe65c5250)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11a62d26e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x102dfe260)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1376674cc)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba24c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3945a8a5)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11462126a)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x72064)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfbdf03de)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13e84c)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63cc758db)) (.fork (leaf 0x16224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12a8a4)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb5563234)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12263d272)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xde19c17827)) (.fork (leaf 0x14227448821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x109e0c264)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xd4da2246)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x141852)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xda19426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12b826)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb8569236)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x125643274)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x11e23445883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13683c)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfedf63ea)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xc8589310)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x133e604be)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d85f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b3364)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x87)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf75e725a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xc157b2f4)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12ce52278)) (leaf 0x1ee39c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e4748d9)) (.fork (leaf 0x19e27c4888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc758e3)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x1388c0)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x122894)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1408d0)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdb5af24a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10de14426)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023fc7c881)) (.fork (leaf 0x16a2744a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12c8a8)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xbd5732e4)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x128e4a276)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1288a0)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13783e)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1025fd260)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x121812)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x136e664ca)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b924c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b45582b) (leaf 0x63e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2026a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x6604c)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef3dc)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x130e5a27a)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xeb5cf252)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb4561234)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12163b272)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10960b264)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e42c839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10ce12422)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a25449815) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf15db256)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xba56d236)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x126e46274)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19a2444688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe3dc037e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11762744c)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1005f93f0)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xca58d240)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x134e624c2)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x20220438841) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdf5b724c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xda19422825) (leaf 0x111e1c268)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf95eb25a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13d8ca)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x10d18f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe95cb252)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11f637270)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x107607262)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c336)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ae6e280)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdc5b1360)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023c460881)) (.fork (leaf 0x10f195) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf55e3258)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xbf57723a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13c848)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac728e3)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11b62f26e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1035ff3fc)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e684ce)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12781e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x114e2226a)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfcdf225c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x132e5e27c)) (leaf 0x1de3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb6565234)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12363f272)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c629c51883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10a60d264)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4246)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13d673282)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2de22dbc4f316ed12b62568aa08b6b12b454f45b3895a2a722d7c4ad153516b62568a98896712cc54945a389662a422cfc4b3151d166e2598a8c8b3312cc54544b5896a29da2c1c4b514e915ee25a8a728a9312d4538452d896a29ba295c00b14cd14a626b8a0e8a4f135c506452589ae282a291c4d71411148625d89ec898313044ee451f8982276a261c4c3139d13ae26189cc896f26fc27584b71361145627589ac8937228c24d446d914e11b2230c8a308c1117e451845e820f228408341b98372184445d44ff9156021c27ec2ed019913ee12284788137026c23c44f581a222aa279cb7300022dd2278ca790a2629ea274c13d115d134e45580cd004e034a265c4830d5a1b1445c84bf80de01aa25ec7890f1611ea25cc87b0f95012e45b820b0096084a258c9e513ce125e24b88b0811712c404588b2896b29ac2428a6c89672a1c544811b823622ba256ca9509122a5a255c4d31169032e52b8a55145223d451540c5947e0314520400b8016294451f8a4105ee002c26784d714a2032c4ff8a0f1442002c26b84bb14a2032c5298a37147228a45158a1d141a13c44fe42f7942623ca065ca41147e27d447589f6801713cc06584d71422133c50184cb13e613044f182f7095a12cc25a84b90956002c69a8d3312e5002e0058980895712ac4c744b9897a266225ac4b9134d12ce25a89b6895b12b44e342f7897e2752065c4d7099e12ec26084c3144a289c5098a0f13fe28044fa89f713de27744e780cb096e12cc4d789b11356267c17b899c819726fc4dc89bb019613a2279c4d7099e12ec51d8a3d145228ac2778a21141e2804278c9ed13ca23944f344ef945628a450988f089d713ac4cd8481133913ae259899e89d313bc45544d7940a121c50344cf8976132c4f844bb899e135c25d84b7096627044e189bb135e26c44d5899f05ea267226bc4c313a1133e26089de8997132c26184bf13a5132e26089e08987272400189ca8983275c24189d8897f12b425d89c4895b12d425689b4896b12e425a89a4897312f425c8996897b12f425f8d331a6225c225fc00b12fd12f6255898c897712b425b89b2895b12d425689a2896b12e425a8994897312e425d8d311a5e25ba25dc00b12f912e6255898a896f12b425989a0895b12d42568992896b12d425b8d2f1a5a25b225bc00b12f512d62558988896712b44c884b3096a34ac6948968896b002c4bb44b389562612256c4ad096634b4695896a8967002c4bc44ad930e12ae4528982801722844ba4009801224a400544a38012249c00544a18012249400544918012248c005448f8012246c00540078012240c0054005800a23640034489800a235c0034487800a23540034003800a234c00340018002234400144858002233c00144838002233400144818002232c001447f914e228c462447d914a2284461447b9146229c46044799142229445f44778016227c00444758016227400444738016226c00444698016226400444678016225c0044451911e002a227c88b00151136433800a8897203400544498ece002a223c765001511163178006888718b400344418c56001a21fc629000d10f63138006887717d400144398be6000a21bc5f1000510d62f78002886717b400544318bd6002a217c52d000d10b62958006885314a400344278a4e001a212c525000d108e291800688431484003440f8a3e001a206c4ff0005102e27e80028813130400343c5897e001a1dbc4bd000d0ed625d80068747120c001439f8902001a1bcc47f000d0dde23e800686e711ec003432f88f2001a196c477000d0c9e23a800685f711cc00342f98896000a17bc44900050bd6223800285c7001c222800485af001c22180048573001c21f80048567000c21d80008563000c21c80008523000c21b8000851f000c21a800084f7000c219800084b3000c2188000849b0024217800a841b0024216800a83f310a400441e3884e00220f0c4250011077e211800883bb103c00441db881a00220ecc40b0011075e204800883ab0edc00441d3876a00220dfc2fb001106f617c800883470bdc00441a185ea00220cfc1e3000906760f080048337077c002419983ba00120cbc1db000906560ec80048327075c002419183aa00120b7c1d3000904be0d18000825b0684000412b833e0002094c19d0001049e0cd8000824b06640044123832e0022090c1950011047e0c98008823b0644004410b825e001207fc12d000903f6095800481f704a400240f9824e001207bc125000903d6091800481e7048400240f1823e001204fc11d0009027607f8000813703f4000409981f6000204bc0f70001025607a8000812703cc000409181e20002047c09f0009023604e800480ff026c002406981320012033c0970009019604a800480c7024c00240618122001202fc08f0009016e046800480b3019c000405780c6000202ac0610001014e02f800080a3016c002404f80b20012026c0570009012e02a80048063014c002402f80a20012014c04d0009009e0258004804b00a40004023800a008c0034021800a0084003401f800a007c003401d800a0074003401b800a006c0034019800a006400340158002005400140138002004c001401180020044001400f8002003c001400d800200340014017915a22d445885c5116a220c29a85b51169) (q (ReplayFast.packedGroup 6 0xd22107c8b70426236c107482b81260244274446b836a22e2024c04908d622aa368c7e10fa5189632c87228bc318b4469847e828b05144574539905e20ac4644531917620d441c88b9036a0cca295c6f90dea2322293c6251179148645d81b106a60cda277c8a90182236c05e44ed917606d41f6833289cb10040b244d7916612bc36844cf8a6214e423d4463910e118a0c7c8b5099e063c45744cf8bc222aa25dc53b0a7a11ea25ac8bb060e0e4419944b3875e2272256c8b10ade24ec2b540d7813a04bc23c40c58d5e1aac23d40c3915613d447480d681670a9415088c6801723dc48d84ad0966130454284b50a4e148400584bb099e135c5338a5514d2284c27780c31426295c52a89e513ce02cc27288a8818727b450080c51426295c52a89f513ee030c27688aa818b283c4fe8a0d144628dc0628a4c8a43148450e852b019628ca293c52b0196149c51b8a4f001629a248dc53f155d23de5588abe8b0714fc55644c18b0623dc2928a4f0982149c51c48f794ca14945248a3f1482298c52b88f714a914962608a35146613bc261c4b71431130625b8521143d12de292891b124613042618919096d248e25889ea923705044fd4919923222ac4dc846b137524664dc80491375001e5b2800716cd24265cf80051741240e5d68655175d1fe63fc88ab18d60bc463447f998d21d7c63547a9915a1ea445d8ccb0ff233323d4cccb073633321f7c3ef19ee211467a43ef91761ea467b83ef19e91ea63d488bc91f7345c2518d188a53347c0048d208a4f148451185290282133c4ff45218a4e23ec258852091f705044fe44b193ca22c44f384b1093222a229fcaa3116a14fc55248f5972607445c8416582ca22ca479c8bb05fa1bda478c8b1106623b6288856691d71c7c40e414193ea02244fb413d915e04f4078814091cb22dc22c873b0f1d236623f848708f9235e45e8833104923560e481fd0349234e302866691a3164c2c8862c919f1a5434d48cd90d61f943e648cb9162144445888330baa15b23e9c7d312a61f32462c56d11611a6e34d847e91871f843e848c185fe0d5c1a248bf91761e644a3879a914b08ac114847c894b129423f4703986a30dc41487031171228e45e881d12ae209227dc24109f50fbe1f7884511750f7e1ef88bc914322f442c877f1039227e1498191053122760e7834091371dd43bb847a8a9b153445645378a6e22d2422c8451161012e45b8213009622ec19d8333033a03ec23e4393871a0e4c463464f8c92193c23d4049809222ba44cc8bb06020cd4190c35306aa11f218fc321063e11e244bc8b90c161cc435688310dbb1b7445c489387da0c1c1f247958f2a22ea448c7e70fc21fac45d81b50415223e65787b119611e46380870508fd1de649a8726860b1f2c3bc82ff060a12e445e47798ef222ea0ddc3f103761e4419a439b87361fa63f488b6815f22ac04180af01a5222e0e3835310f30d2c47d834490ef22cc088817902cd0f7611883dc8eab1d343aa88c88ab7035c23f80050be515662ad855911911c7e361871e906f18f423d47a999ea33dc3d48837117121b631f87890f991e0e3c1878108f51cd656b8ae681ab0354455465d8dca22e2273c2ff0e690f16454865d078a139a3b0c84d0ec1219e457814711f61a0a432c52f10bf141c280449199be12446704829986a0aa461b480d9156061c06b480b81ae22aa401c47f0c0a1b92068c84d10ae1d2a045c8ab11ce0342044c089011622aa3fecc0918391fde63a848f18ed1f6668087d8805b00b43a943e192320f823f7c30707b51e1e3c38d0a8fb31e1c68447c98f9222e239ac3ed07c5183e0dd860f1175108e456854d0846152a32ec3b70cba11fa1eec3ed07b9197645b8735088619723e4c2631212099239ac3b70e691ed645783ab0d051ece3e889670f9d1eae657835719611ea667a83f119ed1e3e45b865f129619723c3cd050942341a3b3c63d0d8217e42fb47658c5e20723b1c87511291a3e45b868f0fde19823b0c857119110fe21f88a88eb318dc3904753916a1c2a0a3c147115d1d462e888b08e971a3434788c8887f24bc27343c5916e0f14316847f087e197239fc33712120ce239ac43f08fd19fe33f894b0cf91cbe30588310f291ca645a887d0e4b14d42dd45eb8bd622e2391c347121e0d22390c6b90e9e1c9a38fc6c108f51c7631c87ce88231284208471187ba22f2385c8a909a107b60f681e708f11c2623f862d0c2e1a1224cc075093222e237bc8bb06660cec07d835308f91b4e4578119074a13a2301c1f70c0501c60378071106a22e2368c8b310ba1622363c4850a0a1402362c11906811afe45e86bd906a207a2a9c5530ab21842354c4850a0a14c42804689854e0a8c23e4683828222ba33bc86d105e1fec44646718b9e174c46446598d0225243424631906a20e412f462f8f0a1e1c23d462d8d221a2c23f462b916e115c34886628c530bfc1f24627862218961fe83d88c331d2c3a888c88c231bdc30842518e661cac464424f849e094423c45eb8bd61b84308c6fb08fd180e0f8847880e301c42b345f591660ff404081648be7036c06e847c8be3211c41a83e08bdf0f642f6c24b049211e22f5c8b90dba10fc370423d847e08f423c45df8436088423e45d99a4e34da279c4f316fd16fe2798b7c8b7b13cc5bd45b989e6) (ReplayFast.packedGroup 6 0x1272084c3b3021112de25b85b4896312dc52284b111f62972248c4b70a7e1ea452343ef89220fba4bdc49112f525de4bb897a934b32b465e49a3995a32ea4d0ccab1975267e6458c9c933b322c64d499b98b216f24cccc331891265e6188c48932b30cc62349939862311a4c8cc09183d263e5f08bf6931b2f8c5fb498b97c62fe24c4c5af179913ce5a184f2930f2d14279498596362cba4c1cb19165d260658d8b3092ff2bbc581400b80162b822daca450a7d12de2da84b7143516d650b8a308a53343c29445a39a1a14a22c1cd0f1a2513ae6868d1285ef0bdc566400b85ee002c56744c189d62ae217bc97f0b0616d42d182f709822a0a4bfc4eb157925f62758aba8a53344429447879a061e1a1f7ccf307dd25ee67883ee929b33bc4a6497999da2532248ccc9092125de663849091b7331446d47f99986236a2dfccc10b7d16f663385bc8b7331942dc47f798c61fdc3fc8c6e8fef1fdc63d4975987225ce6118971981e25be5ff896d97d2248e5e9890991ea2efa2d7cb8f0b5d167e5c6859e8b372e2c2cd4903970e152247ac007120624245c288f5172924264848ba29207240c5d844f396aa13ca291cb530a45147e5a8851e8b6f2d3428a400792d616dc0038b4b12462d6a003c00716d125ae59a896996422566585895795ea252e572891995aa16b656185998a5a2aca29fca5b096114b647d853f0b5a166453e8a590a5914fe29f8aa691f7290c3d4ca17145905064d581408bb326a40a045298bb214a447d8d1c8a5314a469245d98bb21ea447d8d1a8f5314a46914491892233743d48cd28923124467348db91b6336c3d48cd091b7124467245bf8b7e33643d48cce8b7f124467145bd8b7a1fe463945bd8fee31fa2dcc5b90ff231c22dcc7f718f916ce2d987f918d916ce3fb8c788b5f16bc2d988f5173916ce4848baa8b5f240c5dc459f8b3e16bc47a8b9a8b5f24245d4459f92062eda2cdc59b0b3e23d45cc459f92122e9a2cdc903176915262a4859b11ea2e5a2cdc909174915264818bb289e713cc2a4892316c515260038b708a4716fc291892316c1148e0038b6e8a3f16f428f892316bd147e0038b6c8a2b16e428a892316b914560038b6a89d713ac2d982f71502167a275c53f155512c625885af0b36152453f44b18a7e2aa20a0c523028212c428f84eb0a2a246222dc45b006e22a2435c77d0ebf1424280455b98be31742ad8c5d05b6317a2adc73711710bc63af82f1115512be25788ab0112129c2ad45ef917a0fec2f74101890a04c40898100907330d461b870311b517de00086470c3a17da372c2cd0dc91c76251886b111911ae3f3871c867720cc45d8839106a11ac19d489d87f6227246ac00111a901ae24180a3010201aa474c8b509b514c6419853087bb0f7445e485f890a217a0d2c00103560c040d24763890601bc119806a801300243b1476780021d9a2f1c18f0bc5189e31388bc85370a64487829a91bb017c04682968adf0a7447482968adb22c42b7892d0ad9022e04580d48e7f1cfc45d40a1890e02821ecc3d911790f8e1f188bc8b17162c459456b8ad622c22b4c569116121a62b788b08b1b163445945518aa222b212fc25f11711e5e00085f68c671e5c45d44a1894221a2002c0050c6502f605e88a88dc71b8c45c46df8dbe22e23b4c00103491b8637088b8891f123c3b446678cce22da332c665116d0cce19988ba914f1214080425d84ba22e2130c2611171098e13188b884cf099c45c426584ca22e244ac48300d5030606088a8817302e445440bb817622a205fc0bf1151082e10588b6904b12040154143828622ba104c209116d079600281e490470cec45d4331866222ea19bc33711750cd619a88ba86730ce445d413f827e22ba02ec00300b9146e08d88a70a351406242850082d305a4459416b82d622ca0b3c167116505b60b688b28427084c45b4211842222da3ccc79911751e6e3cd88ba8a9f153c456454b8a9622b23cec79d1175197e32f88b69043128c44646638cc622da40ec82111791e4e41288bc8b77002444a457b903a22f22b3c5bb116914962b388b089871e4c45d445d904622f2215c81f1179033e06788aa819b033445543db87b622f21aec00908550d661ac835d118d00de01b88b708ba22b217bc57b05ee297c5308a5714aa032c29282f714be032c52a8a5714c213dc5208a45145e130c50984aa8a4b22a407188ab147e291451784c31426137217bc94b0a4a290451f82f70a4a28fc4ac894b12ae130c5188a170a460504258851f09d6246428a89a911ba26aa4acc525147e252c4548a2b145e255c26142f7945228bc17b84c292af284c05441fd83fa080c23c48a3917a216c45149558802046425940ad816202b423c49539156061c02080cc8e5f1cbc45d494f861611e2069c0d31155246648c89bc8a4b149452443ef87de33ea4a6c3ef19f1252e2928a4a896312c44f44141828227e24a4c8b3010e061c0b249479162124c4a246618cc222da4a2c8b10b2615aa49ec7db0fca1d82372c8b9059e0b4c45b860b0dc924be5f2822317cd24a658e8597163d249e45885910a1615ba37ecc350dfa30da492c00508f9248e5ac818f16ad246e5958b2d163a2c7c5888901161123de5f2869317cd236e37f88c88b13162445948d3917a1efc3e0881e913b073c1a5482f8232))) (q (ReplayFast.packedGroup 6 0x295225bc8b9181a20a425b4a439166100408c816693e317442a549e3828213c456084be93bb1e1c4bc87d9148912a62ed84a88c7718d431d847a899f1f9c26749d78b8a22c2005c4f11562290c00545d999020c7464144f1915a13c4458445b93ba22ba0a0c8ad0282116c2ec474593ae22e44f189f1116d156e62f8c5d05b6156c3a288b685b70b6c4544a459a2a14a2521c4c105ed28f645e83fb09cd1eee3dd87b908fd0ec61d883a50f9d28ee16a82dd118d28e650689c508f928de42d877f104d27264e488ba946b071c151856e9467295c0718a54946322ec45b86070cce11142614a2f859a0b1a516c5ff0f291aa623d87830a321aa24fcc8b70e6227e2514c87b0ee6209a513c5050a95259e45e885d12cd1f8e42e8403053900ee016803b10491d261d283888a1f22c42c8850f11891c763f1871c82c30d1c0b0834a884b1494212856a8e8f072c3b442db8e8e1d2416d88b68e8f1d1c45c4a2586421c8a511c3410692071c07f847c93db22dc31689ec81df03bc3334a2187fa0f9203cc07900d9287e1c588c6943b20d42b5400990aa002250dc27104de21e250cc5fb0f2d285e13787c8942b328c6594a1195a2055c5694937821e0d5439148dd958216b22b4c8b10b26124c25844b7982a30a461f44b1916215a449b856a895312a42c440cb896e032c258432b86560d222abc833116102e601b8459017102f6568855715a500be05e80b911ba00bc23e4a0f995e1eec6584a0d917201cc15387c8855f30d41578c36939f0d4445d490d868a24341a4439f88ae0e7c4e74a0b915a142c2ab854e9413100c1fd8966940f2bcc57d4a0581ba22aa501c78913f91e4661a8791186d10862c684210b110026403800894031f9c3e645cf9162142c2e788c4876f19741db86dc93ff07341a049fd8bfa1e5a4fdc3b1115d27e60dc8376840308040fd847893ef01ec05049f5807a04fa4f9cc9f0f5626846538cb713b527c65c0860f170527be00084788e8b31743a28c5e93af2e040dc8b8286a30d444eb49e78c161e7a4b3c45d12ce20722c7c58f13cd27b623f85e10c0a03be495866481d7295c52a80eb01de11f24f5c50108f527a60e688788c2f185c37949e78b2a2322036c06d112927966218c5493c72e040db8b8286e7152c1b9854e93c31f6c3f288c8899f133c3e649df8c46201434349dd99aa0ec466b49db92ee1fe43c3897909d61f642d149d986b211f24ebc34f118d275630d85ff0eea1e5a4e9c59308fd273e45b8457139d274645689cf8fce273633089430cc527061a783a10691109e3ca84270f390e7e1cf854c91f322dc3ef88038c160dde32f83770ccd17ae45c85eb0c22124c4014847916e11643fa865e873b0e741c4469d9166100408c894887e3211c1f888b88ba722e424985d28d3714941da88c4893722ec3d6849a8cb319644e041b7837206dc45c45a78b4e16842d2869c8b4f16742d285a70b421a6c464469d8d3a11fa1d3c3a7075619f20b5c16911f205aa4e5c15d02b625a24e4c50f0f76130a4e3c3fb080615ea2ddc8070b7526c61f689b0938b22e40d982a304cd1e3617380a7058d151e299852f08f515162a285470f290c0e181830108f10c763c6831d1179270e08a88a69383046420089550d0a1a040e883b1068126fe45c848d1086174a4dec52f10bd174e45c860b0ba5126e45d879d0f36181c287847e88831e6c220879480eb22e403a849a93771dbc3b8847a937317fc3cb45e18bc222da4d6c76f135926de1f883ed08b90136018804d017d26d61ff84070af51ebe0a581510d111eb63d687af08fd0c5e18b82fd062222ec4d9c83308550efe1df89b080eb01d424bc497115126c61f8842a935f14d43f087d6815707cc055896c935b18042fb494f8612253a4d5c1a90ed126a60e6876889cf139c45e49a7917a0ffc1ec897582ba056c23c4973835a1da218dc113114d0c6618d831908f125c629a87e70fa521161f683e487e321141f888ba8da314d4368496f917a20c43b9842a92db00cc099882492d7187430f83a5062a045a3a2c2df0e8a22e24b4c205040e11e24acc77b0efa11ea39ec61b0f2d1836306873705b622e2306c73d116d06e60dc860d116d19de6218c45105230a46058c148ba722e439886dc84471a8411188b689471ce425185d30ced030645480c111c602ea08bc401022e0d024abc0730179252e6488ca49247324465045b3990a31842d9491998763132484cc111855240e6088c2491f72fac60048f5800e2f5246ccbc117a922365e08bda8b6f16dc481488996462cda443cb23167921962968b0c90132bdc58647a995ee2c4a25fc4bf15cd179e55a8aca8087010c56245ad956a2b122ccc59912ea313a2ccc59912e630f22ccc59912e2309a2ccc59912de304a2ccc54912da300a2a4c51512462fb228ac00712122f5a003c5990a2a15240038b888b3323d45e145158b3214544b58b4e8b3316644b48b388b3316644ac8b248b3314b44ab8b0e8a5b14b44a58af88a5b12fc48c8ae8897f12fc2d68ad8897f010c2cc8ac683db120c009823d097d010e248852d156d00ae007800d0902010c0f6802a845308ac34c869f045223622dac4850efa21922d5c5d309461d043fd884111191476404851c8acb22242f34563911216aa29fc8890ac911c64448470893b221c2b143b3910e) (q (ReplayFast.packedGroup 6 0x2b66282852495af182c45b4ad598aa16e2567c8bd0f161afa566c04510492b2e4548033017d1d1e18c874692cf22f4353883512cd0c3e353830e958f2104410430f897a20d42fd430d861a0c3c23c4ac581da22ea561c2e9058d12ae148827b0d5102a605484ab1151211e3058846957f151c49a4abd9156034c46f80d48ab7156c4ce48e19156034c470880a92971dac40289ae911f323445d894b197225ec3c38a450fb225e446d8cb3196a223c64f892293cb30fc216ca5f18a21fda145c28b184105ae0b588b281d710b423f40e58042007c52b8a5501d6039445484f7115520f641e8820884730b44f285b883f3108c31641e383f2078c069491597ca24545f34919923216ca140c28118412aee45582ed008e035241bc2311171190e32188369263138426f8782910b221445a44f9916a24c42b340e381c613e445443f187e222c2076c5110fc21e52074c35101d203b41904ab9833611f255bc8b3160e24a455acb11164d27c6456845913e1243e1d28347121e1b6251fc8a9145628fa559c731116d27de2f989f6955f0d040c983488ba322c42e889268a1b22ec28687948d771adc35d847a83cf06a40f38746955b037c07083590be5287e1c78a1e92372cb448d8b0716212aae11883ff11252aa618989a88b432c742d08b1e94f318bc53c45138a2622b2553c08311292a9605180a508f12a8e41a8a4a9543297464b4a9f839e15ba3f8c5c90fe22082482c90504c52a6e1d283408db30e941a44097812e1b62543c02908f92a0e27084df08f523be45c81b311c5033e06688ef019d270e09889c29217183439882628e4322d427046d9916a187e270810589be12f204bc097090a107c45a8885077a0f341e383d114ea136c27084df115611ec08284368bf7217441344378c8e1e5c30d861f0add0416270848509be11ec26d88ab09a222a453a81b7086e238c30085fb0bfa22ec0dc88b70206041454d8391116222b424986d90d9e208c2e288c50ef20bc439082990ade021c0c988b308fa1644549460f8532242c14b41b7836e183c45b48e39172099c4718260949722e452581b50aaf155c45d4a4b91720b6413344979496125a540c7bb000611f2453c835104d110e54088ae8347216c413415180060ab423e4097812e22e445a8885078e0f4c26d84e109be054431781a3116106e62fe81b9096a22da0d1c8ab0d5a20d4413885b1166068c4a488ae8347044c45741519512025c2098419079a0f1c1e988b509c2121426f847b02a2256454f844282a322d426888a91542292c22188b509b622ec455834903b60c841a788a7012622bc5468a8302a2068a453c8a7150d2a8645d88b511722a6c5438443114d2a7e45c86010d5a0d040e886470f2d068e0d188c6953b04541a04a9b820a2a664568a979162171454ac8350a492a4e001847e812f2a2404b4a91916e22ec0da804a8c4318843cb4a8f9066209a544c3a5115d025e45a8885082610641e683d3012d138e26884e3140a29da473c77b151105a6459816d11ce05a2546c8af0286237c0a24a898c7a26e253bc8a9006a0b6405f47258d361eea04bc7250122025c53b47258e4a2a1e09888ae8e4b229c45688b513ae1c945438a8901ee02cc3448155115d1c9645a872495171f9c3eb4a89950e1ebc4574a87831e0512516c8bb08f625645164a858c1a1cc412f4a8389a2138c0264a81807a29fe0c384e894fb136c4554a7b8eda29e642c8826940b134426d8a0511511d9e309876680bf13d402f80cc94ef003c00984430632229a53ac4e10e3d227e53784dd89a6227c23e40a9815213744554a7397a22fbc5f888f7177a2362221c115115d0dde3338377088611fa538c85b0af529be45580db00fa034a1cec38b073929b6419863114d706d445d4213916e06bc1094a6981be038446349ab845e07344d54a67833e11f2532c8ad0a221f842a54a63810a1d8a3f7c8bd07da1fba43fcc9f134225dc3c3845b194e32dc3fc89790fb221fc5224765917a216c3b242df859a0b6416f87790c6e22da51fc0cb092228cc51f4a61916e08244888210922f22e412e891704bd0ad630682f1056a1c9a08ec121023a1a0a4f9c48908fd27661a0834b01e2276249ac5671269276e0db88b69337183c31d879688b7116c4f945d988b6276a2adc55b133516ce2ec855b0b6516fe22d85be8fef156c3fb497d89e225f22dbc7450b6d001e27887450282001c5ed459b8e8a166a2cfc7450b3d26263a28988898313c426042f789e20bda28ac4f10e8a050428a48f5828213c43a288f490cb13c40a088648a93050427887450a923002021c14109e2010a25fc4f1028212fa248c4f102821242065c4f10282032a296c4f1028214b4589497f801625fa4bbc45b12ed0fbe22d83ee92f7116c4bd48db88b6236a3fcc45b0ff1267e2ec899e933b17644ce45b98ab616e22dec55b18b616f252fc5d9190d29762ec8c888c1f06e430788b886e30dc41cd87b294b711e427d8a59839a0a4a529c11902d9294648d85a595e22bea2d0c5a50b4211fa4fec8b10b2612b24a1c61d13f91b8636f89430dc11ad635986b508f5293e1d2811509d124e645580a701a523f64568551127215320a3c13f11fa051a526c8b9045a1a243e4422997ca08a45f34a4b893222c2524c1ef03ea11e2523c8bd10ba15ea27bca5709ee) (ReplayFast.packedGroup 6 0x1f7c31c87d68f23329c6498cb719461fdc4ee4151986a30dc15781510f21284e243847e91ff00b447f48f591ea23ea155cc35055630da4f5c69908fd164e4148c0a8b23164c2c8858f0d2e11fa46ac5ed11a925e64bc87d893330f9c1f488c69237246c4cc488f9236223a0a0c9eb14262b8c0a044f393d6246c279487f923621fa4f1cae31426278a22dc91b08b523ee4f588fa800f2b8c5098b0b000d26464f589908ffb27ac3fe451594262b8c28a48f594262b8c47a486594262b8c43240439426010a25fca1315c612fa065ca1301951cd657187348a5b2b8c509852c92ff2b8c4bf400b95c6002c5778b048f0f246c3c347d992361f625cfc9eb18092bb65718aec95d72b8c5754b3593d6301a256c4ad16692e7645e83e707ea0f8a47fc03910490f6e45e83e311fe0f6a4e9c59113a52cd62b5856d07e22cd25cdc5130a49152657189eb1426145447d8b830a91277648d897b13b92e663f085350f992e5e2008b24972b27ec1d284b897272b8c5098ab1097d221e443851e97231d5c59c4b8f87361f324d9c8bd13652e3611a86ad04c92e2e59c88b69713067c085847c957302340278ab885d70bac1ae4b878c162a725c2c8bd0d5a2b9a5c1c91517a1246e67e840319fd1ebe58b891a829b1ebc0a680b297030fb445e83f11362259422e4b7f8b2e05f44594a5191662c2458a8a5089ef22f412183ff09ed088e5f2822317cd13de45e84f707b12df65508ca68c9b191c326847a96f30b645bc4889917606d425a45b7911216da5bdc8bb036a0fb44114b79806a08525bbc1b506612dd658e8179163d2dce23d86bb0f2d28fe1ff89488923284c2488a3e9427284c0544a8195fa2c445404b7193ee2f725b7c3ed060e1fbc47f83e28c8b18fc322847a96db11e4042829296d722ec3ef879c89ef247c1ef44918922032c27b8a40953b22e4398865c86330c640e78a9c96d314ec280424f826204cc1274b67854e01f414d4b658a3e2c9c59d48a597ca22945f34b63845e11e25b0c23113092d662168c92933b01fc23e44ed91760bfc27649858d1228d414c807d08f925164a289848bb3097c03482668a4722e424a8b588a3f2c2c28f414196160502279cb0b0e8a2c5c2798b2b13122cfc4c785230ffa27dc4c98bdd0ab62fcc4d08c07133a17622dbcb0b0b6d2d7e5858522930f2c2c4c34b5d961613ca28acb0b0a2923d658588f48a932c2c2a44b5b91760fb417f882296b322e441a86dc96af22ec18183210e7d07060e0876896ab0b6445c494f929e0e441c4429785320a5c17881d10d0d02c6058804110492d4e0e7889d01ea0d022fdc6b90bf52d4608c834c969f146408d8a9b115d2d3614e806305252d2e1fd84030f252d2622c88ac8d7b22f435686bc968f22f444086b90af529163bb875e9333305461789990ab626844bb8787148a1f644bc87f9196e329c5508ad5188619dc37e8c20940f2cac48d8929140d2d163bb86d0968722c4468856c967b22ac02380c2939b22dc31685e108ae27321b1c36106c611f22aecad10aba2b4a34fcbe50d3e2f9a540cb2915e220223f4c363150103ae1b980eb0a9d0e561ca87e896731cc431b8778966f1544495854e966b0ccc289c5131161170e2e185cd11912a061b08a80966322ec25a8391165f03ec411485f8efa217a596c11b0b69068e44081a2964b046454d4b238a321402590c3af14b92c6e45e89010af50e6e1cd88bb16331f844564b13810e0b9c1494b0f9166213c586c5950b152c2e5a485d5168d0bde17b8b0395822b224f5cbfd17f608d611a86b1117125764ac89ea85a322ec288860b0593130c4ae8794858f0b1c16882c9118d2be60b7819104c92bde0cf819904c92b7e398860d1216065c12f4aa3915a17145324a5f916e0e440d5820a94bb0ff436247158ace1c52006caa50019289e4648595107615aa49fc7d5127e1f2a269c8ab05ce134a4cfc4b3075e073c48e8342933b306465b8c2d194e310c56a8aa0930b109423f4981987e310437e8c211205240611a86ad11711fde65988da82ab1ab43fb414d829a055434447f7906210aa3a2c98513022c7458f8b151612240458345bd917620cc3ca45b3916220cc34d44d989aa136425e4481915a1204412847b006e289a26ec8ab09f60b9c26e45af8b7a16ba2cdc5bd1339147e28f859a85ef0bdc56f45af94ba267a2ccca5d193113c63fb8c3b18a505062d98745028213c42cc459f8b3e1d142d78bce94a7167c5e549f78b3e2f223fbc7f714bd16e662b85b88bab22b42ea88b08e8f00543a349db85661e24327899b13b61e5a010c02113ed293e45480dd154a02fa332c6ad0cc9292e1f88a4a837318040dc4a03926a22d24f9c3f11545101642e88b3080a294a4a1c635128527560988a4e938718fc50149738c7e27524b6c391073622b429a87d2903f22f4418876d103d20be0fb896c86030c040e6897283db0ff4417400d801a07b2255c2b3095526ae0f883131355229634c88a50d3e27ca473c6c111cd0c26184822f035a23523adc31513851b8637088b8828f051c45744a9895222ca004c75b001127364e688b695eb14142978500935b1aac4d645e792fa179a4abc95711512ba6455807b01a50e66329865108f50e5e1cc8397118d2b9e41a845c95cb217422e4ae186260c5423c46659102229a22ac4550cc9)))) (q (q (ReplayFast.packedGroup 6 0x14d445885c511760b243f088430a22255444e84c311661ee42b480ea98eb22ac02383ab113a24dc1fd8325133e0e2409c84d10152314445442c991761f844218511059131ce0c386d298e3277450a88da8b4715b42a783730b45285664f87ab14291b8e50f83388bd717ac30886e298c324c463040ab826602aa637c8b7043218dc34980ee98db03d407f8a8c81df03bc45b4c6b823613a2634c3510db1319e2e28a028aab15542954c65915629a4463818511c1318e459818718ad237655888dc96a70fec5a94c6189c2137c54180c507321e5a58fc8ab008e061c58f4c5998b222da62fc5d70acd317608786d898b7043c0a781468ab315642a6494b9106252a62cc2190c6e1a4c333494b8c96252a175c3f905d5315e45983fd0232059262ac3fd16a12ad657d8ab50a3d23762f388dd0ec52fee455813d17f5314e3988643057d3146455819517f5004e1fd8012832b05bc0ca8218921b043c1aa890c963f22ac1768b1e8fb330842c98677085a16e43ec494f8356253c055c13108f1011602280aa989f011c1748693043131362e2893298931e144a14c4788ba25942154ae99156036c5744b279156029c4558187010e0b9c44f49339266159a50ecb271439261e4218509130e2912186c30d11751dc6065849114821dc45154c0593ee3012622c47108d9247e25d891e988322f44408b84987b2fcc4c84c39917a0bfc1fd871090cb22c44328c38987723dc5de4c39925216da56bcad70cbd30ce0fd81c88cdb22dc31b866d0ccd1a565e888f71755164634a8590986307cc5cd4ab795f62ada291c7430a45160e2c9842c8a53160c2944c2b80fa0352613c62f034530961f8883507b501ae0ae849700d5308e0e88623162519760e886e905390ede1db83770cb92b0e0538ac2983f294c5ee4c1d82ba01aa60dc4df113530662848794979722cc1ff815b1795304e4e9856c9823056c3134bb982ba189a051c8ab01462ee2607c9d30ae1168e214861089d713ac2d14c09956e147a603c0cb0b5930165ee8c0397e62b72281c7770a06145c5b44c019282191434f88d90b4216da491cc8d12452ffe5dd888c97fb1db40d14bd78e9e2ce25dcc08301a92d7e4d68a8296bb30bc6214b41807a0c8259ac1d110f12bb60438abc911b223447b894090c305742fa45bb90c216ea54ec0db01be03745eb492d8e622a74371c92d0dc517d645981870be9261e2b985708fd332bc3f48cb08633217451440138026003c18c400d80260054006459f930e167a4c4cb5d0b3d1e1e5ae89888b071e1c2c144eb8f0e13aa4c8cb3513212bae59a8c1a95bb2cd460c42f785ee2bb250ecb4116bd1d8e56e8aea893322c444a87630932287445c495392a622ca307c4b111590a5e3078296976b20145da4a3f977222e239ec6a50e79276e51f88b282ab055445e49d58562276a010c01f0041266e15882b313350efe18e83be830317540c04771898a22d23afc7710ebd00ae052802a9387275445746b38d66270a4dec7710a3226f2180c22f0601041e28981068b27164c25b4b89811e2e2219bc33711752ece4558a691766231a5fdc5f309e917a62f485e297f3220c32587ca95032ccc28f416d82ca01840b64887964e221a0efc1df15012fde45d87df0c161e525f8c74f13bd1cd639a87a897df21ec5f6c7310c821c9a3eccaa11926329c6518cb719661fe43ec4b9f8ed622ea3e8c8ab14de227c061847d010600e423c453d8a7a257a322cbf1173d14f63ef853b0a7a19143e84beb831e159a52dc5f31579254e1fd824311562c4c0e682e7010e28fc0ad815d015a254c52d4be9917a12f45ed445b9542116a5f1c31d05fe2f6a5ebc0e111760bfc4cc86f683bf2f5c59341d783be075c4634bcf88121b9a4a6c993185a2f3a3ecc3ef0b7e1e1c4a685830fb214a23eac2ed0fa91cae395874d0e4d2f861f883ed0db92f6e45e887d0d7d289e51388b089ff13fc4554bd792522c225d6c0cf11552c7e5d688aa963b2c7458f8aef82f22bba5eac187019929ce4d3815d01ad033e0438187019d247e441864b12bd11b6024846c866f0cdc48f833093d72f945f3869f13d524565cf891514e52f4e5ec8940960b2c1445547d191361f425e7cc430ab62b54550887e967f2cfc5af4a5987f611e42f68a5895b72b6c575495f8f9e257c3e54b6d89f62db2109c21b04252f360a889188fab092c3ea47478bda1d1c23c494197de2e7a27fc18709fd0afe17882bf0ef1079610d81e48fab020c14947d18fa225043ea4bcb822625225e4c73515f92f0e39a880896d725343ec422797ca089c5f34b3b8c162daa28fcb3b0a3d2d3614e8b4d14cd2f060438952839307243b44bbf837a231a5dcc60b10620eda4c0c2491551164e60b8c291302164c61f475f8a321d7a5dbc07d157920be02080a5105d2ed63bf887d151714d45454bb3830a13d2238c47108c9235646a8478976320d451b4baf80022a0a015c03300552eb604380ce90831d3c32587789077210441d88c89757236447d4ba98bfa18825d3c6090f3d2e9643d86bc9747033c4554b6f917a08e45b74ba1963a2dfc58f46158c2a28625cdc243059e1e32545c63915152c2e411833707e22e6a476c8ed11612c1653480c291db210c476473d8c021cf23c8c9a115421e42577cb7f08f92b8e157847d055b30d41568c368fef) (q (ReplayFast.packedGroup 6 0x13aa286c31d05fe2fda16dc8b90d5e26fa169c2d305b5139630e89b889030c4454d43f995a22b4c4578a1110590fd608580f502cd0436459810d12910f9e53888bc8757027c07b8a8c873b22f443d86b911410e3e48082f38546238a174c68911c50a76178867c81e303c407e8166844b0c0c43c40e791560c841a8803d030a039c27a42218e4e087e3238a82843b327c64a8ca3111e32e463841fd8e6620f20cecc9f192a328c65c897b09d625e446d8a15124632d2009c01303d622c40ff88b71106195439881fd0b8a14340ce85fd0ce5086e41a8c26842f150c2a0865e832b065445d41fd80261aac44188b10b8a067626d838f09b622ac02384df0152151c5418199090a06720e4c3fb039e1f540fe41c5916e1fd456b419d810607f2075c3fd0e21004e00988b101d60c7416840eb802622f4458888301d61ab40aa419b864207141a5414b8a8e3132075c70b0152004c45885c501d6220c5c284db080622ac486888b05da17cc29a8c50829312f454540c793c2193c40287d6807f22cc08c84e480271c2c05485350292004c45885c509b622ac02388bf01d60c1c441803f0756066c0a480131162171426d88ab008e220c3f3839d03323144063814b165d066e45b8391041e0e2410d821d0442106420983b90ace13445988823031e17cc23e88e1053a0d420a5c4df0e62011c1d582830432086c37a85fd1506120424285ec8293004c09981310bd9004e0548013116e00fc0758391041e088410d83ab060e14d410f88b10b8a136c4558047117e220c0a48013116e00fc0758391041e0c1c29a821f1162171426d88bf126a063c0e4821d0442086c1c888ab008e0c1c1d582f3042e1da4055819b166226640a5819d027d05261c484190826159c268818f02921d7c11285f30ed2085c6284149843a22ac02383e713323194534829d0bbe0ba40a58149066d0a7602d811d09dd0896455882f008e0eac3af84b5033620ac23c419d81ea027c19b419b915617cc23e807711c1004e05488b10b8a004c26d88ab008e22fc0758883007e0eac1ce819b073a22c42e284db01d60c1c01f85370391066e29a819918a2067406f80e1018e0bac59781c30432066c112829d07f226620cec8ab008e0c1c1d5819918a2037c07080c70ebe17cc17581c30432066c0ce829d10460fd41fc8a1e965f22ac02383ab17f51d7e174833501ee052604f8148839322ac02381c90ebd0e7626d838f85da22aa1c6cb2f06650bae3518bd685d303fc07a8148858f18bc591401389b622ac02388830a6a0ba405388b10b8a314400984db115603ac29a82e9116217141838047007e0e343af40138332031c12180eb060e107c1d58389072222dc1c7839d1156037c05382e9008e00fc56180b7161e0bac1638013176a2e72505ca0b0d0531662858c0e98a322ac0238beb09e922fe29a872109be226c1d580eb060e1f8445885110b8a0dcc421869b10be11fc304879f0f5a22fa619c18f18d52d4e09680aa961f029441248d58fea22da075c53501d5004e455804707560bb444e8b530026235455680a281d703ac45d88b10b8a23b42468721113522fe45888430d360dcc3dd889c81d722ec3f088bb1162210c2888441117e171434d80ea871b0904619421f871a087c1074abb831a0d7237ac04705da31622e6c5cd0de92ace24688ec91471714288854e9007151c1b9450d8caa07ac559877886ef22dc305883115ae0ddc22989590a191be640188b68ab31be42ac4847916e1d0c42388b6832b210c0ca485f9162142c2a784290ad91df62858c128a33146457a40ed81d61e6a01fc1b701da22f401f865503fe07ac45b86ad0e621de4339c67301dd00fe076803f063a1af645882d1917a220435e419591761fd4168403f81da22f4587803f12aa1ab44588155917a20d4623403f8a6a03b445e88b3161e136c01f877f114500fe1d588ab05da011c0ca80ed161e06dc0e784d1115200fc0e788bd10621df40aa877b150500fe45d89370be631bc01f807d01522aea3bec85f0efa2d2c5a74b5f91761fd4283877d0e5d2c3e076887d11792b9657288bc95cf046436c482d829e11f237ac7411059156637a861108ae1562437cae7117920b6437882d104127e6178877889ff043c2f9419997d60332076c53511621c2c2e280ed163e220c49940ed910622c42e280ed025207ac45b870b0756195427f84db1156011c176875f060e06dc39880ef0b5622ac17688b30b8a159c054818f0bae17745fd8ba309d20664044811b113a2c3c3a5475f915624d4055818f01062e8a27fc8b70e6222c42e281b71176210c28887f505a228c43ca89f9063a304c4aa88b281db14d41d58c611156011c17684ff0ebe065407688b111560bb402388850b8a0eac2688567015222a40c78ba3010602ac5fd475f836e049c0d58c6e89ff22ec29a8c6111560bb402380ed1242221445885c5075613442b380a91152063c27f8c5111662d4c3af8b5e98c314d4076894f910a19b64588c4c85931f6c3eb403f88fa177c01f821881db22c40db82c9063a0c1c45d884301d90b2645881b709b622ac17682c918ea19b445582ed008e14d42e28935031e253c04180cd0151253e09981b7075602ac4a7812718dd19b60db83ab07120e5448388b70e621c2c3368b1f116612ac6304c6f916e1cc463742c98756) (ReplayFast.packedGroup 6 0x275c03088bb12420ccc0d681b70672107c26f888518ea00cc45b88e9115e0f441e38413083218dc3ac82bf0ef203bc5088669001a025c3cb84790a8e010463780df01d103ce08580fd01e6319419c421591760db463b80aa83bb077445d80dd01c22e243714181836e06e4471406198f222a4030892311622dfc41988c480c3025c45a88ad00c214bc2998033116e1fd44578c79115231d41e383d3124222144588833001a06044748215030e22cc26f8a8317fa28b42ff826911cd08565478833115e02a454180c30bfe239c06e879f03a21e8c10a42698f3e07441ab8878842b0d8c43c41818a5e010423c8bae81830004020843480c331e44548033116e22b43fa854b006e31d445a88851266280c054818f0182036c05f892300c223fc06940c19406063c20f88b5110a137c0548933006622dc45687f50a96114c4578c79115231d41e883c707a6104c20c8921012e08540c788ad0fea152c22988a9006e153c0c088af0c7a239c0e880c10216139443c4181831e137c4578a8312ba046c0c0811b115e16044a44181916626f42d88b4f0db20cf4085847d007a060210ac8b110662a3c006840502fe15fc5fe8af512ba28b400083a5146a24dc36d40c191ce074431e80011152085443c8aad018202fc08f860d05aa0ad41ac87790e9e1f4210ac63d09c906060ab813e821322ec4548479005a00e45278bb7067100e6016803906da0dac587403398f222a445683d3116a0424407800d020e00cc4918097030105fe459808702d5041e24b89d70a4900ce1e98c7911520424006880f05b222b41e883bd116a106449088b10b8a23145bf8597012e22cc301817902fe05d40c1826900661da40c88106806722a416c8aa508f200cc55c8aca830722a40d481af154a11f42f98a768067180c45482d9154a11e4565803301c217cc1c981af042906064d5847918fd04261de809f111231d44428a8f1161041e271847c813f22d438588b509a222b41e983bd07a2155c32380fb120a027c4588a8905e611f42f98097154a041c08481830826003445784790156010401680c1023a0602179c5bd05e5241644283bd07a231d432380fb11d231ec047806100fe019c1318905116e22bc0548abd0c820ad263dc8b50e162c8e039892291ff0bc416f48d5915201cc45a8c7507a20ef416f82a704c516f60db81af036623542de416f801a11e447f868908fa05bc47140fb916a29f204fc8b514fa0f1c490809f01f622b445883d301f222d445786d918ea0ef40b481a30a3220cc591836d06ca0eaa591c823036e2fda569c8bb036a2cc236dc5f318d5191e2ab8c7911522c8c63d8a95116a31d420f888509b622ac32382b3115a1b5c36d82210f2e19a456980ef18ff20bc4574c7d892e2a5654a88b098f722d44eb88ac886b22d463a84db11560acc21a8ad298f3134445a4b23915a0f1c1e988b509b6137c54188ab0a8e140408d88b10b8a1994501857f031e31e22d8c50102362c8c5a788af03261b622abc8ad116a2214000855709be151c2b389d68aaf221445a83d3078e31d42ab8ac9031e000426d8a830b6222ac2808827023615fc63cc8b3010e0592638cb2f11612b2641a88b08aaf31ec56481ad0aad2b264578001115a0f441de83c707a622d426880a909b6137c54188a91156151c28088e3023631c4280811b115631d41e883c707a622d420f8921110a0b7c63c82f10e9e006c07c8ac9164605a2638c25f092e275c501886918e131ee45688b513ae22bc456800118ea0f1c1e988b5110a209c26d84df150622ac2a385011406046c2bf894898f322ac16c88b70c1a0b7c3ac82f105462b442f98b4f04ea2af246ac8d5117531de0d6833298eb22bc45a88ad0d821b0c2a3881310360f1c1e9888511621c842e28c4d0e3e280c455850515ea231408d8c718ae625221c7c6ad117206cc1c74c6b91562a946354c6f940602a40c780c298d711e402080c298cb0d945464ad387a20f1c45a8ad318c310dc5414c518232061c0b84c2b809219f25fbc4e109be2f525ebc5110b792f56317847b0e3e17da0b7c16f0add2ede16a835080ef01ec0b2406d80ee01b25cec83312b2209a53dc07d010629ea59dc8ab01b630aa597c5c511e12c5e45a84e109be256426d88ab0d5a0f441e38485012e2a0c0478601086d2b4e1e9800d054e29ea006c0830019012e2ec804a94f7025c23c417b906629ea0b9c02102e605ec4634a7b8d7229ea568c8ab1166021c0c3810d113d2b261e883c7124226040e6837506820d2c07a8b4c81d703ac45e4ac396fe00824b1c9630f9929c645b86371399241645c890504c1294657d8a51162e281a508c01f003201f4344829893bb1d3c32586230cf90ea64fd83a917f126fe0a788ae845f08bc4dcc1cd0add248e153807d01b60282470c4950e861b9a45fc1b504d12286200829e90af2cec45d45c3823622ac3af85f308fa2af401e80890186063c2b38589109a215c2e188ac8a5b043c54680ff068d077e248897d15922b6c57e852d03be22c2189c1cd06262e5a447ccb709d71fe4275483d917a2204356842a905b0b34561482b8fc21f32370c49700de1b8231dc63b0e79115634884548ebf22ac06d8bb68deb22ac0408bd48d2b0c74183881c816311e44b480b08ce722ac5208a330085193e5dd869489d725ec4ee8979110a))) (q (ReplayFast.packedGroup 6 0xbe0178061800206ac0938a8311762d3c2da4039874a04c408a86d9151a076c0ea8121118d00be23c86031301003645683d1077a22d4490800d116e03a440884e109a2137c454895905b200bc45d8ad309c61a2445f402f892e275c083851311e22222006c02f07a622d4268800d115100ce3178959139e21e2017c02f116222d404b88ad0ea601842e280330a26027c40888c516fe248a019c3d30eb500be63a88ad077a22d420f89210072125c4eb80c10e162044474810711e222c42898505111200cc0178b3915060424000813c80c301cc385403998ea22b41e883c7116a107c4908033005e1cc459c874f0e2603cc1d28a1109a222a426f84db0152138440888170c5e256445d8a35126e06442f9800309c600f455e84f5011602240c785890842163420689ed150610241da84390dcd00be45a8039005e187a01cc8ad00c203242898033115a0f441de83c7116a248445d80391112085420588e901ea2ebc45a40f588f201043a784d1142222a44eb8aa5021205bc06181b30be603fc1b2833901ea051c07e84f481ff22d44eb810901fd04f610a88bb08f22a9402084f5016a20941b58375066606cc07f4109881622d40c787150e0e1c4c5418439042d0326289803318ea22b41e883bd078e22d420f84130832248427084d10152136c26f88a9019222ec01c8889042a2044205862f1506190c00084390ef20e9423c804118e60604459813d031e042424b89d7140622c425885410a86234433141099176242c56f8109032202340318abc832311f41908c5c819322b4030403398ea22b445a841f05e2032459c88b900661e2c06440338066141c01c40c9916a31d444284d11152137c26d80a9115a0f441de83c7082610644908a830c86314c00082bf08f202ac4178041032220443bd8785087222ec1d28c731166060409e818f0192083409b810f049a06841a88a1a849b22e445a890b11de125c4eb8073020e159c23e85410a86000c0168663128a1a8402e420d8db20b841a84191916a31d426f8c5301e622e209ec4d11152136c0548683027a030c0708a050be6036c4ec819111dd0606126820d030a2c12079c033115a018401cc033115a00e428288b0807331d445a84d111520ef4019851307a20f1c1318181054e107c45a83bd07a231d407488b7175e11e449080330a26085401c84d1115203cc5414039916a134445480a518ea22d426888a90066144c1e883bd078e2484008825b06660cd40b78365007231b454181b90d1210da0c0c181086d098e45a8a8284b731d41e883c7116a06dc63088bb008231d445a80e9116e0f1c209841912420a840a68a83036e266c2fb81d110f2219c08ec18506a1030607488b70066144c63a88ad07a20ef41e388b5083e248424b870b00de01cc4588b2f012e141408e80a915060004457821501e603040b7c09707a20ef41e383d312420ccc19a836b06ca31b40b740f3915e03cc30d836b13360cca08ec25b150606e421b40ff954a11e40208bfa81e70bac0548a830002186c23c899b00760ccc19a88e306ca31b453340e98066144c45683bd1112018628888b0806722b445a8535116a22b401788ab129d00be45780a9074a00cc45b863712420ef404f8c79115200bc03788b5116222b424b8b2f042a275c43488e9020e22ec0398097078e104c20c80ff01e601841de809f116a31e4454802f116222b424b8b2f00de006c45d8073012e03a40208479035a2262074c033116e31d431b8921077a027c63c88a9005e01bc45a88b1115a125c5978215020e22ec4eb83d1083203a409e8a83030a04740e8861d0a5904763cb899b030206ec19981a103b6287a030cc6d066a0ce40dd8257035a0e541c5862b082211e4534804101d2018207fc921078e0ef41e888ad18ea31e4454802f116a275c4588c7d05e6027c0378497165e0854039809708fa00f40748a83000211e401c8333018306dc12b843680c3022c4598a830ece274a017c033116e31e44548c75115a0f441e383d3116a107c49088af13ae018445d88b111d202a4017836b06ca18dc06086650e620bac00682bf14222b4404b885b126e0c044c2803908f1030601988b70c6e22d41de88ad013e31e445489d700c222ec017838b06ca0db4054888518ea23a445783d108261064490811d077a0f44456802f06ca22c445a8c7911520bcc01988b70c6e0e541b684df015223a41e989d700c222ec45781ad064a03040db88b509be31d445683c7124222140c788df0ace03a42a38bf7166a266a060c263007a010406085471506153c242850108f2046c03680ff1519098e1b2836d01520ef44578c7507a2104c20c888517f61a0c15a814d04c5047619a88e304be076c16a82b5176600f40a6868901ea2a3207fc9bf08f9030663a80c1133503a645a852f0a0230cc501404d806e02fa017c033116e0f441de80e91216183445a88ad013e31e445489d700c222ec4908333035a06cc19c80a9115e31d41e38413083200bc01988b707a20ef407487070e62183445a83d3115a027c63c88a913ae018445d8921066606b40d98339015222bc29785011406046c0c7804d090a00f4020847900da0c82026c14701fe013446a847c805f2a0c4cd81d10182186c21a83a5069e0d540178133023a02ca07ec0ff0be503a645a83d3077a22b404f8c791152) (q (ReplayFast.packedGroup 6 0x151c0de409d949a1ab435f870b063a0b5204cc721117620cc4ac842b0e3502160f98027057a0b1445788ab010e2af444088b10e42272c15b82c1090a027438f80850a221c2c45d82d502ca2ed445b4085804e22044588721090a1c7c04e82bd058a22bc4558087157a171414989cb03e622dc0428027110222c439084850e3e027415e82c5115e22ac0438abd1396026410b81550e16222c0b285f28133009c44088b10e42121438f8095013a026445788ab13960adc16088b90532007c01181bb136e2e04203819083770594623883317ee06dc0dd825b0665021645d808510662cbc23d845d188e2314245840701762e5c454887704c50b562f9826902aa311c1f88a3884d310044454263838e17ca12dc36718d90596011801f08020642013c8af056e0b041628027022604c40b2826303e622dc013825a84c722ec18581010a26040c456829304c6131c0ed829884c722bc4548269074a098a14cc2690e150a4e0c38a7c84d3293451c83f1020d098e2218a7c84b7121445780851505059626d88ab010e061c45881131102085c0b881650b2e0c5408085130ada09362e288ac810b25ac4734027910207cc45b8207040a07fc45782bd05820b1432a89690906021444a849709b622ac55e86f5030e019402480270e16298c26588b9112e22c445d88350dc2085c2708717049a29e437486eb074e2e1434a825a849b2db426e829903a21224382824c84b70c840f6424d8c5a1a1210bc40307fe2e1210ac92d117108364da8c2282c30c840b08723038e04442f941df9116314449b899c813704bc012809a83b722ac04384d283a71dcc4d941bd87520d720d8cbff116d066e0cd88b88353311c45e405b80ce016c0b3408f811e018c0b341a5836e097a0d0c8bb092e01cc1908b0a833706a412f4197916220cc4358509032715cc462418181b6255a0b7caf715f20d1a0b5c8b9059a01bc12f4147811e018c0b8413d836e099204bc77f012d00a60a2802909d104de402893117f104861908878823b258c3e74109839a069207fc773173103f645e88810d722b944b08a4681eb20cc40e40f3906220f2074c8b10a2217142d940c980de3072060c49711e102ee2be88c4814714d450040a19052310a04fcab31161025e43d88050c9624fa044c3f110660f6a036c18f09f101a664f8599194e0872029c8ab01c20b84069400d916a003453e403b833611f2006c00d115d00be3008a82805b077c28f400d98ea22b41e883c707a622d420f841308322484442800d11721344454802f116e2ce431b8b9105d602a426f82f115a21d7c034802d0076137c2708c27159100ee1d281c7011224dc0c885f3007a2af40518a7b01560e0c01d402d910a248420f841908260f4c1e383d1115a31d400688b9005e01a445a88b701520bac5c884d111522ce4178875f012e2b4426f84e1052629ec0168c4900a62a0a016c0410ade2a6c43c810f033e076c5568b4d0fa200b40c2813700da0172044c8b9116e1cc445d88310fea2e1c51f837680db074c5df4069916a22dc05482eb172213444548b3905e21d7c568874d09be138431b873100022a0c2a38b5f13720734149808700a62a6c43c888b0322039c0878aad007a06f427a85c3026e1a3c01b805c80a718bc28c88b080670bc43a78298805f014c01788b5001a22e449083d1078e104c20c84e10152136c26f8069011200cc0298497110a107c45a800d1172248426880a91152022406d84ef09be136c270802f105e31d41e883c707a6104c20c807d0ebe01b405082f105c2121458b811f044222ec3678bd5022a31a2019c56f10ba125c26888a901b613bc03e875f01420b8408f80330cca22c2044c06900a6248445683d1078e0f4c04b88b50152125c26888a9105e022424b882f00d9022655384790c060222036c0a9154e073423c4069916a014c24b802f001a22e449088ad09a222a441783d1077a0f1c1e988b3183a01a423c8001150601b445a88ad09a22a0c242809f115222cc60e8603105e11e42898187116a136c05488bb072206ac41187691662064c2f984ef0baa22c42b68ac308fa01de01e80c280db018404f40699166061c1e383d3012e044c03b4053801a22e445680c1115a22d463888b5001a22e445683bd00d222d400688b9115a1344454882f07a20f4c02988b10b8a20d429285130eb611e4552806c80d312d42898a9680a706dc45a800d124222b426888a9105e00bc63a83d1077a0f1c2098419012e11e42418053017613444548068817722c42e287210a4a14145ea4053916a134445488bb0362064401a882f08f206dc1c8805300d327cc4584053807a22a406e8aa511761b743068a4f0176014c2ea852511d2144c55e880b06720b8408e402f916a003445c8921115a1344454882f18ea0ef41e3802f092e01a404b80c9005e125c00688b9115a0302064c479090622c459785c500e21c8441a88bb084a144c28284b5036e065c36f8bd50e0a1c0454981908183000445a88b10b8a2a0c2828a9480c322ec0d584b4807326843ec402f801a22e456483d307a231d449088ad116a02a455384d1115220bc1e384130832018445a84df09b602a427088a9105e036c036808f00c613bc55e816b0342309c01c802f08f1018604b84790c0626040008a830356018445d809f965a2522044c0610ed1) (ReplayFast.packedGroup 6 0x2caa284c89b1055141e5e888f717a5140645e82311479102e3ff876083cb157420541af8d1206bc0f244a9917a0fec09741638806046c0b184a889f3046402484d30da6257a27bc32d0d0d13d645e83fd025d1396303847e89bb0c741b48b8e89a701244fd84e889971e7449d879883c3078445e43478c960d1a263cb75124a1682260c8ad0a8e1fd428889f0823b1f9c08e44bf87da110225ac3910e9108460188210894f0fc41f6812a89170fb411883ff07c9118645c822d13890c6e317831a88bf2b64458445b8aa6155222ac3f1141103ee0c380fa88a31fd4261435f9162171404f435b955a0d6c1af8a68889f22e41f68a388073152401c444d9166044c4ed444b91720fc44198a6b122d11260888348888f14d40f4431997b2250418c8be68297052c45a4445994e268c44743638d5a207a0fdc8af026601040fd434b88fa222c0e388bb069620c43b9836310ad11061fd8628885f22bc0e680d6817322dc32088b70e6220cc35688b7108e02a4227860b0a221dcc3cf88f915ae03bc22280b9085e11fc2498bce8173182c41985110ee61e7c3568441092e22a422580b9088e11243728bee8173232c05c444b9066113430585110ee61e7c22286ad0882124c23f87b70896232441987730a22182c3cf84450b9e11fa227c77310ea209c22889af116911362d5844f0e39110622586e70ae21134224867082f305e42b6443988a6071221bc8bd0eda26ca0bbc78102ed0476320811c816f129c37d86f2816b02dc05a8916886b22d429a85db18cd047629a88830239108645a866c881702f450983f8881322c45788ab6880f11ec30d8b7287a3226c4d741e18ee60f420ecc8b1106a12542b5411f823e07640f088c6880b1d3c3518bec87c313d45378a8687b30fec1188a3487a722ac04184d287a320cc09543c791361fda1dac3f107da2b921d4c7ff100e163a1d3c2fd074a24dc455888b032217cc03b4397936e071c3f1439387e2204c1f143258fea0c921c5c8b70e622b5a1bbc239083e02221b5c2fd14490d9e45d85110fc211021b2c8bd07da0bfc075434f873604743eb8391173d01960328228868f1dfc19ec8050f950c965eb88ba863721642bd43199282300434c8be4862b27ec33e430b917a1dcc46b42f3915a151c2a542e58236276a16ac87d097a028a163c4bd09990b1620e82e506b90b0e006889285830bdc15bcab109810a7e454803708bd0a66454803708c109ee2ac88ac829321f40a442638bd622e212dc27b058d02c605580b0805b12fc016423f90be22b2112cc131161085e35c83188183275c06041fb98e622ba0fac76f09c907be22a88b683d3313445a41df977222f20ddcc111179067e29188b882ef1a945d4412f917a0f841ec412b917a1e4c4ad842a819308fc06441258ff61732066c9331169023600e801907f10196011801f07f100ce28681ec804f22d432a8065058600cc27b88bb011a22dc0fa82c103de269c013831d11062e6445640338066026645a887b115a14d4336408587e220d429888b9123a2dda019c8b5058a0af445788ab030e021c0668049013a021404688b703d207bc0fa8065004e0b0432a812f11761004095807f024a00cc0138097812e22b2019c1190642026418e82690e4621e423e89fb02760eb40e8817701f205e4458867d063600cc23c81bf112a0e5c24b85310c1d026645788ab010e22ec04e812b00fe0214190811910f625b40b08b9501321c8c23e830305fe03e40bc88b1112a0b4424b88b9036a298c19888a907e2171c2b5412f90f604ba04cc1c70686067c14f408d804e1954046887b116a06ec32a88af004e019447488ab058a021415e809d011a22d404c88ac837722ec097c0ff115904ae455808718a1026643d8087012e14d4051846b063a27ec20081de811b019401382c30582195445e83ff07b222d418e8883014622b2032c2bd058a0194457820d11d1019601382bd05820b1432a806503f604ac0f7812f116e02340138065025604bc15e82c1058a195410b81bb115e000400a8099116a12ec26a421780ca07bc45b8027115e04ac09780d710f611ac456408d915e22f41ff88b5011a136a106cbc11155077645d8c8f08b5023644180d71156021404e8087030e2c4c066829f009202344ee89e9064222ec29e84de837721ec45780d702ab24fc45640999156021404e80870131035e4fd880508021b1204ecaed115502663bf8773117610044508225011a0c82032c027115e0af415b82c305820b1432a88b1116a026404e88e91156021c55e8155115e026445a865500aa035c03281618a6a22b2032c065116a220c26888a9115a03fc04b87211176137c0b084bd172905560dd88b502ba055430f41bd8f162a0a0ddc479090a056c0aa81658f122a0a0aac8ad116a0b4445c8883014622dc38d8a6d0855027645782c5010a23a204cca731179009e45a8207040a0b0c1608099115e04640134099917a0c444d34027915e0b1401384db010b22ac0c381da804f22b426d80271162272c44088af057a0adc16082c51156021c55e808512d2120c02a8099013a22ac15e82c5115e021c55e81f3004e22c4385808512d2015424189cb116e0adc16182c105fa220439081650e3618bc4d980df0c5e0b443e488b9010e22041498c470eca26d41068b810c62059c4cd80f903ba))))) (q (q (q (ReplayFast.packedGroup 6 0x319c45a44078c9a101a042c08511750e563c0839483470e440d141ef83de22da0d3c22d034d03ce07988bc889720d42254213842622da25fc231097d06060c088a88c4320fc3f84325864a22ea1b1c363117903d607a88bc83a7074c45e453b8a7622f22a8c67111690f7e45e83ff02ba092c1ef41c387be22f20d7c1c3035d05de31f81768a33134451585190a8722b42234519966612444be82f711ba150c4c48b3f0a32154230ec5110f5a182c421879e8c2b107c6184519958222ac5208a331725127e59982c111662c1c24f87711312237428c460f8c1e22b20e9c87d03a5183e30788b4819f0b9c067460f8ce20b0452080cb11ba150c30782c11482032c46e8b010b41183e2cf85528043023c01045a7967e26222cec7e70b39146628c8b3e8b3b21ec32087cc82cb2b3c0b2455d819625f22a8cb0115fa1eba286c87d0ee61b42263c119133d0a464598b0712521432046cba1011a1574263425b852214bc282825a8a87002c58087448a7721f43bf83e68a332c0458a8a06893f2c1c459800b13061d144948af315fd11363c187ca884f0e643eb442387f60e9a1f2c64f116d0f565e883c197b2190a0eecc8f132a156c21181dc87472cdc45643958c921882172c9cb14410ace32b865b0ef109e645888ad0b8a142c2b684290aa109c645c82d914da097c0db81b51589095e12886190ef1035606a8a7c843f1a2c002421b8d6a229a0c6c18d1171035606a887d02ab192c3bf880502a9035606a870a834722dc1ca8b490f1d063615188ee830b010427440d581aa07d20bfc185031a287a086c8b70cc619840db8a8481ab22c445688af105e086c45c84df09c218bc26d888105b208c4006817f021a02a428c8a8314ea00040d18b9d07e2292c53688bb138a22240378257060e0e4423c838d012a0ba42f983e5007a09c413c80d4843705fc458883504360e8c43e8a36843705fc45884e1043505fe0bf88ae834f0b342a1417f8d3a22cc04b817f021a138426f862f116219941eb83c307aa134445484db110202a4402864b09761f5c10f83951172021c0d38b19117606b4471838d0d1217cc0dc421f812e22cc26888a912ea20bc0fac8b7176a22b20dcc03d101905fe0ae815b07ae0f0c1ea84d11152138426f862f09b60acc00086c1093e25d2086c70b05ca2a0c086853b012e136c054821f037205fc45b41b990b622cc40c896503ea109a0bfc85910b6100c1e0881910b622cc45581b902fe003445580270bda1a5445741b990b6216420181b8878322e411881b995a222ba086c09705ca136c4558819102a0bc41738a8317ee08840868231078222e40dc86cf0a262a62086c4db11560b9c17282ed102a206410f82f104422a0c30e853b1162216c459880f12ca214c42484030152043442d817f889a22ba086c10d01922a9c45c84970c2a1ccc457817f0b3a22c42d3860e8b3b1a1c400859d04a1043626d88ab05ce205440c82e5043e0ad454180010a76025c42d88b3080602a423c88af030e0434635882f0d2a281445b844f0d2d16762e0859d0ad51a5e0fa88ba8a77216c459815d02b60f5c1e183d5012e0b9426d881912ca2a0c0008975115e127e54180011156021c054818718d608344178053140a037c17382ef116e087c30e869503ea266c45c82e911c622ec1c682a5143d109e4a188bb084e22e2172c0a909b622ac456853b09a2127c34b83d71162259442d8af505ca22ba34bc819101e22bc325885910b622cc58f88ab030e021c4b288531092100c458850515ea1714462811b0f4a1e9c0b381790b3a2c9c44f82f10ef21a1c39982510d2e169a24fc29110b620544078853116214142e285250d3623142b380750862127c2b285e28d2b22ac106882f05e22e2a347c8af02ae19b2338c53510fa07a2336c8af030e27d2174c8b904620ba20cec599193e329c03488850339191e01b854a888b111445e444184861102322c3950722199a21dc76f0e7a10ec4a144f789ee19f22e6c8bd097a17321b0ccaf19621ee41b081e51159190e48a8940884f003455543b7884e0eda31ec35f113518c61ef800d06220f92314c9410c8a2e0c46c419b96aa066a30dc8af008e0ebc2ac41cb83962c82303c76b118507be3a181ee8c0307cc20f83888bd7074430e8b9684371ab410d45d5917a0b444b28c40840b0814180431f82220d541a24265916a2bd453a425981920c7a072c8ad051e09643fa845305e5038e52b8a5501ca038c45241d791560b9c054875e837f097c13281bf03ad173e61a86ff186d13d645e86a710dd111618884f486bb2a84222418b83160d722e6cba51179009e0138b9a87bf0f7c49087108b8722ac1a983550be60b9c0618a6f1681149e4ba85268b7b163c2a085ba8b6b216c3bf84ab11d516ce1788757174516c61d28ae1039a0d3225cc4bb097116b64c5898d17062f722d5c3fb16c116865788a50834f22e40d380228b1312442d6457d882a106c463457181b601f406c44e78472139a2acc8af023229fa011c023003a0ba445c455796122bc45998ab488132a044ba84088aab031459c455396662cfa265c4cb1175150e013878c8a8317742c7453d89be138410f84068a6300a45118144835f008c00e81ae8a5b22ac1ad8abc814330846068c15185e02842cd84b70b722a844d187d88a4709dc471450d962a) (q (ReplayFast.packedGroup 6 0x18ac23f89d30a1615b42e288b480af064c45781cf001a11040bf819f0346015c02c81d9116105fe0c981cf02fe06744568311115e0e9449b824311720b3451c8a0d059a07bc0068441000222c41038059116a17142a88729031e0f4a0f7c2211161067645481b7116e22b43f388e482ff064c0e7817f001a22bc45b86350002067445688b905520fec12186e911560b9c32e86c113a9067645c82a90486238c1308267092e0b4c0ce417f91720c4445783a5126e0fec12188b70002080415382a505421a243a9816b059a22c412f81ef000217fc2fc817f115907be456822112d2045445a8723090203041ab81d1043e05fa0ecc31107f6222c1d28937115208642a888ac834722dc39888b7000202ac2fe8311074a0fec31a800d051e0ac435981d1153604544b48389115a191433581491169067e45b85fd07f6090c31a8311001a00043a181a3048207bc45b87430d5a015c0ae88b5116222cc2e38835033e1254470894703b2109415485e111a218443de8296848302ac3a486b312d2074408a8a9a843322ac1738a5a840f22c410388b50b8a22bc1d28311015608620bfc24311720b3412f8497115e05ac05588b10006003422083a507f60c4411082e512d222cc08a8095116a274c298833313ae15ac0c7817f124e203c2c684a511550886121800d0f1a086e2a888aa843322bc1fd84790e5204540c785308403090c4718752833b22a445b8311115a11643f386610d2208043a8843f015206742e888b2840322dc45484590ea20f120fbc8af116607ec35a41d58b122f0c2db8bd11756038c2a4417986aa05e42888334839f22b445a81f3001a22c42a888ab09a22e6c454400f801e25d4080419d91560b9c245820d12e9064e45a80d482c70b642254141982a305c5d58c0d0e622ef209cc23316c503661d28b5081af04d445740b1987a01dc32b40ad9806198c03bcb8317b101b626880a914de22a2033c06700da22d2033c8b300ce22d2036c8b109a222a445685c507061efc0f982d106fe01b41fd85f10f82136c45587c50f7a22bc3ff880703ee159c05484e100ee144c3ad85ef0bda180c35688a7010615dc24c40778bae23142ca857304a22da441080c50eaa0882036c7c10f7e1f141bf838311620b441fd806d0d5608d41c9824d0ace2a0c03f88ac80db22c412687c10f7a22c403b87bf0f861f040f981f703e207ac40387ff0f8a22c439585670bae20ec4a384e109b629042ae86df05a2192403382910aa62f442048c1f1666169c2d689290b1e20e42b688ad0a0a01b46758761043501b62b685130f8a1f042b3818f03e6137c27080a903d61f0c26d88ab116231e44548a33145620143df82d107f62bc45998067160e290464f8ac1115e2f44625837f1222144402f85050a1622ec6478521181611ec4f587ab074e1ff4601875f00da06dc25680a90d9e27e43af406d932a0bc429e87970ab62fb45588c210c2626845de85e7185a079428a8bc50b6e310c0a083d515aa01b203fc8b10a0a064c57a40778e662b1a036c5830339019e0f881f70f7e019c4ba86bc80cf201420087bf115e0dfc57389fb09b622ac1c38119151a07540c385310706062c04380d718a2134403f8067115222c416880a90ebe13bc029827f023e18c202fc5130a2222ec1f68888809f22ac06e8076805722d4015822d1172090c12386eb048622f443e822d1172091c18e877f0966100c43788b080570ebc0e7822d1172090c45e82450482045410084fb015a013c0c78139159a017c01588ad1152172c394405f90fa22dc62786390dce22a40368160809f091408a8201008e073c1d782ed0432043c12188bd10fa08b445c82410bbe013c45b8c4f0c72131445486e7115a02c426c8970809f0bb40238247048622f40e78119021e09141208115015a0ebc10082191166177c45b804f1166046c43e805f00fa176c06c84d71572036c14a88a9138e058c163404f8a7608b445c8b3d09fa013c143834b063a08b445c8243048e1bae5ed88b08bbf02b402385df115a017c374c55111611b9e45b803713a11246248876315821622372cc0b1172327c48d42c195e222c45b282c112522c245e146e3847e1a6c23f87ad174d1b865da88b48dbf2ac406546dd9562179a36cc47d029e0e8a362c7f513cd1afe0c7833e8d6b22cc4ba8c628d4322bc0a68a8c887310e445b469987f6073c3ea4697914622b20c5c2ef031513f602384fc8b2316444e946838c161cc4333433f867e22ba0c2c185029a0cfe0a28683021e00f43444185915e08bc2b78479067e061219cc8b708b21cec33043358672241c19a469596f60e34533467196222872332c1190e4503d620183fd01e918ee31d847a8a33220c28c40cb81961d8c5608c0688a722ec4568aa3158a114c44d45a78c8619243a282910b4d028605088b88cc72fd456e465b97ea2baa32bcbf51321193e5f98aea8a2b145447d45ad94a616b2326ca5317bd147e4fb85ac85832ca428f400b8582002a17bc2f715fd192617b8b008c870bdc005461d93c61ea22f3c9e3101116d64f18afc892312442f345b1892225f2065c0cb0bcd13e627c88ae8a4f1fd430e42e592260b9200ac0150b6111de43d85b488e704d449a446988e611a423b88b70e9618dc07744498a4e22f218dc31b11790fd645983f5089112d617e84b48c7f) (ReplayFast.packedGroup 6 0xb5e43e88ab0c9603fc45d853501520fec23789fb07420eb41d8839706d21fac06188b7036a2a72122c87d0c9603fc45d85350b8a20d42368a0908de089a081ca15096e2d62011c8b9036628d422a802281070b5c17189ea804b0bec43e88a9009222ac06780a705ce22cc012877f07ce0a9412188b9145e22b429a8244804b22a417d88ab014e01241738b3b019e22cc43e80e9117622b42e285350332020c1cb804f08c2009443e883517c62824445847d126e27ec32582f9127e0412012c8b9045a0b34517864b0546009404d847d091627ec1b48371116e040c5ab44619156029c02480cf116617141cb804f1176170c29a82e710fa06640418b3b08c217141cb804f009221f459d88bb106a2f8c504888b08fa043c32584d3127e187a230c8b9045a0b34517864b054611f408784d306d21ecc18288b707361cfc081c10314910a8e45c822d05450e5e0c7872885470a8c1cb846088df0bfc0cf848a85f7136c43e88ad0a6a0d1c456853505f6167430f42fb915203a417d88ad08da22e44148c0d0c9633a451585b1093219246108bbd0a322bc45288c4b10fa32fc5998721167e137c28f84bd0ffa24fc14781dc88db21f422ec835107a059217dc87d01d222ec4548049115a171429a82fb0a6a21f41a3836a85f722e411883ed031a0d1c45d85350c960bfc17d436b8b8a22ec29a80490c960fec5f1819f05f7122c113cb950c3d03a6113836b01d211b406b88ad0b8a0bec45e86ad0d861174390807488db089c45e83b38a1a22b21b5c22703a50c963fa86c50e5e0d5c17e8ae6827b030409e8324861728341b540fb980630ec05640e9844e0124185811909361b4c07d407588da11bc1d980e900ea31c224dc8bd03a61b04361891f01f6134a185c8e91166089c18541e183c222f2193cbeb01850c2e45e8881115a14442e281d306160c9c29a86c10d8603944ae857f0e51114645e885b04cd03ce45e877301e50d7e42185c50a220d7c34d845089332ac424844958d0622da212c8b312522c1c5e48b11110e2bc45e143c38786030412f4389937a0e2217ac3e512050a663208424844f22b429a83c7044e0bd445688ab010e252c14c831303ed089e4568535044e0f1e441842085eb22cc14cc8ad0a6a2a8c17a888309b6192c19383c7092a137c44d835d093222b426d83270a6a2a8c17a88a91106137c455864b06ba185414c4499842e0c441f188b8892b22a445685c5078e1f8429a851106e62a8c17a84db08da11bc24e83271156192c2a78049084a185414c8494878f22b426d8327110614d455182f5044e0c441e38217080a137c45c845391360f8a1e3c8ad09b61f8429a85c50a220dcc55182f508da11bc24e83271156153c4548049092a136c11383270532137c3058843115a220c29a8aa305ea171444d83c708a619e403384b50aaa01fc239449591720f6424a43e387f608c428083e307e20f1224ac8ab110614d449a818f0bae02a426f80c3078e17cc3ff814e891722ac29a80a9126e17cc061818f1269089e441864b115a14d41938aa305ea089a244c7390c41015623c8055149d120632485a10aa511c631e8ac4853322dc32087df0c161cc43338675053211663bb838b8eea2a0a14cc8b70c821f7c1c582f50c161cc444189af053107f644185c90fba07f2193c8ad0b8a14443f0853506e611642a542fb864e0bec47e445d910207a222cc2f5188a0a7a228c9bb0a4d11065838bc31582010a21fc637084b220c29a822789be0d72111c9410c52088c11381e510c910262d88adb16050f763b5849a800b18b400243d38ad223b428786d70bc104be18e8773025d0f1645685c50a221a6c07641ff83fe20b214cc6f90cbe11b42388298872b0ae41718c58849f0bfc1278367874a0e4430040ed917622b429a87e10a220d9c07640cf819e22aa160c7350581078643e81e087272ac42da421180a20842154c6750cf60aa21c4c71f10662ff212cc82f04b105ee440817a829f12240a78560870f22cc2188aef0b510dfe40287830fad0da629a87e710fa1f3a0d2c4cb07e206921aec7df11361f32104c05100620822164c535059100ee486803a851f19d433d828e869715e42b642a997ce0aa210bc833042d0d1662584f2867b06d41f685d8861b192c441853509f10b9645c82d900de091a046cb65011a0b02169c3f10a260cd2056cbc501590b1e17f8c250ad50b0e35283948563100426342a997a22f4a152c87d0d5a2ec2056c64d01590a5e3ff87db0f9d0a5645d88430d5e031444d8c18851f2f9c5e88c04850f22f41fd831107c5099e45e876d11ad098645c81b507da099a126c8bd11ae11743618958848f22e40da83ed04bd091632a833c8483210c1868c24844317742eb883a82230d5417f811107fa0d1210fc8ab00f6036c40541b99162165c2b6401d8c1a0b34393401b803a006c45585f3014e06e2103c31d06d20e6c3e940658bce16dc5de88b7175601942a4416187221fac0b087cc84031ab4413417981f205e20f7c41f16dd076664f864f0dca30b441489951886156c56a835c835303540d441cf88ba06a420183a6834720144ee419f85fe222a0cec3ed07b5064e22888ba82ff08c418382c307b901660648bcb08f1015e0e788b70c6a0c44457805707e20fb445c85fd0d66184c2f588b3115a22c445b87e70ad2))) (q (ReplayFast.packedGroup 6 0x14d428688bb004608b41738b670152076c325808518f200ac456850d1176008c45582e7000e021c116829b054210045b381871152069c00d80cf164e24e4190804101be026c08788bb07f60f3420d8415126e270432580b313f60be41b488b68137037c32581a70a1a22ec0da82cb045a21f404d831d06060b440b5871b1361026e28688bb0a6a171443e893713f607740df4085864222dc3f3897107620c741a44025917624dc17d8822804722b429a887d014631e4042864b115a143445d80a90a6a001c011887d1152026c4fd813b060a009204dca410aba2b0436f8649005622b455888ab115228cc51585b50f5e001c0c3850d117602a4027860f180e192c6258829080204640118c2101362c74050831d05fe33a41688c0d15e2187450e827516660232051c8b70379028645482d91156061c0438053009e100408c89c1069224dc01283210d1201040c08ae9164601cc17780a301ed021663c88ad0a1a001c015864b0a6a089c45482d91156061c04385c5117602a402985350802046443e84e90082021405180a1063a0bfc48e830305a20d0c0378a1681430bbc45482d913820d04298826f03022c8c03980f6810b22ac0c38119028a22ec200809b010e027457485f30a6203c41d5831d040e0bfc04280a10f2503de08f88be814708cc09c827f0606045a015c4d111721ab401540a18b0a1ca2015c8ad0a6a21f40f488a91156001c04388ad0a1a22ec45c8be304d200ac0548219126e27ec30f853517f100ae45588ad0a1a22ec45c8be3115220d4003802310fa01f4054864b004a010426f84e1005603da03ec64b0e5500ae325808709be13842e684bd0d6a000421784b8804b22ac0c3804f04d2021c200821f0b6611f418f893703a20c52003c8ad004a22b426d82a918f222cc08188ad02aa171445583970a6a21f445480070056028c05485c30c961c8426f82d504e222da003c8ad10fa22ac32580ff191e040c02388b30b8a0e5c17688a9174601f4054804f0642312c520855d14561b7c324829114660a3c0aa8c0d0f5620a464f8929160e32fc6108b33093e1c8459f84df15820b5445b8bbd072624bc0d7851f1562302457883f90ffa2f140568515000e264c11180a082ab17141cb87531156011c1768ba300fa0552147c8ad0206134415484db115222ac02385c5072e0bb45d1807d117205561d780a9009e0c840aa828e8553143445d428f906a1c8441e810482ab0bfc44e410390fa055463c810284eb22ec3d58c8f17a232fc2d68c1f01f61ff44a6410389b622b408188b710fa14d40dec7e712e221b40de4245978e0f02081c8a91156040c05388b3048a22e411683b3117622b42e283970b8609c62e28729117222ec0da887d0e421c6c26f84bd12da26c45ad8271066215ec24b85130aee21a20ccc03d0331091645488ab0206029c173875f076622ec45685c5072e013c0eec535106a192c356872109be28245f184bd11162e540ccc93708f905863fe81dc820722a40cc82d9105228ac2d88a410dbe19241488b33167e312c30788ab1466327c5e888b3125221f465f8c21076622ec64787ab0206192c459887d02c1040e6068af115f630242d68c1f01f61ff461689931886156c56a89a1154221fc6538ce9196e08c41ec87f9141a0fbc1fc852908822dac2db85bf178e0f5408140f7897a03dc10041998c9622cc43e88b902c320d4356872b0c3e080407b88ac81f3170462f40f790fa171429a88cd052e1ca42eb8760816b08b417389848047008c43e85428137071c1a98342804b14d401240238136008c43e86c10d8612ec1a3409b8136008c38d40a38fc21dcc3e9409b80462404455804910fa1ab436086c30c9622e425d84d1115222b407f88bb0152028c01186c31252026c39084bc814722cc0c380870802046410f804f148628d41908b1d08fa026c07c831d0e7e0bec391409b9482157401186c10d8613444548a2b0dbe19244558a33115a2ac42da87af00921714325887d01fe22ec04d8ce90f56323c35688b9105230346258cbf184212e42678bbd0c1e19ec33a8af117a22f9c30e898f143a1ff4147894c81371b0436184bb0c960fec40d8b9508dd008e45685350046009643e83468047134445685c5115622a401280a901360e5c28688bb0b86008c45585c5009222a41cb8535015221f417381990a1a22ec2e180c301c2037c41a8a0917c6222c43c85f304ea043c49b89c113f611ac45b82f908b9008e45c822d059a008c45c88bb0a6a012443e864b016a06d445b87e701460ec418e848a816b22ac32580490a6a02a406185f3021e22e445d80df009e21f40df89fb091604fc1df84dd01ee0cc204dc8ad0a6a171405488a91156012443e864b01fe22ec12288b905ae0aa4390872909be063c16a84bd0186013c45b842b0f9a26c40b080db064206d416c844b016a208c037809b11210aa6455864b115a14d402484df09c212f45ca855905510bee3f583b0837f22e445d83050f9e24dc3f583a1075a06840df42f991760ef42be833501f21042154ca410aba22a451586df0c9222ac5198ab10b6a1ebc3218745116624a45838b11143a167c45685c50092091445c82d719d2303443e864b01fe22ec3d58c8f189614d465f8c2115e2138426f85e705aa12f44438bbd17f216b45e286750ffa19341548be703b1) (q (ReplayFast.packedGroup 6 0x1b7c3248291167e2eec28f88b71156107c3908c4b0b8a33ac6108c8f037a323c3d588bd110a22cc456849f1666001c4748a410aba1b7c3248291167e2eec28f88b70e1622ac519841f0e42312c4948b0719d630840098bd111ee2dc42688c3d14560e4c6048bc50072141c2ad804315aa067c216859307ca16dc5788120837b22e460688290ffa264c2ad81af17a223dc5b88c03185a310c56a819f085a12dc2838bc5181216920d7c41308320fec1d28699153e0c240a680ab067e063c29a8a02833f1e4403b8c9e8303252c45d41718ada027c2bc8abe80b322cc4178058822722f44ba84790386044c1f88171023b165c4624061810e061c45e83ff000e1c2c41788ad0b8a0f7c08e85c500020184289856d0af2137c55f411d92ea047423c4179926217dc5414161935a05564de8a828277220c3908076824322ac5198a410db901ae45e8721030e17140e183f100d615b40dc85250af205c424b848d1406044c60e89ef0a8d01ae39883070a26141408080c5150600042fe847900d62f8208fc2e501550476089800f02e2045e28981b880ef18dc26f80768207327c3c840ff978a10b428384b681ef092c11a80f681f722dc45d82db1172182c42187310fbe226c14a83b681bf0bbc55d40cd90e6122205ac741158d02862db82f4812f27943c8408d91761fd42978533145900b6560802c80ef14d43f3837e801722cc04381f6800f037c38588ad0016001c45e83fb075e14d42e2888311d21c8445584df008e192c23785091175010e6108677004a30b201ccc21132e264c6168829181602b2012c64f00ee196a005c8ad004a22dc08e84d1004a22dc45680070086221401c8535177617140668bd111ee2ccc45e88851582002c51585b1093219243a28787131e22a44b8831d0fce18e429a83b103da0ffc08c8aaf19d632fc61088ab148219cc0c3808714660e4c05487af009e025c59f8c4b16e2137c2708c3d06ba22ec64787ab06420764036821f12820bc40248bd90cb22f143458af103ca0b02021c4d1115a010c4418446808728ac2d88643115200e408c8c9f115a009445b87e70c7223dc5dd85351666001c45e83ff17a233ac65f8c21115629040c38a3311061b7c4b883b10c920c7455781ed0152137c270804f06ba0e4c58e88bb191e14043d589370b86302c5718344804b22b429a8039000e010c0468885004a201422380a1100a22f444288b90a6a22ac0c3864b0c0e0d3c3e588bb063a0fb40da838d05d202ce054804e814322a426684c90c961132012c4d10072001c45e808d110a010c45685350b8a22a406688850a6a22ac0c3864b0152013c01286d1168a0e2a04bc8ab08361054173852c804b22e416c823111760fb40da833d05fe113c1908024811b001c02188b90a020282021cc790142037c00388bd00720464454808d110a22b429a8043014610844a94043800e22f417f803907fe067c454808d115a171426d88ab030e021c054804f016a136c45480391156061c00388bd115a171429a80a9009e28ac2d88a410dbe192451982ff0f562ccc04b863f07261ebc59f80b3166628ac2d888a909b6290436f8649115628cc1c987af167e001c45e8231008502ce1a580430a260fb41b2833502be02ca05acbcb0d3a290c0ae83bb15de05e42b685f30a0a2ebc63540a3917a025c05140b396460c82046c4d1011a028645d809a811b22b405a88ad0a6a0f1c51585b10072001c45e82ff15e20bdc2808c0b0f5604641ff819f1152146445685c5166633ac65f8c21115629040c38087004e28cc441864b0dbe312c5288afb167e010c5e58949148602a40ae8721012e013c0708b1d15de155c2b680b30a0a30dc0468c35055e09ac090408d818a0b1c36487268087192c456853511060a5c6258af1193e22a428c8a2b0b8a2ccc01c8bd1000e33ac65f809701f202142b38721191e2b042ee8579008615b428280c500fa20ec2b489eb131e02840468ab10c3903de59c80e185e216cc0208a58807300e406fc8ad016b14d409b40858b8a0ae4171877c8073136c04d80b5116e00e445687e70a6a17140038c7911560b9c45d88bd05fe0fec0cf88b70c7222a4054875f1106159c1d8818f126e021205ac8b3115a14d400388bd07f6026c45d82ff0072037c27381b507da221431f84350152063c3258753115622ec02785c3004a02d206fcc791172026c01c8007117a22cc45680a3115102ce2d6802302c1028e2e280a911760bfc1fd819f0a6a220c32584db126a075c455818f0bba1c5c02785c308fa21e4087893703a227044fd83ad076219f427b86870fca01242c880c30ada038406f851313320cd201cc09b11761eac00388bd07f6067c64788b3056e2ccc45685350b8a327c4948b0717a233ac65f8c4b1106192c26d8c79126a03e414b88ab148222a45158ac1093e28cc24c83930c921ebc6048b3f0b5a307c050882915622bc464f8bd11842179c2db8bc7048a2f6405881d90cb6264c04188f7185a156c0f28bbd007102862ee88830b8a308445c8c0b00461ff461689970ab626842758cb7194e2a8456a8c430e06173c41c89e104a20884410409b915a025e441872118361b42042c04f08f9008e5e88c1f01f5001e04b8023000e0ac445d83b28047025c43e80230a8500ae191832a804700ac0038401023221f44558187115a) (ReplayFast.packedGroup 6 0x22b40038097117a1c2c4558615105e00ac18883fb074a17141c8864b0072092412585ed0156045425a8883151a14d405480670e4224d426f83d1031e1774063893711160d042f9827f07c100e60528bbd166629042ae88b3115a001c04b88bd0e1622ac30a86df00560c445788afb18122f140098bd10c920a4459f8b71010a171414383f1128e27ac5ec89410086140460585190a3e1ff401c8c4b15aa16bc32583910f5624a458383a519d630844418c79145604842db8bab0b26240c21685991346039c0b08937179a01a2073c5c50a6a24d42ee88830f56323c063810281bf22e428088bb117a0c4439080c589be114a017c5c5117614442b688430a6a24d4390857308e2291401740a5800e025c45e870b1156185405286b11672037a052c007012e22f438588ab0c2a00ac32588b3050e0fc403bc8ad000e004c04285c5128e18b445e83fb074a1c2c29a8883014a24d439082f100ee1554237807f00921efc3404097917a22b445b8097048608c445c8731046a2ce44a880c5117a025c11888b71172090c11a8b390eae037e17880a4818b22ec21c80fa814b22f41fd88ad0b8a1c2c0038535110602a449a87210ebe063c03b83a6812f136c45b88b3000e00ac14383f1115a171445e80971172140445d850f0a221a6c5dd862d118a165c3fa8c8d105230345998929160e2bc44bf89830f0e33ac3858c211156290451983d91646157431b83390fd20fe45608a2b0812110433984810b6e109428f8bc703621ff432684b70086264c2dc859b01ce001c1d288bd07f6037c45c850111760a1c1f585c50d322a7c0e1825503921d1c29a8133014a031456640e787ca240c27888831296040a062c03714c9028645b873114e1025e003802b050e22dc45683f10b8a22cc4a3808500ab1cc431c87e7139900ae4598007117a0c441fd83a5115a1c2c20c841311d222ac02a82311172025c41785ed022a028400388bd00aa092412580ab116622b41d288e911560f3c3858097105e17b43ad83ab022a30841188c0b166629042ae86df0c920a4459f849f146622e400984d114560e4c60485ad0ffa008c6168997083e312c4948b0707f633ac1c8864b15e2021409081510b6e310c5e383d515aa30542d78c29187e10b40628161005503163d58885191e1e4464f8535018e177431f40a1917605841a0890f04fe0a0c29680a8812f308445e80550462302c5998007115a23a4520855d110a1b7c3248291167e127c38588ab146622e400984d114560e4c60485ad0ffa008c616899717a2307c20f82350e42312c209841906220fec1d28ceb116e2eec0de86370e622ce45e287ab0152137c15f85070086305456a8c290b5e025c61f842d033e323c3fa84950cde0f4204bc75f115630d415582ad04d609b40738abd09fe0d3202acb33000e22f445988e9148215744428ac10dbe19241488b3f0e1622ac519849f083e312c209841912522c1c1d28ceb1842028441780551176323404b88b9181a20a44d58af115f630242d687fd1326156c0628bd1004630b46218ad5154205e402a88ad030105e664f8ca7134a31e451581210b6e2f1c1ea84b7085a1e440348caf06c2283c48c838518da240c1148ab111e903161fd8699153e070c23c409780aa01b645d88ad11661c842e288430a6a18f4238863f00fe00ba02ac70b000e22f447488ab014220bc2098419074a05e4003870b117a22b445988e911562214390831107f60e942e28c7900aa14444218161126e222c2f988ed092e11bc29a864b01521f8431e803d11be18fc323807f032202fc06282b500d901566108b33000e22f445688b311d229042ae88850dbe19241488b3f093e1c2c4558a330142107c63c8a2b072630242d6805518161ff40098023185a265c5e88c1f07221eac6258929160e0fec6758c8f0ab62bc409085b7178e0f540218c1515aa30a429a864b015218fc0c785dd018e0e9c64f82af012d05e645c82e513560b640558479037e09820a6c6030211031e2e284df0a6a03e43908805126212ac1648427018a1f940bc872b0b1e20ec0db80c7144e15b442786cb0a2612841ab833680ab001c45e88ad11d222ac63c83910e1620bc18883fb0b8a26ac16c83d9036a017c1f6817f03722c8c02a884302c2041c0c884e280ab0ccc4798095006a0152050c1af014222f400381af115a23a40de88b91156104c20c83fb074a2a7c0a68535070a1afc31f40a195e2323445e8007083e312c0de88b91052308460688b711ee2ccc45688b311d229042ae88850dbe19241488b3f17762f445b88c03185a310c56a8aa1093e147c3fe89930ab622ec4948b0719d61c2c57d8c09178a141c25b842d192632a463c894b134a087451580a083870e9409881bf822a1a820dec8b7115a22ec3fa851111661c842e287311086182c3ca878f0c6e115c5188c0f091a226a0d7c8bd110a22cc456849f1666001c4748a410aba1b7c3248291167e2eec28f88b7083e22ac6258929160e1714675870b18421eac0de81bf1172303441481af0ffa264c5e888f716e2300c6168c4315aa16bc0e188ad110a1c8445b80768387327c4d08af115f630245e28507096e10b4034891918f2240c51583e5024216da050c121014224620dfc8b70fea14442e28637168612520dec7ab117a2214456849f1666001c4748a410aba)))) (q (q (ReplayFast.packedGroup 6 0x3034001870b11562204456849f166629042ae86df0c920a4459f8bbb0a3e1ff44c988b711761eac6478721146601fc67480a505da0b9c02f8c4b09a230b42ad8a2b18860e4c56a8c0901fe067a052c8bb00ee001c001870b115a1714054875f002901fe00383a5115622ec17e8077126e003c45c80030e16220445685c50462192c052807f10260ad404bc44f012d01fe385800f115a22e400388bb00ee192c1188003110222cc39085c509be02a43948397097a0e9c50682b500fe29d2052c70b001e22b445588b9000e0e9445d807705fa24dc2e285ab012f00f42374077915a000c39088b308ee01b600180d4802322140018011106622b400388b3001a1c84015406b915a144400188330e16003c45c85c511662c8c08e40118e16003c45c8011000e22cc4568885000600341d288bb05fa0e44005893700d322ec0da872105b21714054839709be013c25e868903422e340b1842a802322cc4568885000e000c0068721002220cc015c24d0b8a1ca43b981d30afe0992008c02b193e0044625800f117220a46108c0d110a22cc24f8b331482157436f864905222cfc5dd851f0ffa264c647855b11761eac00388b700060034674870b115628cc4948b0718f228ac1c98c09178a02b46168c4315aa1e4421684b7111a16dc030caf10db9017e5dd88b717a223dc602402b916622b40018721000e003423b4011916e22cc4568885000e000c00688ab001e22e42e283a50e16107420b82cd045a029c173875f0e4201a44198511002209342018a3500be0e94015405f80be013c23e810f00c20c741bd86a1027901a6385800f000e221445988ad116e000c2e283a5117600ae17e802a80c322ac1d2872313fe14c41ad80af0155017e0c7893509be0232015c8ab014e0b9c3af88b9059a1b841cb871b126e013c151847c801f22b40018551000621f445588ad1166000c00786ad005600fc021402b917622b400380030e1622ac00786ad0c9600ac39580390e4220d42e288b30a6a1ca40548397054a137c07c85dd074e12f43af820105e2213449e87790fae1ffc1284043906a14d43f0877300fa192c51481fd01f2102c3eb403f80061c2c00386ad0c2a25ba015c0030e16001c356861508b9003e45688b3000622dc092802b0e421ab431b8b3909be00e400787f5173a1254068866901f2239c2a3400f91761c2c45988ad000600ac00388b70d5a2ce417880a90ebe003c2e280148073100c1fd8c40805722b445b8003005600be3fa80b8805722ec01588ab05ce1c2c053875f115a001c00188350b8a0e5c35681ce8057001c45582e70e16029c3af88ad000617141fd80d5002b0e5c1d34011910a0034228400f90b620d4100878504b62a0a005c25b0e421c7c3b284de8007136c45e800f117208c4003802b07f622b42e2870b1156061c04380c90072003c45c88bd11560f640158087030e08c4003811906220fec1d288ad0b8a000c015870b001e22e445e88ab010e061c08c83fb000e002c45e80070056003c45c88ab046204641d2802f06c9002e45d800b115a144445e802b001e22e438580c9010e061c118800707f617140fd811300020c4c0aa400b82ce002c008822f002a2e2405940038952140414381bb031622ec1f883eb0a221fd4462869b000622f4015800f11721c2c064818704620464003831107f60e9445685c502be15e45918473030a14c2001c16700162bbc189800307b900e645b89ab00be20bc08980588017002c455402f882610641fd81fb12ea0c0411783810d41003e26d802b115a22f438580071156061c0438039105e00fc38588ab000e00e4417802b008622b42e2802f010e22f418883fb001e018201fc03f17961ad40ae86030bda0c4c084818080c322f418881bb03be05342244039917a0fec00383a5005622ac021818b0e16021c0c388ad02320c4445b8061115a001c01588b70c6e22f4398831107f6171401c88ab0056001c45681fb010e22f418883fb0b8a003c0158043000e22f418888ab03f622dc31b80870376077c6128a5905ce01da030c953007e2f2c0ae80f7050e0184003811912a622ac0438187179603dc1f481fb1156021c0c3803f02ba2f2c1fd811902ce001c1d286b514b2073400a82e10ade0d445c481230cd901860ca831307ea2abc36d400f849217b44ba800f022e3142021c02b1156021c0c38119117a0fec456870b000e01a4417806b0056021c00388bd06220fec45685c500860f3c1dc8c5100c214440dc4043915a22f400387210e1620bc015808706220fec2e28043062217141f883bb18a2165c0dc84b10a26141424b848d020211ec60e89ee808703ac03089750a22010a035c03f17961ad41e7815d0c060c4c00a8109155222ec0db851110861dac3d8863280d322f4003841f0826106401588ab010e061c456811906220fec1d285c50e1622dc03488ad000e22f445b86370e6200ac18883fb0b8a00e40158007117a22b40fd808707f6171403583cf0bda314408b875a80d700ac00388bd115a07ec20f8721010e061c1fd85c50e1601ac0ad815d01c215542978505069618fa034c03f1796059c0ae872101c2155428280a90ada013c029817515de071c1ac8c54808700040b84039917606542888843038a1fd43058ae71462115c4e48c0f092627b2015c0070056136c06f806d1166) (q (ReplayFast.packedGroup 6 0x14442e2882f0d3a0f3c1dd897500f2016c0478ac30ada066a03cc44318da11f203bc0030e9e07440c383fd023222b428885c5105e0e94325844318da0c3423e867d090e01ec3df8077115a1714188815d02b625d4301812d096a0224076407798a2318c0dc8217088a22e2034c5790ada01a2038c38106da22dc1d2831107fa046455781ed14ba20bc03883cf12ea01d609389a880e3061c1fe8119074a17d40b4816d0156042c093847d041e0144336406d915a171418883a50a6e134426f84e107fa046455781ed0a22000c03688330d7211cc5ce885500e225d446280010fc210c417983730bc60a7c23185e480db22b429b83a506220ff408c8aaf14ba14442e2806d0fc225d434b854b06e611cc096868f053e10cc04484650d3623142b1856508520e1c23385e280e322b429b818707fa04641d2816902da042c3f0847d0d1e1a5a036c1190c4e17d45a9406b834a1e6a034c82f117208f412c857901122312033c94b1159019608d88ab105e121445983fb13b617b4027808712ea15b40b381f103560704577405f83aa02f4032405986421892004c5dd001101564598b07125219c2021cbd1148222ac5ec83191282038c2f3402f917a08e40ce402b8ed60f12007c3730dc5002e17680470ae1001e45b80548007001c3858003001e100445685c511020a4c005831d05fa0c4418b826511760b4448086c30d8220cc28888d71172052c0548587018222ac0278087146a01d443b88c48017000c45685c5001e22041498721000e002c189811908020e943858ae7155e01b44558087005e20cc288805900061ab401588ad005e144403688ab0b8a003c003800b0626000c3858131026602ac0e985ed00e23072015c0a90056000c356802f001e01b445580870016046400383a508022abc57388ad11020a4c189870b01e631b42f980c30082010c35a40599172030403b813101562a94064804f049a231405d887700e900be00383a5005e003c200806d1156062c0058119155e2c94149870b117624dc4e085f300be1c2c03688ab0016003c08c8007074a100455788bb126e17cc4aa864b00062c940e888ad0b8a22041498313106a1ab402c8131026a02ac5528327015e0e9c02482f104fe01e433e815d11a5016645d8007001e22b4015800311021c2c03688ab001604641d28401155e24dc2f986ad00b222dc1c88955005e192c59281d10e9202a422e8067013a0dac14e405f8152014e45c88ab010e0e9c029809d054e01cc13f80690f9100be00188ad0b8a003c44082930e4204642008007074a1c2c006805f117200bc18e82fd06f60c5c13288bb12021b0c36088330a220934060814b0152161c455804f010e28d403a80f1151900be02f88b9000e000c00688ad0b8a003c44082930e42002c189811908020e943858ae7155e01b4455802f010e20cc288824d018201dc0988473154a161402783f500e900be00784010232002c45d89c1000e0e9449b8aaf0e1622ac2f9806b0e16001c1d2800b117624dc007811908022abc45585f3164a09fc017406b80be003c149800b0802001c385806b015101de4558aaf0b8a31b422180758d1211f456188c480db0264001406b9156021c45c83a700a6078c50682a700e601a616e817280bf000c0038881001a1ab422e405996720bc4017c0a9013900ae4568003005e22e4385800f0056069c10d402b800e0df40038003082e1c2c00783a5080200ac456800b15ce154401fc8ab030e021c053805e805f001c017831d06220b42017c8ad0006086c01780590006220401f402f800622b402c88b7005d017e173835b01a50166005800f000e100457388ad00061c2c45d80a90aa20042015c1890589004645581870b85002e00188ad0aa2000c00588331102017c385802b116e001c4d5800f11562c7c456800300161c841c480590021017e45c86ad035100ae4568bb50005002e001887d115a1714003800f117600ac17e80030e16017c45c8069072201b43908293001602a426f862f09b622ec0da88ab010e290c02781a115de058c462842b0a0a1c7a034c00303e9017e00185d501a900ae17e8401038e0d4c06c4015813e200c1af401191021c843b68363086e099c361826509a21c3c38c87a70f4a13dc03a867c801f000c4568551001e22e445685c51166000c45588810e420044419851101820e2400a806b09c600ac4198881000e0e9418883d908fa2314087872318da04d423984df032e15dc02f4015802a22da02fc71f1739005600188ad0b8a220400888330a2200543fa88b30e42137c516808d032e159a00ac003116622b44408721002220cc0158003116622b438588ab001e22e439080110712144441985c5000e0fec054811d16460052008c8b3115a1c2c455800f117200440018881000e0e9445d82fd00be20bc4d5839100d2220400580d480d324dc03488bb117213b425f823105ca025423c405f91761eac6478b331482157438588ab001e22e436f864905222cfc0018881093e28cc4148c0d184222dc5dd851f0ffa264c03b8c9f00fe0fec67480a505da0b9c02f8c4b09a230b42ad8a2b18860e4c56a8c090159029603f8007074a22ec17e8077126e000c3858881115a1c842e280a909be1d7c05283f1072e12f402789c7071e11f2056c0ff0f21029625e8b4a80ff003c45c88291842) (ReplayFast.packedGroup 6 0x22b411f892b04f1023e6758976811b33ac4bd408999d625e201fc03f116d021627388bc81070cf445c40818b8a0e5203fc47508d101d604288b080e307bc45e406b892216d202dc8bd00d6217402d406b917222ec0da84a700b601ac4b6840306420684047825c80d722f4095896d0675016e58d80448023001445d82fd1156029c45e887d000613d4201801115cd011645c88bb036a129c4b685d90ded00fe3f3839e80771f9c2e28871016900ce1468878805f00bc24989ea805f22ec34f8083045208944a2835505a500ae1d7803a802b137c1cc400f8836105445580a707fa0b9c34e803f041a0f2c4f48974800b026c02d8005000601d2002c00500060c440f04005801e00144558071000622b42e2851101ca00ac42184d500261d7400a89bb0876188c362863b09822bd407487a10cfd005626a88ad0b8a14440728015074a135442188ad0b8a14440728033005e0d5c44d86c4805f22b430584d51086171428880e50fea226c3ca4015917a256400a402b9172016c038802b005e000c0bd804480570114001806b008a016c45c807106ee00aa035c17b1179011602d8071115a0e94022807f117200bc166823907fa07b442283290785011645c805b001e01c400181e1115a1fd428885c506ee231434d853507460dcc21484e5074a14441bb81ed0e4a064a007c00303c2011403588ad0fc214442e288430ed614d4007406b808a210c456851100b622dc0f987e100e20e940f682cf0b8a14d4323808100d60232040c8b707220ca4105406b8c121ee426140458006078404088b900b622dc0388377115a0114288802b117208e41678107048d011602d807111720ddc11c88ad0a22171445b82cf000a22ac00183a507fa14d452e81ed0fc2041c46283730d2e1a6c0e882470f7610a403584c308fe10f43e3808903ce01144ba812e81131d74342408189a203a2002c00500ff0784001401580061a9c288884301ea0c92002c8ad01021fd403f860b0a22210c002831d060e1e52002c08100fe000c002843b00290016456808100fe01c429a8004802b22b428885c501ca1fd400a4005915a1fd42e2851106e60e9452e81d1108600cc30580030d3608fc2d1808d0f760012040c081011201fa046c3730d3608fc23f4089800622f4353888112dd01fe038805b034e22e2038c05b000601c403ac41f03c101c600188b3110601d403f807114f901fe45e885d09e901c603a807f0102022445687f51086000c35185d300e20282044c61500b5020602d807680ff016c03f863700ed01fe03a88b3115a171402d80770fea182c42186150c560f4a03bc615116d01d653e88b300ea22dc00180fd062222e445685c50a22039410b80c480eb016c45980030c2a03f2038c8ad108622cc2e2850e80b722b402d85c50a22039429a83a300e214d444180030c82171426f807507a229144038567081e252c2c084330a36136c28e85e880e322b42e2851100b6039414c88ad1106171429a856700ee0ebc45688b309b622ac02388830006171429a80a900b61fd428883730746190407280cd031e175c2ee8c5b00e222b42e2851100b622cc03b800301ca078410b8311002622e41c280c480e31ed45058c330abe12bc52280710d76232430c872d0e4d01de45688830b8a14d42b388ad0a6a22cc001805b0b8a144407288830c82137c03a8a450236140c24281e1087e252c18883a507a20bac45c874f09b622ac3fa83730746063c03b88b3115a000c02d85c50a22039426f82eb03c210fc188889b1172085c1c283e280ef13a40a2802909a601040ac81530e1208f424386d9155e0fdc1f98a3b02de125c4fe40758d7625cc23d407191662144586406d808e04cc1018b0e80d32194122406791660464430405b8c96016c44188ad1732116202dc00303c2016c45988ad0b8a22dc001872100ce00040f8806910861a8c26f847b0a8e18fc55187e11136261c42080370d2e1b3c3068a5f0a8901a645b89ab1171019e02d88b3115a01a429a8003115a019c31f406980da22b400180690a6a121445b88b905b21c8426f8aa307060dbc44d803700e2082a034c8ad0a6a22dc53e882f08f222e411e82e500de120c036805b1166221407c806880bf2f445de805f116d01c60db840680db000c02d88b3115a01b4441864b09be14442e286a303fa01f427083d1075215b2036c05b116622e4001831109be085c390845280d322dc45c82d9115a171429a85110fc20dcc34b8aa3006e220c054864b18f21c8405f83d111360a7c06d87ff078a11941f8853f04be053c0c140678d46210c3a785dd0bae22b428885c500ce15a42b680850fe61fb42ca85750aee15042958251119e185c24789d306f20cbc47e406786e61d3c351856d0b4608942ba85770c2d016e4568067062229f402d8013039622e406480ab0c35016e03383a506220ff408c8aaf03da29f452e88ad0a22171445b882f00b6000c0338311074a29740f688ad0a22171445b8a7d026201b426d847300d210642098381015201c4040828d0a5901c6055812d00e901b60338a7d116e20bc26d8071110601b202dc077001a016c03c807f079e0eec4ba8001024e05c447185d91172094c0cd407f80f60ff445685110b8a31442cb81b9118a22e41f8823101d5016e45b8311074a29740f683fd02322abc03b8187115a))) (q (q (ReplayFast.packedGroup 6 0xbac03e8841116e1ccc36a86d7036a006c3a788830b7a15aa00dc8b3017200f406e8087101900661d8813e801b0ff408c8009000a22ec00186a317c6192c45685351156220c3f383b106920c84043801a8017001445d800900061a8c5f1864b115a14d42e288ab11061f9c1d88039015a222c0cc4009915a00642a8801900060024390800a801300642e28729009a063c01581190006006435c8881000a22ec45c89b10a6a002445b81b505b222ac2e2864b12da2e540068019001222dc29a864b172a046400186b91102001445d88b9136206d417f891d168e100c1a182850a450036411800d06a600a403c805b008a0ff41eb801e805722ac00c853500061ae44408005117622e402689b10b8a002445b81b51166291c17f864b12da2e541c680ad007a0ba2006c0190a6a192c5ca8881001222dc00288bb12da046400186b9117226c42e280a9036a0b6445583331046024c0068041007a016c11e8044801b087c09f82090641002600c8bb50011002e35c888100ad00260258b1f0012006402585c5072e002a004c0190b8a0e5c00c80371172001445d804b1156011c004800d05fa270c3da802b006201b409c402b9166000c42e88bb00560f24028400d826604c409c400991660064001885d006e002400680508013000c00c8881006e22ac02588b903fe0022025c00300321ae444087210096015e06a80628097015c00c804b117200dc41b805d02320e9414988ab0152001445d82fd046e0aec11d80ab15d2016202bc01911021c8400186b900ae0184031c31b09bd018600c8003006e001445d88b9009604641d2874f0d720b7c18582930165017644080030eb21cb435c84a30b8a14d43f38729009a2a2c5a388070ffe212c46484330e9e17142a683a30566141429e40598cca110c19040578032000c02582930e9e1ae405488b905be001445d803705fa03541d281ed06aa013c227405391560a2c1408289111624dc52d404b91660064001804b10ba01465a3804d8e420412025c0191102000c02580098eb21cb445988810a6a002407c80508097012c01b88ab0032001445d8057150622e42e280030d72220445983b50e9e18dc05487e709a20b7c11c84df0a8e0bf41b3804d074a006400288bb0b8a280c2ee818f110203e426f84e10c6e000c3a784bd02920144363868d023600a426980588097006445980d5000600dc35c88b9000a22ec44083b50e9e02a416f8133026208f402581ad00a5012e00180191166220401b874f0d7202a40258759026622e4098823d01aa001445d83b505be02ac037890b016a22e411e8a0c80a7238c2ec80b480a3137c2708881097a05242fd87ff0a71012e45c8019000a22ec02b870d1506081428288b30032171423985dd026622e4098823d1102035c07c80030d72001445d83b50c6e0294055816b036e03bc03f868d11a214e446240378032220429a859d0f161f9c4368a828033136c45e80051176029c18388b907da17144558019008e014c45b82d9072206d456981eb04262a442f9807304ba018c050400b915602a4005402d966600b200cc8bd117208c445588bd000a22ec053830711720fb400c8053116e0b641c881b511120984172808300961a541ba8603070200f401a809114c201440a1401980061d3c00c88bd000a22ec05388b907da1fbc3258053116e0b640da85d9006d014e09d8018806f22ec45c83ed1112025445d830711720fb416c8391036a098417286030d2a277c1158b78803f22e4039814704b9006629a88bd117208c445e80051176006445580a711720c1c1f683db01520e9452e83fd023227040c381ed06aa2abc2f9841900a5006645e8019106d00765838b11116624a44558a331482221c0304019800a22ec45985c50152220c45588b9117a0fb4001864b0e9e00dc2438073018222dc3f384d1009a183400e86b7150600640db866711a218b428b86f10185006600288bb117a22e400f801907da0ba201bc0030e9e192c44188ab014e171445c80051176025c16c860d003a22dc35b87e71506141406281b70366197c33380370d2602ec2f9847d007a02f402e40c5800a22ec00188b9015222f41f680b511c5030e377858a809b22dc06d8073090e02fc026803703f1030645c82d9048d02f60ab83a281770e9445e800511760c1c49b4097800a22ec2e288bd014e0e9404b40a789b614d40538136814314d405480a1101502e645d82ff06421bdc0f6839b0761029e45c88bd0462001445d80a7116e22f445c82d90106098400180a9016b0bfc45583fb04ee09f41398879157a037419040a7800a22ec45585350fce220c32080a7008e0ec445e80af8b8a02b61fd846e814f220c29a86410fce0ec445e800511760bfc45588b9014e000c4558883000a22ec3a787e70a6a19043e683b1117a0bfc45c83ed0b8a24dc0c683fb187211bc3908097008200f416f82e908fa1bbc35d86f102522c8c206897516fe162a053c0a702320ff41b280c902b6061c0f68aaf06aa17cc1808c6a814f001445d8003110622e445e874f0fce14d432087cd0762171445983fb012e11bc39082df00921bbc35d86ed0de21a1420688d10b15025e17f88ab126e0fec04b40a585fe22e411c811f06cd02860c78a02809b01cc06d804d0219027e456827b0a16116c1d1409b97a2263c61d851e8133) (ReplayFast.packedGroup 5 0x307c5de8bc5016222cc00a830f160e210462580a91252002c45588b700121cdc5de801317a217141d2800511761eac64f8a331482000c37e8c8f15e201d459985e7008600bc56085b7004a017c0a0899516ba156c56a89a116fa32dc04685290112236c50a8c9313ca30a448480531816108c03982a70031001e45580030016002435188830c9602a426885350b8a0e9400288bb17c6005400d88b3002204641fe8a5d03da2abc0e8870d000e001445d83550be6019c005841f11660ff408c85c500120d9c417824f059e02ac12080011506141422f856d092e02fc01a832115de0082003c8b7007e001c29a85c50bfa1acc038809904c5001e541850507461a3c19084870132001a00dc0090c96000c29a85c51106137c270830f00360024001800b0c2a259a00dc8b7007e000c004803b0fce14d42e2888300161d3c00f809f12ce107c351800511760fec04282150c0a17f4541801a803f17742dd400b8016136a00ac5c50a6a2faa005c8ad0a6a04dc44188ad0a6a192c14b85c511560024054800b01b6001445d8015003e009c03d818702320ff440680d30082008c0b386b502fa00042b685051505009e00488830006002c32586a30e9e02a4456801f10821ccc29a829700fa22cc2de800511762f8c2e28a0301f2177411082570a56214425083570ebe00e40194023802a046400186a310821ccc441864b00fa14d42e2874f0b7a0ff43518a0301f217742c28221051a095c29588c10941005600188830d46005200fc00b03ad00661f688be8017002400186a31106002c00ac2d1117a0592006c1771505002e0058b1f0019003e329865109be1aa2006c8b3115a0034255801511062014498893e801b002c1d78005117622ac02388ad015d002e4568535026e000c004864b0d461d3c054800511762f8c00f80090006002c28c86a309c2220c26f8c4b0032302c00288bb17c61eac64f8a410aba2ac40658649115628cc2688a2b00d61ebc5e88cbf0dfa323c4598b0700aa24a4187809b0ffa00344ca855b1342023c29480890ff232dc5be8ad516ba305401c888b07f2003a00fc8ab030e09a4027847d022224dc0e8828d13f630ac5d6400f95622ccc0168ac100d100360358b110046221c57885e6801722b4455800b001a22dc00f800f004d007e00180091106137c00f401b8a0a089200cc009000a22ec00186a31156192c44180a9115a14d414b85c507da006c00180090d461d3c16f800511760fb4455864b110602a445685350016061c08c800d116e06d405c803d01ba00d404582bd1122084400c400b915a220c00180091166137c00588b7003f138418780a28037)) (q (ReplayFast.packedGroup 3 0x22ec1ce83070b8a003c000850500ca2bd2000c0031156061c1ce8a83000225d40438c568023002c00680030012001c456801303460124067400d8016002400388b3001a22b4007c00310c61a8c009800f09562fc40d18a830e9e188c420832d05861e0450c80b70d9a1b3c040847e801b22b44558007000622cc005839d001212ac0068076800f22b400583a50012001445d80030d462f8c45580a909be13845f48007023207b41fe8a5d155e0d542f9828d0139001e00580090026000c3a7800511761a8c5f1800716721464520855d115628cc2688a2b0dbe19241488ab100d6015404d8bd11106137c2708be9003a) (ReplayFast.packedGroup 1 0x191621d4c45788b509b622b400588ab001200444418003080a22dc4178007126202a40068187000a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 11, ReplayFast.get4 done.1 0] = [0x80008000000000400000400000000000000000000000410100000000000, 0x80008008000000440000800000000000080008000000410100000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x80008000000000400000400000000000000000000000410100000000000, 0x80008008000000440000800000000000080008000000410100000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 11
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008000000000400000400000000000000000000000410100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80008000000000400000400000000000000000000000410100000000000 (by simp)
  refine peel_all [44, 52, 58, 154, 178, 219, 235] 0x80008000000000400000400000000000000000000000410100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008008000000440000800000000000080008000000410100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80008008000000440000800000000000080008000000410100000000000 (by simp)
  refine peel_all [44, 52, 58, 87, 103, 155, 174, 178, 207, 219, 235] 0x80008008000000440000800000000000080008000000410100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
