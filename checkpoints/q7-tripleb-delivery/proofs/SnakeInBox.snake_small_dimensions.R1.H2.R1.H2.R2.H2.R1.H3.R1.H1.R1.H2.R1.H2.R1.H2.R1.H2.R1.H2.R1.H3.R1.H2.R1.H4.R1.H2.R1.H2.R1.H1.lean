import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x130830)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe45c1380)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b817) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xf25dd256)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbc5712e0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x126e46274)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x106e06262)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4b88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xea5cd252)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb355f2bc)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x20220438841) (leaf 0x11f637270)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2dc4f897)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x111e1c436)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc3d802fe)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcf597242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe75c7250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da394668ad)) (.fork (leaf 0x1722844c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xdcdb2362)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ba3344e88d)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1348b8)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5a034)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc05792f0)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13c848)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2b45288d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c416)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xee5d53a8)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10a175) (leaf 0x114e2226a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12f82e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xc758730c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3a473867)) (.fork (leaf 0x16625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe65c5250)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de39c678c7)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13783e)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10de14426)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x128e4a276)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd4da2246)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc5588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x108e0a264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12a8a4)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12163b272)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11f88e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x130e5a27a)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd159b244)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x14227c1081f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x105603262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x129822)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1388c0)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3345686d)) (.fork (leaf 0x13e2744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12689c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de33c5788f)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x73066)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11e88c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x12ce52278)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf05d9256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x125643274)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2ec568ab)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13683c)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xff5f725e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x120890)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3a4738a7)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15229c52889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x101dfc260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1288a0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da394668c5)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11862926c)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239454869)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdb5af24a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x10d613424)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x13b8c6)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123896)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x10216d) (leaf 0x132834)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x17e2844f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xeb5cf252)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xb4561234)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x139842)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x1762744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x14227c4e89b)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1358ba)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc4d82302)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x12fe5827a)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122894)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x131832)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111f7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe7dc8250)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728e3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x104a07) (leaf 0x11c63126e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17e2bc4f88f)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619268)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf75e725a)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc157b2f4)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12b826)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13a8c4)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11562326a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfedf625e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xc8589310)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13625c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744681d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe6dc6250)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c678cb)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x11a62d26e)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdc5b1360)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10e615428)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4f01e)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbf57723a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x129e4c276)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a815) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10960b414)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1be2fc4f897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xed5d3254)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xb6565234)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12781e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da394568a5)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11462126a)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfc5f13e0)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13e84c)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105e04406)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe95cb252)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba3544e895)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11161b434)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x79072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f23c)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x12de54278)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd95ab248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10c611266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023f478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba56d236)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xffdf83ee)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xca58d240)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x16228448889) (leaf 0x134e6227c)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3a4738c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1308b0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x128820)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1ba354668c5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12589a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x10416f) (leaf 0x10d613266)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12c828)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13b846)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x123816)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x107607262)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xeadce252)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x11a804)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x20220430841) (leaf 0x11fe38270)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb836e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee35c5b897)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13583a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4581300)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x12f65727a)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x16626c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122814)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722c454889) (leaf 0x153876))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e003fe)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1101f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe75c738c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x102a03) (leaf 0x11be3026e)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3946686d)) (.fork (leaf 0x1b22844c889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3345688d)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10fe18268)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13c8c8)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10a60d264)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xeedd63aa)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13a844)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c578a7)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x114e22442)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfe5f525e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xc7d8830e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c63867)) (.fork (leaf 0x1a625449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a453889) (leaf 0x152874))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744a81d) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5388)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1a233c668cb)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1378be)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdc5b124a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10e615266)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1422744c821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11d88a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x12964b276)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd55a3246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10960b264)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1121fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xecdd2254)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762744d81b) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba372)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc658523e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13165b27a)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd1d9c244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1298a2)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb1d5c2b6)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdedb624c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17a2d44e895)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7506a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf8dea25a)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc2d7e23c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x12d653278)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x133836)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc78881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb9d6c236)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x125643484)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe3dc024e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2ec578ab)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x1368bc)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a473867)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121892)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe5dc4250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdbdb024a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x10de14266)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbdd742e6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128649276)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd45a1246)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc558a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1328b4)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x10f1fb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a824)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4d62234)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1398c2)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62744d88b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c4f89b)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x11361f26a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f80e)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd0d9a244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1422741081d)) (.fork (leaf 0x1d22e454889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1318b2)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe7dc838e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x138840)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12681c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1be33c4f88f)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x72064)) (.fork (leaf 0x1c629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf7de825a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e80c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12c651278)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12b8a6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x15226444809) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc568ab)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x115623444)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfedf63ea)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x120810)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c71867)) (.fork (leaf 0x16625c49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429843) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe6dc638a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x11ae2e26e)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdcdb224a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x17a2b44e88d)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134838)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd5da4346)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xea1942a845)) (.fork (leaf 0x17a2b45588d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c264)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xeddd4254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12789e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3945a8a5)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x102175) (leaf 0x114621440)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf225c)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc758723e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd259d338)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x106605262)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe9dcc252)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x11ee36270)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2744d81b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b736c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3545a895)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x111e1c268)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc357f2fc)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13d84a)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x13623445883) (leaf 0x126645274)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcad8e240)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a784ce9d15913c1e74e8ac69d533aa45604f059d522afa781cea915793c067548aba9dff3aa455c4e9b9d362a9277ece9b15453bee74d8aa09df33a6c54f4ef79d362a7277acebf15293bce7538a3c9de33a9c51d4eef9d4e28e2776cea7146d3bae7598a1a9d5b3ab45054ee99d5a2822757ceaf13f93a8e75789fa9d7327b475c8ea313bd3b9e75c89da9dcb231c0884ee3918603fa770c8c700e13b7e3cc898d0f393b76466806d1db70aac0654ed983ae0c5276bc56112b2157a76ac4f70abd3b4e2b284e70a753b4646b8663105e1fd2767c663105e1a42766ce7f08461c5c20b4ecb819e2332764cbc30cf62f12763cba51d062e9a762caa709de2aa2761c5cb0b9a173c2e88e7b0e0e1c244744ec180b2015a74fca13142a3a6621688d09d372a647408a9a9d532ad42818ab69d4b2b445698ea18a42233a74ecac31d122b12755c46b0142234a75eca851506295c48b8a589d6f29b40628a6e9d7f3afc53f8a6d14de3ac475f8eb51d4e29fc75b8a2d147a293c75f8ea71d6629fc75b8a8114ca299c52b8a59149628ec75e8a2a9d63290448a8a429d6f29bc5368a231212289275fcebf1d6e3a9c51f8eb514623ac45108ead14223aac74e8ea11d4a3aa474d8e991a9635244d04e999d3226ba74dce9b13793aa675489c69d4b3a944ea4ea19d42279274ece9d13e93aae7558a029d6f3a9c75a8eb31d5a3abc5298a551482290c51e8a2d145e288c5128a1d141627f475b8ea31d3e27744ef89d9139a37344e54eb793da279c4f480c71d6d3afe7538eb51d6629a45358a5714b23aec5278a3d145e3af650d8a131206285275dca5914ae29044888a429d733ae44e48e7d13953ae674f89cc9d6f129c4664ea794663a1c51a4eb59d663ac450f4eb39d663ad47538ea31d3e27bc4f889e913ba277c4ec89cd1b96272a75aceaf13fd3ace7568a0c9d633ac47578eab14013ac67568a0e9d5f27dc74289f89d5b281473f8a069d573a7475389f29d3b3a8474e89e29d433a9475089d29d4b3aa475289c49d533aa47558d491a8e267a755ce9913593aa674d89ba9d4f3a7475189e09d3b3a8474e89d09d433a9475089c29d4b3a947538d471a8a2672753ce9913553a9674d89b89d473a7474f89ce9d3b3a8474e89c09d433a847518d451a86266a751ce9913513a8674d89b69d3f3a744df8e9f1d42350469f89969d433a644d24e9f9d3626ca74ece9d1d3e350c6a089989d3f3a644d34e9d936a3a6e46389b09d33230c4d14e97801225340054e958012252c0054e93801225240054e918012251c0054e8f801225140054e8d801224ac0054e8b800a23e40034e89800a23dc0034e87800a23d40034e85800a23cc0034e83800223c40014e81800223bc0014e7f800223b40014e7d800223ac0014e7b919223144724e79918e230c4714e77918a23244704e759186231c46f4e73801623040044e71801622fc0044e6f801622f40044e6d801622ec0044e6b916e002a734c8b50015399e459800a9ccb22bc0054e63915a002a730c89d0015397e44d800a9cbb22640054e5b90da002a72cc7d70015395e3ea800a9cab1f4c0054e538fa2002a728c68f000d393e34680069c9b1a2c0034e4b8d12001a724c687000d391e34280069c8b1a0c0034e438d02001a720c67f000d38fe33e80069c7b19440014e3b8c9e000a71cc64d000538de32580029c6b19240014e338c8e000a718c645000538be321800a9c5b19040054e2b8c7e002a714c517000d389e28a80069c4b144c0034e238a22001a710c50f000d387e28680069c3b142c0034e1b8a12001a70cc507000d385e28280069c2b13640014e1389ae000a708c4d50005383e26980029c1b11540034e0b88a6001a704c451000d381e22780069c0b11340034e038896001a700c449000d37fe22380069bfb11140034dfb8886001a6fcc415000537de20980029beb10440014df3881e000a6f8c40d000537be20580029bdb10240014deb880e000a6f4c4050005379e20080069bcb0ffc0034de387fa001a6f0c3fb000d377e1fc80069bbb0fdc0034ddb87ea001a6ecc3f3000d375e1f880069bab0fbc0034dd3878a000a6e8c3c30005373e1e080029b9b0efc0014dcb877a000a6e4c007077600126e3c007077200126e2c007076e00126e1c007076a00126e0c007076600126dfc007076200126dec003075e00026ddc003075a00026dcc003075600026dbc003075200026dac003074e00026d9c003074a00026d8c0090746002a6d7c0090742002a6d6c009073e002a6d5c009073a002a6d4c3970011369e1c880089b4b0e3c0044da3871a00226d0c38b0011367e1a380089b3b0d140044d9b83a200126ccc1cf0009365e0d680009b2b06ac0004d93835200026c8c1a70001363e0d280089b1b068c0044d8b822e00126c4c1150009361e07b80009b0b03d40004d8380fe00126c0c07d000935fe03d80049afb01e40024d7b80ee00126bcc075000935de02a80009aeb014c0004d7380a200026b8c04d000935be02580049adb01240024d6b805200026b4c0270001359e01280009acb008c0004d63804200026b0c01f0001357e002801d000d3576002801b000d356e0028019000d356600080170005355e00080150005355600080130005354e000801100053546000800f0005353e000800d0005) (ReplayFast.packedGroup 6 0x335c17a8cd8a097156c70c8de71cf541264668e011c1612ca823d0410bba3e1a822c73511a9410e2d188d09c33155c70c855aa083177c2f18f44a07f18d427d8556a07b319c6348fdf0ede235276cc8db065e3b6281dc365205e235a81cc35311b9366612c8d9904bd40de0e582dca06b14dc4675033914223a2818ce171c3e1562817c87d11a140b646684b5204a40ae2608e7a9ccb12644654e2f85d60bb473c4e579cae38bc73288e8a05302340478e74a04f1c143858e7aa04b233425a8dfd0961408e39b88d4a0431fc446b501f899a133c474501d906220b4415882f1cf6131c26488e8a037335c4198cd8a0333cdc12d90178eda1dc473d50158f3e25a43d05013863e236a808c8db062624dc188500f919a01ac04c80d0a01b23640e082eb20170b9448d82de9f8308447e050098f7e1f1c47450078b0a162c47450058d3239da71ace350d321e62801c50111b13da63b287631cf53ee6111821d08ba3f827facf450d7d3e465838b1a9ac71f243d14d618866170a6b3c6611cf5359606988cc9eff3dfc467802f005a232c6b780311d0a35946b38d611ac639f47c68f911eee3fd427388d09feb233c7c688cb1f223fd47dc88cf1f1a232c7c887b1119a035434a86bf1e8a3da421288d09ed3237446788cb09223db46fe8f6911a54006469851d0c0d3ee646588cf1f221ec47c68ff511963f8c7dc88d29fff236c1978fe89ffb1cfc46a4ffb90d23faa7fcc67910ca3dba7fbc8db06623fa27fac8cb0f62232c34a845d0d7e125425f8f449c6b38d471d86bc9f731a547b684691f713fce0b888d29fe30c1c4734fef904626244134fc79f8e233a7f6c4e309b53fae18788da9fd30c3c46d4fe799f63a4467e4fe5924a05c27f1c8cd032203527b8ce011ee13f8634a879e9fbf319c1378c689f03335c66c8839107639ea7bcc8cd033a03527bfc8cf1aca359c7c68f7f119e00b4465802f00623a1473e8f9111963de44684fdb9cf63e0e330873e9f7718d431c8eca9f1f233448280ce9ef31ec42128f789eff359c6b288cf1efe3e3c46d4f7f805a00c446788cb0f623dfc01688cb119e3eec30d88d09f77358c6b08d65005a00c46b7802f119e3eec7c1806f11961ec47ed8f8111a63a1473e8f6911b93dfe4668f7f0c3623427c6cf8f11b53e56037844111993e1661c8c4e9ed3233c7bb88cb0926118c7b488d70c723e1446a83630d2a12447ca86390a023e327cacf9511b13e0646988cb120a05444668f8102e13f766518e8f19493f5e68b8fd69fb700b40188f6d119d3e167bb8f851ec239dc27d8e110b8d3f6649e83549f7b3d8473b4fbb9f761f3c7de4fa59f4a34827ebcfa51a3d3ed67da88d49f8b20b441588e89f7b233c6b28d671f7a3e3c46d4fcd88ba12527decfbb0c6a00c401688cb1f7611040648fbd1f9a39f4742802f1f8a3f5c4658e0308ba12527ebcf7911a13f561b183569eeb209446c4e3d9c7a3dd27bcc41f1ef13f1624284891f8a255425c4fd3829a3f444684fcb837a3f2a7e8c5cd0b8d3f3e20f88d09f9b120c24384b69f9719ac46b4fc9919e14dc70f85349f7f3efc4674fc79c4a38842994fc5890a122425b4fa39f46233a7e1c459082d3f061b183509f7f389c71185329f7b3eec01688cb0062233c3d88f7f0c3623427ddc90711993ee624a86bf1c063d127dbc59509b53e864458fa09f6b08dc49782389f6714743128fb18ace157a7d7c5670ad623a27d6ccd705de33627d5c86b061d3ea637489590dcd3e9e35e898b0d753e9668d8e931a393e0e7c188ca9f373e6c4664fa39c2e38642994f99919a0fac7cc4fa18a0216f27cfc4ff11b13e76378884b0d7d3e6e258896509653e66466862f08b612c27bfcf7f11953e5e23184929f2b0dec10883569ebb234c0a18f669f071ec47c186131eb93e4e3e4879a9f23186c4684f8f90b20c427c6c8dd0d7e3ddc3768f8b0b8e16fc0a68e11111a0d3473b82111ec223527c5ce091c4239ea7c4c55712ee15627c2c8cb09223ddc7048e211e8a3e127c3c6ef0de223a27c2ce7b0cc21aea7c1c8d3119605cc7658f818c463dfe249896509213df633d88d89ef7382c73d4f79919e3ddc27084e71cee39ec34c86550d793dde467853512ee14ca7bace131ced3dce33986de9ee3394473d4f6f8dc2262c36f4f6d9196184c7ae4f6b82e6234a79ccf3911a93da62718e770d26197435e4f6782de234a7b2c2e112660b8a7b1c35111b93d863498f5f8cb61af27aec8cb0f6211a42494f5b83b2074c73a4f599cf63d1433686e69eaf017421788d49e67078c7994f5586620ccc2ab4f53919e0f542b4853c9ea3043c16e4f4f8afa160c79b4f4d84da09a473c4f4b8bb63d127a4c6170c3a23a27a3c6e313121b9a7a2c6f30dda39ea7a1c8d3029204940b74f4187aa1bcc3604f3f892e232a79ec37d06993cde3ad8f369e7708941138e749e73392439d8f378ebe39ea79ac49b11953cce0ee8e749e6315844b9855a9e5f0df41bf85c29e5b10bc21588cb017e3cae06c8f2981b639e2793c87f06a93c961c0834c9e471c3c3888e769e430d3478fc221043e39d2724c8d50e6e392439d4f1d86ce169278dc8cb0532017405b4f198432085c73a4f179a7a3532763cec717613c567638bae9e273b1c5d64f119d8e2eaa787cec717513a7674e8ace9e1b3a745664f0b9d3a)) (q (ReplayFast.packedGroup 6 0x46c08480f8a15b319c634903d21594686741869d0cea194a8cfce7f083a105a834c8d50ece41a2832c56520c9467646c85b50b62207a852c8d906f64292835ce8320d5419e467856920cd466e73f808300d2015a8ccc8dd06c60d5a80ec8dd04220d8c1ab4fc19f8223727f6ce811fd9407e415882d203e40728cbce83036e06ba8cace810232042c07c4fc39cfe3f0a7e9c1431fa53b4e76988cea32723741118f249d9f3a2c7674f3d9e7a237284ed09d11b5464612f893304c1463e23e85971d9935ee6bd8d8304b94636131890704b9462e465849512ba3cd28c4c79912ce1e828c3c8d31fe6247c0ba518591a216b44af85aaa3070d5c46e4f8f9f1e35928c0ce87010145fe1aa88dca2fb0d3446e517b86ae23728bcc2dd11b145de2d488d0a2eb169c46851738b5a23428b8c53d119d45be11988d4a2db3a0c3294e919d2221ba8b5c7f311ad45a641088d8a2cf20a446c4e939d26227a8b2ce8b0d21458e40f88d8a2c3209c46c515f9d2a0e628aec0bb1195456e24988caa2b312444655157892a232a8aac5ff11a5454e7438456a2a31cf446a514f8e722352772c5031dc93b867ca8ee0a29b3a0c0d7514b8e7623528a4ce850805451e74787d8a28b0b3446b51439d0203e28a0c23111a944fe11a88d4a27b08dc46a513b8476235289cce8f056544de11c88d4a26b3a2428c51339cfe015a898c0bf119544be05b88caa25b02e4465512b817a232a894ce7d0055449e16988d6a24b0b4446b5123859e235a890c2e511b1447e17188d8a23b0b8446c511b9d0a013a88cc31311b5445e18888daa22b3a0426d5113862a236a888c7f511ad443e3fb88d6a21b14e4467510b8a66233a884c53b119d441e29a88cea20b1fe446b51039d2a22c274bce971171440630288d2a1ff169446850fd8fde235a87dc0cd119943e606588cca1ef0d3c46e50f582ea234a879c17711a543c60b988d2a1df12dc46650ed9cfe105a875c4bb119943a625888cca1cf12e446650e589662332871c60711a5438625a88cca1bf180446950db8bfa234a86ece970735422e17882f711cd3ac646b8851205e4082860c3d9119d3bee77d90c1151a2a3c5428a831d7a3ac48608a8d1d7a2a0c5428a8f098623345378a7314ba422c5208eab14853ac646580e1119a29b45398a5d21163ab6520847b148543068608ead14de29b47588ead14da437486090db2116297c5228eed20ee3a7c7748ea3210e3b9c4eb88fd13b143767568a6d2182232c52c8a5d21b6422a758ca5714ba3ac484550db9482022c52150d9832205e27b4cc671ed231a286bc8d30bfe25ec30150d583ce07ac73a50d3813a025c73a50d19196183c2158f3ea19f2c042b68b02a19b1f2434a86e6a1973a5c1cd50c981a22332863ce7d0d2e0fa41e34ed58aca3b5270ccf311c3215a473d50c58626236a843d08713d53ab67568a76a07740ec68850c3a076343a860cead14f13a7e74f8a16a0ef41dc51350bf91a210a485ec8d10b9e16a285dcc15040e305a85ccb4f0ba62d4285bc8d10b9a139c2d650b598ce1d8463450b39716423c5c450b196b62d3c4948b50a15f305437a8c16a15b1da447450ab8c5e17f2854c60d0bfd429e433833311b142960e582e4a147043c17150a186624272831cf4520c639ea84fc09f02f142761898935061d426e3ae875911d1426638990979e7a237284ac42b085e232c05f88fb0175424e46b81bb06c60b32848c3cf0d79423e31988d3033618f4466508d8296052473a4ef5887e12c275bc5010aad3aee13e876111a93a9e46b831d05993ad616f88d89d6739f41e34ebf91a216b44b785a89de313942d24ef389f217342e04e9b8e2e1c5473b4ea9919a3b2c48380d49d3b09ac13388e69d731e6c4c88796a113422475c8e9d1d523bf45598e9b1de63bc475f8eb31d6a3a9c54a8a83152e290475d8eb7148629045428a8314262854054848111953ade50d8a2f1d6e290c5208a851506288c51280c3093e233275bca3d145628ec5288a651d6e29ea778cef114963bd475e8a609de73bd475e8ef314ca29f475f8a969d733a9456e508995be2bba757cea515b53bf677e8eaf1d5a29f48448ef314cd3abe5498ead14ee29b45378a91150a24645414eada112298c5308ebb21173bbc52350899dde3bc45264eef9dde42248458ead1d5e421c75c508b9d3e2862844d0771451421e4f383ed13d13a365cb8e8d173142165e88e8b17a5420e5ef86a117c1420684088cd19320abc64b5081992e1f3c64c507fa0fe235c676885319d541fe675901319d940ee46e8d0d2076342a775cd2d1d2a34ba83ecd351d2e34da779cef114a23bcc83b8eb514593bc6778907d1d3e3baa83ed07714553a7e50988d1142a3a7c7ab88ca9d932f1476488d9039a2f0a83dc4ed0b4941e6280862b0b8941de5118f95144941d65418a8509a2132c73d5073981e308c6128c15182e302449c8c00a0e3235410781b5047541be1eb87b11f4d41b67438e78a0d7070c0f381aea0d3199439f506787a214f2832c4f70ab9391646b8e451c7e1fba831c6610d89418635f86c507aa38fc73d505fa0760d5a82ec5cf0b9a3d1282bce8303b6415a82dc6fd11d1416636f86e907c2413c73d86f911d1413e37b904ea0af06dc0d750558b562342829c4ed0b55414666b830119b1413e37d8e7aa09b) (ReplayFast.packedGroup 6 0x3f6e46a8f391e6e10a47ed529587a6130473252939e6e39ec3309150a5232354333887b20454a0e94188daa51f0f5c42886bca51b0ca418b528b91961ee41eb9289919610ac30d915aa50f236c08f8fe8a50b234c0bd818721e14a0e08f83391fd13f4e27a8fd2a50339ec7278e4721f940be43f902f11a949fe46a8429249149f66f28de122ad49ee87f8e0520a9441646b922f220949e63069000a4ef18349288608a4eb1ea43da8fc4a4e7429c19c86dea4e3378c885526f9cee4954759526d828e0514909526b8b8a170c27a84331e8949a6275884521f9499e27c85c4a4cb1834931c51d0c114986853832f0dbd497e33290fca4233d142eb9210a4bb03cc07888e6a4b710cc25f84bca4b3219475b5257879a3aca92ac5290a4e39da929c2a501120a12825d02521c237949174fef9fde2362720c6df0dc6390482552518a4a148c73b524f879e3aca926c8d5084621ec924524b91ae21ec333916a9fdb148c7f6524991aa199c90552479196109c25f8f3e9fa313e47e852459cf63d1433786e8a20b235c882910f0cc613ac73d5243a21e392c8105241a0ba3d1491fc4eb22e948f63ed87dd1ced48ee32e916ca473235421491771c1a452a91bc11f119e183475090e2a46b0c7491452338866173c918c5c712ea170a8d0c65b234148ae3ed922aa45f20bc4188e7aa45b3a64465522b8cbe4682914d1171242444a913c1b5229948960e4914c9fab3f5446e52239b0a45f2910c8dd070245f490fc147028a39d290ec1b92299486e04f82a50509402e80588d8a05f40bc1b588d6a43300cc0909128a42f11bc8765215853a1eec46a521383da07bc73a52119f0e17547a2520f8ce645b2906cc7318ea3f7c62d8c3d188d482e46a87ab20454826469851d0c1a440286dc8d30a5211fc86d5207863a3b62896c8d905d20ddc8905131919644c4480912ca40b23641c2810d22f1480e02d915c9d3f32c46478e9ea40331ac63e51ffa36631728fecc4318b947ee6218c56a3f3306c61851f7a10630128facbf1180942165f88c0a9d1b3a3484251f396aa2da28d4cb5516dd46be8438b3ea3632cac59f4f0f96562d1277bcef716353a967528afa9e172b9457d4f119d4a2bd28dacae515e946e68db91b918d946de8d991b718b146ce8d991b5188946ce85991b3186542ce76490b318393b268418ec9180d420e8418f111e163c3c5dd5083a1062fca788d1ad1e2246c45c051ada35a46bc5b551ada35646b45ab51aba10e46ac5a05087a10e46a459650879dee421c58e4ef79dfe3bdc5844eff9d4a3bfc57b4ec19cfe355478c8ec09d4b3c1c7528ae6a153047c46981232152233a8f8cd511a9e39f40218f5b00553ede29387dd1d0213f42728fb69d2b187474a87b710ae21e445851ef912e22528f6c8a9112547ae1588072a0770e240304eeb872a0d0a83fc39306dd3bbe1c983249df73bec77750779df629cc83b907f15153c1e77d8f071dd629d27f3cfe7207546ee7f391baa10342048dd51e999aa33828f3ccd319c1479666a8cdea3c7334c66f51e1996e331a8efccb7198947766438ea2a3b7319463c51d998c631e28ebcc6518ed47566318c76a3a730e462851d19876313a8e7cc11184d47366098c26a397304c61451c99df22ff2763cb751d8d471e5bb8ec6a38b2d345af51c396962d7a8e0cb4d16c13bf65918b36a11342245894eef94e63c1a77dcefb1dde292277dca4514bd3c5e6928f169e0b348c78b4f0d9a4a34a2757cd231a5146fe8df8afca11346fc8448afe9e133c2457451bfa37e3abc7868f051df63bf455851bf9e122bb28decf0915d53c5e6938f169f4b34647d2503b9a1240ea8ddcd072075430e68290c29fcf33a47f3508199ce3f9a773cce51dcd3a8e64a8ea29dd3324c7744fdd99223f748408c9c9fbb3f7465451b998aa46de62091b5985e46ce60c90b398063b268418bee9df32f0477c4f01977e3c02781cbbd1e0542165dc8f0aa1073c3c8419085176e3b245e35085a10a2f52841d08317c53b1e5c38ec69e2b2e1478a4f1397063c4a746cb7f1e213c3e8d88f0f1d1a2df48598b8c9d1b3a345cd51b196ce46be5a991ad967a46ae59491a99632421e5828ef795e63bfe7528ae29e0f2a2483b4ea5a0fe3a947838eff15562a1c77b4ea59d4a2b5283fca711dd7291452d4eed93b23bb283ec9d71dd93c5e78b907d1dd634ca83ed07d1a753c5e78b907f1dd634c283fd07d1a713f9e7f38cf920fe33c27f3cfe71a013b9e7738cf720fe33ba773cfe719fd3a8e751908119413a8e7ee8cac9dd33ba48408c9e9dd33f746554e9f9d3e420464d4e9f9fba329a77ccef91d3e3b245e74e9fa10a2f7277cd08317d53c067808ef91d922f3277cd08517b53c068418be89e073c0c7808ec917953c068428bd89e07420c5f34f0b9e163c0c7648bc89e0742145eb4f0ba1062f92763cec71e1642cc5ca4f0b9d1a2e8a78acf151e1642cc5c94f0b9d1a2e82789cf131e1642cc5c84f0b9d1a2e7a788cf111e1642cc5c74f0b9d1a2e72784cf091e163bec5578f029e133a9456c5077a0ee3c247808ef9155941de7528ad69ddb3bb483b8e9f1dd23a8c7739086a34f13c4468505b99e6429c67a504f8f9e0abc46650598b96173c2e885cd20b219bc73d83e10dc6413c82d4f2191ba0dec79051a591ba0e0479051a39d02))) (q (q (ReplayFast.packedGroup 6 0x41f47629315216630c2788d07d1d8a3c428d6cec520fa46b277bcec520fa3bda77fcec520fa3bfa783cec520fa3c1a77dcec520fa3bea843cec520fa421c5a24efda76e3bf28ffcec5262a41f48ff5081a0b642027f3d05b1fcd46ee82d91ba9dcf416c77351e1995e47828efccaf23bd3ba690a8ee89d4748546448ea2a7f732bc65953f9995e32d27e5c6691f9623529fbc10d22854fd60e48258a7e7046408e8e74a15742ac46953f18cb6408a9f7c125024e39d29f6c8cd1b860f7c81653dd919e419c1e8856927b94fae2f285e11cf54fa6468858d27cf173c75f53e591b239ec917866f1ee93b2e46682ab21923b2c03580431ce94f8e4338fe89efb07347be532d8cea4cb28a7d14f1306452a9f0c8cd011243229efc8cf22e24f764b69034a7b7236c19c81211fd14e263d69388a7b30fac43286de9eaf3d5c46853d783b6078473a53d5950a130c541534791aa30fc7ef9346a7a7234c08f818f21e54f4666d8cdd2036332c66653cf919e0f2c9e6c61b220d4f2e66b93a119b14f2683e8ec51dfe433c7c853c78f821e8a9e2d0bb18122fb45fa53b99f4a430c7eb93b8a78716fc4be85bc9d7b18b42cd8ebca7831a4c34b8e76a77f164c46853bd8b9e10cc2e0531790660bfc46c50898c1a23429dbcec515be4edc8444ec5919e3b14468505ba0b6236a98ad315262e235290acc8d191648549ddc7bd11954ee66958f16a76f3c248df5293a52623529dac471087243b29d9c32f062d4ec623a83e5249d4ebe8678ae0a75b23640e593ab865e45e29d4c17f1dda43fa9d3c8d508521dc482253a580763dfc89453a391ba0dec7ea53a1908a210c73d539f91a2173c83b8dfb0b854e7614a829b11cd4e6e7ca843f04b949a693488d6a7332a140708a82a72f1f24466539591ae198c3628e4f21f94e4e14582849bd737ac6e68e76a723024c0488798a71f11c423a8e76a61b4c3446a532b8f564caa9c6c88f22f54e2e8778dd721d14a5646584c107a64a544ad9156a56310cc9585295a52a232a875c8cd097e10cc87553898856408a74cce9908563ed29c3ce4d1c8e453a9c2d37b12b648fa9c1c8cd1cf60f848165381919a12fc21990eea6ff3dfc01c9128a6fb0cc418b4fc388723f0a91fc8d10b9a48fa9bdc8d10b9a13ac82a501390a6404a9bcc8cf10a213b47bb5013a026235a9bbc6190c423e1a9bac1b926e14dce35f8e470d79388687f8e2122ed4aae468861b25554dc60e2914ca6df37946f09158a6db19d473b536b8aca13dc2ac536986e60d6c1ac5305a6a24c129b3c19511994d962b284f50ac14b5e7a292d71cf54d8e2b284f51dad4c2e7a2930aa5a330d46268c5f25a14d867a28e7b0cc61b12981c4f526054c2698486c4a6bf429c371535d8de64c7a9adc8cf0aca139c769895322e138269a88e0920ed4d6618c88e6a5c7234c0c792e29c1337fc70490e4a6af159473d535599a247a4965935399b633747d68cc919994d467018dfb21c94d3e46c810705da3d929a6cb4f0bb22d429a5c8d10b9e10a483b534991a2185c2e59184a68f311c9a2cc5b18dd41de468917512d645da6b0cf4520ba358275ec4390b793bee77d8ebd20ed4d0e161911e9ddb4bfc468507da0fa43047764d6f97ea30226bdcb010b022c0a8aed15d225e35ec6b78e78a683335c4228cd8a67f319c13c8c68a67b0e140e582591286099299dccbd19994ce6466806d21f14c3e75b8501261d4cde5938b2ea66b35946cc8f2a9c0b06547b5501798ce405c6344e0d9c1a38148a553338b86386c2de53319ffa381c811532f839245e2996c65b22d94cae3349296a65304fc0a08e74a64f4c440c48f6aa64b1fa487f53238dc6261c372532187c21b8a98fc3d510b24ae298ec4e11ced4be646885cd25f14c6e580857316054c6646c8ccb1f5a478c6678cdb25954c5e5d98fcb17694856645921519194c565d9866917694c4e33387faa62305f40bd88e6a61f37642af52d1a3b648348ee8c8323be3ba496852ed8b964bb297ad2f511b14c3633086c51c9a3ff2985ce7b20c61984984c9530d854c1e1f588cca60b41248a553038aca15842ac8ea11f554c06275883121f9499e2e69266a5ff13b446752fd919e05fc82988d0a5f73d5c215912ea5f323440bf905509ce233a97bca85150603b40778e78a5eb07248054e239c464152977d2ef11994bce19d90dca5e339ec79b866d0ead4bbe0ca90f8a5db174447452eb98be31ca974cc7319054b9e46d81e925054b96469819525c7047c7b352e1865e444a96fc1c722994b760c88f5ca5b73d1473d92d98cda1ba296bc6630d814b568838ddf22114b4e4b59034a5a3478c65a92cb259f3304966cccf19b53aee75d8e78a59742047738fa521863abc7eb8f04a5930f5446752c789da442a962cddb1bca4392961c143253a258c7e952c18b9e39ea95fc19711cd4af628d851f1ced4aee5978b42a45348a446d50618de636fc6e08fa907c61b8c4359113119e216483052b98d7e260c36052b7884643b295ac8db06624a1a959c3eb1ff14ac62e785c2a55f10a43a052ad9c2e4612955c4e721fd4aa62e784370b854a9e46687cd119a10fc1f590e8a54b232c1e986bf24fa37944ad8e64a547107c87652a187aa1afc6f39034a53f0f24759529d89ea17342e2529b9c5238742e252998cce4a5e35e8de10d89) (ReplayFast.packedGroup 6 0x13a488455159c164562a89c65d251d399673288ca9e0718d475b4e65884e12fc73250f391a63fcc48990f2a38321c474951c5a38a47045a78b51168e24a459d53f986c6460a8abd1571c06456a908d2331e8e3d1490884f90b8a20444068f6ea483490446851dda3ba4fe2751cea327f1477e75191de9e273c4c78151e1a37e2c429fcd3f923c154469fc8cc29df33f746358c809e033c0498a8ef917fd543e7808bfaa7f73c045fc4fdd9fba4fea774cc851dd1534605194d0aa1b3f7c46a90170af215d4856550ba846117c4665509a84611ec4665507919e187c4685505a84611e4466528191a2235c46784ed10aa49ec88490551bce389494054dfa426537aa39d0d528e639d2961d3bf258548e691c88d0a9cb1ee4a7254c9a99223429d8c51f2761540e0bf8eed22114fb66e093ecaa0321ac889532d8d264cb29c2d38511a153fe93c88d2a42f165c2119216a3431c548d0521983c64862a7ec1c9243948d646d81df2469428e46c837d21453b066a78ec0a9f740bc1b6546d83ba502a863c3cf218d413666b8cd9209a51b2a19c30b286553e610781b920d551d6a3a88d2a29f453c46a54f78b22106c21890eca0af086c0e49056a9eb16542708523222948ae38a922aa40f481c46d54f3a77e3a842f88f66a9e33d5c461805e9e1746f478554efa11e18b48785203a406232aa76c8cd00c64322a3dc59128f553ae8478191278553a64668d65122643eaa72c42b29c9539e1e986c2a9cb199c43d8740a9c7138487f54e1866a4c42a6fc6a10f561e7aa6ec79f202a3dac23680931195536e46d8f3329b30c7488b54d799063ba2a6ac3eb0aad534e0229128a257232c019912aa9a3029473a54cf89ca4452a66c5690ab9532e6f18dd70ac1532626e85cd22e55246468949121fd4ea6468861f09da52449d454c7911e460aa3dc42328f5531615382849d57025404d8e74a847508c75588caa987199c94754c1919a432447f8d64a97f47748ef54bda0362362a5dc7ad11a952e663794b7a7f631fc7ee54b5907a3362803cb01200e2c0aa59c8cb1e7e253c73253578ad24d5aa58c59b0b3239daa57ce271cf5357e6af8d5d150a2a0c97b80e711964f5446654a1a9461e643d694a0a95b528c76f87ab2941455686f898122a94ba662f92e91dd152ae7d68f8111b152a660a86f5182d529e6ed8e7a9d3f305449c8c16a403480474f54a38e32528aa52ceb92947084446a54a184222352802c69b2009527e46e90f7127e45faa4ec7c929370fac37152d98f824b62a4cc8cd0f9243a2a4bc5c312e21702817d02f11a15006a00846d14863bec5378a6d27aa021c52b8f06a803232c52c942314865002a4ac8cd03224322a49c463083e1644a3d549192fa410aa47cb3b21722d0c5ac53cd919e0f5c9e6548d91b20cc488e8933223d522e4658a592801522677392cfa7f24b3aa43ccdb1dcd52163e488cca7134e2446a548391a2186c85b54818aca13d42af547f91a2173483b547d8e361c7473b547b8e3a10f48765479842e06d40e99370a8ef049c6a781e3006651c2845c0dd01be422c795535986364d62858cb5d21622cec5a15475a1e6243c7b354738386083c90e54719cea40a4894546f87d2147c759c3cb1d6551b617d88e6a18f147c863546b91961ec41eb9156a8d31eb43cc5467812a44ca7f8ccd719b241447f8546589de233a899c06b2265518e04180851ce950ce177830911b239e441c9432a8c331cc66d8c83199e3ba4a2fd3f919815176308884d2205516e496913ca23f2364198911ea8b30bf441988d8a8af11fc23e8e76a8ab43e448690faa87b234c23f943ca8a7234407e88cf28a3183487f51a791ae469c87e544f9efa4632a26c65f1ced512e12f893104b9512646a913b120244faa1ecdb71b6650f446954478c5a16f2a22c06d04bd510e2738e7aa883183c468522d8c1e10ac8ad4f579eae48b2a1fd3a11d0a39e286dd0db11a550f6306925122a950ee74282751cf150e60859178a86f1db473d5435a81e3592a19ce851cf550c633b916ca85f1f047fc542d88d21ec43cc542b8d3248eaa14d27b2741482690488d2a84f423c2e254258a3a44227b6c8cb07ae3db286dc62b21b548263159208a847022c23d88cca84342bc60f541f8d8a4a5c7268e7aa83b233406c806521914a3618c928ca83723740a18f24a833083404882a32725505e155941580da0962815c4bf2055439e46690e112c2439aa09c6950f621e6aa08c3eb21c1503e06e80df11cd50360829142a817083c0e492269b37366c73c5409919e0c7446b84ed10aa441aa03c62f24c9501646e8363069d500e145829d0d2a4052a00cefb1e0e4e6453653ff88e614941f3924ea6db4db47b752d191ae1974758514191aa450449d916ea5971f2423b8796a6ab3a2473d505b8112027c4658eab21c54f469e8905b26a94f4646b905b19a247a49e892caa42b416c90a8caf184a30dc60f92d0a633416c98c53fda0b64b2a8eed21523b93a7e65792151d3d3f7690a8fdca37b3b148de4e8da62a3a32841cec5262a41f48418c0a9e074c547814f01a62a3c028e4d31523913c267628f089d4b41f47628ea4a37f3b148df51b3a0fa4c5476291b318ad3b26762931520fa3b228fbd07d1d8a4c548fb51af9d8a41f48d751ab9d8a41f48d551b7a0fa4c5476291b6a167)) (q (ReplayFast.packedGroup 6 0x16dc8b14fd79e3e41aa861d0c31fad41ce46e835b06ea45faaecc35b06be239aa45c45d0f8a1e7a756cead291554d6a9a95d920e547a6aec91e8a7a35764a8893d1263255b2ae6d5352b9a3ab47ee560babb24f4290ad5352bb248529e4d5cd1d5a4f22841d5d926314ff6aec93fca3f354d48fc51bfab9a3ab48df9082a3a754d48e94f85aa6a3e12752cead1d4946cea9a8ead2b9a46fc8d951f79d5a57348fb51af9d5a57348d751ab9d5a57348d551b7aa6a573475691bf236d3c467568f10a35b3ab4ae691ac9def3ab4ae68ef69dff3ab477f4efb9d5a3bea7c8d5cd1f21421eae68ead210d3bf6ae68efca76f57349db8b23167147fea9a95cd1d5a46fc8ff4fa5abb23e927ebd5d91fad5826a9a8c34ac0f57345905605ab9a2c7ab01d535186d58063dc9290abff19bc92289570dc94dbe9b786e0abfb1f341f386deaab73afcaad55fb91ba0d6c1b9917aabf34dbc79b8e7b1c8e45427a5d12705aa45ea823d0471e963e1a894c037225157de46e917b124e43daafac45b20561272af9ce491f154b062e692c0aab745dc8c2902f2ab557c6a3290fea9db062c07194eca167040c8a14da391ae23741ad917b1b46449a764d5cd2a6a3ab476491f91d3e42ca9dcd5d923764ee2af7d2e31d0e4e826f6c8d511ae199c7088e771d3637b49244e119c22385481055edab5653faaf4c16b0122021c46687c911ba0decaf4917d11aa561c93c5407ab56501a8d4d1a91e2557ae3e49278abd323741bd821122f9579e46a88db22323fa484e90dd20261a849ac88d72a2e492433395752b51579646687c92821578e15490dcabc310e4ae355df857e0b9aaeed0252b15576e33395a89d3f3a7c60055d9abb22364689888d1a29576668983871a2942c65a490b0abaf234437686f31e8a10947c595d59e7e254479a4e239c52388aae9c3cb26393e2e87f8f8b22ed574646a870d0f5a452aae7c8d50cc256c2ae6cb15277e2c5aae5c8dd042a5012ae4d45f199d571e34e869f1ced56d66e38dc3245e20e446b831d2b69571646e83811f81570614c95c09d4f235c0dd8ea6a3e747cc74655c391ae06ec1b19126ab8300d40fd55bf88ce1a7ca3755bda7de445aaddc8650cde1a7c1f486e4ab7319bc37255b784c2242c13155b586c606ec89354239d5a233453793991dfd3c1e7568f0729153ab65208a431d5a508c46655b3a7f63032ad8c8d50f7210ac82255af86c65014493917aab5b2d942fa8b62ab5716542cb8e769e0f3c1c77d93d514dd56a646a87ab1ff9569e9df90f6a7631a6c9d855a5887e1d5aad1c8db063a444aa1cc8d9039650e2ad0c11b02423cea9aac2750eda4d52a0ac3852829505e0e58385282d567e1368065232146e67898b5916d941f62ea9134a62b096449d825a9d8b0fb402186e49b0345bc6c0913a9fbb46fc7ee8ec5262a41f48dc8c809e2746fc7894e8da37e3a3278ad1bf1e29471e8df91c69d8f46fc7634ec9a37e3b228fbd1bf23ed42ce8df90b2ab3b235c1b19126ab37072c7d45355a6aa39e29afc32f26bd5666466808701c24322acbc20f2b2b06fc8a65593863a0c5aac8c25f04ba413c7be86e8a3d3332446c9511199e4f448f48cbd27fa32ec80d8cdaab1f024404f88cb2a164a9aac6c8d9039642946c49178ab171f247204f639e3e3d8aac4c6350a0210cc9e1558784261c6446a5585851208341425583a0264dccac0c3d7119d55fe46587b907ae456a967c1e923a30ce47f5507397ea303c83991cb186e474462591d518be52fc63991e329ae4b3c9fe557da16a314a99bcb5b216242e499b557b91a241748c24f9f86f63e7aabcc8cd008e3aa27f2cf6b1fca509aabbd33f202e3a1471752b99e8a418c1ea92b8aaeb381c3958727283d4b8ea2c93171cf153361f194cca7d74fac46853d391a64f4c48792e2aae718aca588e7709f6171aab8cb010b122c0aab7cc150dfe305aab6ccb9197955ae28e88cea87f4c5ca1f54afa5aa52bc88452a7a54e18d446655698e5a1cac87e55678d3e0fa436f556591b2458c4ca9168a4f31eac34a9014a4131634469862b241225a493c556399ae336441d9432aac34184985555fa71e39dc34d879eaabb45c44a99108aab74514a32d46511a155663d59546aaaf0f8c2b4855aaaab3d5c8ba55539d1639eaaa8d3a1234d50fea2c943eaa9f3624890554d91ae3a9c18e8d8b9b16449aaa5c43b21d155261f28f02a7574eac46c55478f823f82813cc15204e305aaa2c4e70b9a159489a554391b20cf47a85247a8ea232a732c8cb1cca253c9235541854a0962a9fc8dd293e23448178363271154f626384cd1f0154ee467887b275154e644085d10b8146fe5bd950716f147868f091bf2a6e2be28dfd1bf161d54de5808b0312462bc2a9acc2d1856084c38c88d4a867335ca198cd8a4af119492b553391ae13b43339531a1fa2654810525f91ae21ec2e785cd245e497c73d55278c5618d4a9388d2aa5f378c73d538b887e4e2aa96c285051e0a1c4734f5191b20df47a84ec1a8c63b028b5c8d722d62614887552b88de11cc73b5529884243b2a93c09f1199549608f8178aa4742348a14fe591a63f947b554699d3651a2a90c211294651a446a551f910e3a5a96ed2dd11a55476446837b22c545b632d8e9b22d9546e1f58f02aa3331bc63890b518a647eaa8bc8cf0aca) (q (ReplayFast.packedGroup 6 0x311a9e8cc0d1846580c8ea93d0ae0f2a1492e8a82ae0b0dec8be53d19812581cb458c5f27a159e64688b25217259e2b79cbed2de55c0e6378ccf296e5442b80c7c124f15bfe0358d64adfb236444586792ac95bee1f68558adf33df4ab256f798c231cab7acf7d20155bce84290af2d15408e32d9022ab531eacad496f192be4542a94c4612a51474e66b943f19b13c065928ec8aa473564a91516d82924652760cd551aae3b026dec6991b7a45b2a3bcd531aa251da8e3d1c71e013b1e7638f00a393471c8e44f0d9d8e47227d2cfa51e193abe7d28eaeac07580c8e956efac063132b03d603189547868f096069e2b2dcc78a5605961a5812ac8c387111a2362955ce492555575eaeb88caabf357e446a55bdab7a236ab6fd6df11b95956b2a88d49f731ec47dc544ba89656429fcd3f911b9462e8c588caa15742ac4695663acc6233a907c70f241d585eb0b88caac675424b1955afab5e2372970d2e111b5560e18e9582a59f4b3c46d56edaa0e06029dac7172769533e3ee94ce9f87107c7e151f1810a47c2b00d60111a9565e0d89596a41348244694f659eca23629ffc69727fd3fb62cc87dd09fe3fb2a7ec20f29f93b8ea328ee2aadb55b49a356eb86060c1479553c78f564f1a9f0c8cd281e4f827d0c59b087a18ac7d04f1396e22db478a8f12a88f13fca23529f87b64a7a956ce1b2559586eb0d8cd8abab232c3dc922d079a56aaa23c43f288d407e465901f245e109caea5685ad0a335ab66c88b0c565b32b74c62b2dcf163430456e5910a591ab71cb59235153b6a7688ccadc3195c8a8522da45a232ab6fc3631e3257dab6ec4ff0b1e1702b6dc46308ce39dab6cc363293d5b5e21a9152adab1bcc1f186eaada7332446c88d71972406cb3552cda3c64b327c8cf911e1d5b463e09566ad9f222c21f86352d9b14049e15345a68a3ba2b65c13b02723aa2b64c0371cf158266109608ad8f234427590fd1c5245d2b62d08f2201420ea2f9082ad872fd4b4c56c1a1722d62b5fce9120115af67a2949c9f374634131939b209e3e6aa72d60112825392b5dca8501d22a0ab5cc2ab2d0d5ade3d287bf0f41408e817836320455ad679590c8ad67198437686c2ad6340bc1b195f2ad5f48cc9338e7aad5b258477956ab911a5aa2b3ad0af2ce95aa646e821d22f93b7676e88cca0db335c66c8f8106160c2483656a791a651d4878808f21195156a2a88ccacaf595c46656a5aa0e3fcab51c8dd028645f2a2ac06d033a51529f2cdc91b86371c9f256a1aa22333ab4fc2a303aa5962b4ed5072921533e2c794cead3719d49ec4ddd9bba456aa10d4212c115a66604968aad2f2a140798a82ac7758ec466569598ce31a4139827711cd485660090af24295a4e09c8af0a7a331cc62394d718b63a8ca5c93d0ad232dc478a568f99ae4b8c66c535584f24d52756cead23694fd61bd8e751e3e4fd2b46cb0b2c095a1e1109686a76b108c9da568b983e582276ec19d1db9467e218919ead131eaca2b8edeaa6b46d47c84f13a7f63c4ca9a53b58b224ed2b43c06b04b15a16b348cd8a26b13e441884eb0b9a44d2b41cf911661535631794d4ad033e448d8567f98ce31a499f9354acfb13e441d8feeacf72fdc60453558ee24d52b3cd1b123e559de60f9609188d59d66298b47266e2dc478a93fb16862d648e68c0d16da308c789960317ea474c90acc0924294ee6a2f8d03277159ce62d94b8ace32db4789566f9f222cc45a153b9999e336c77393b8acdb070c8a64e8da9a205e28d6d1ad1d1959ae8f1945f259b4b349fe566986120c2c73c566787a61afab32c62b26c5598e2b284e92219598610f9224acbf4efc9a5556d9892316ca8c956d18dd533e27f94ceacbb0194a6052198082021490c504789ce18347e49109079e3894ad59184a0834104823565b89ce46127ebcfd71ce947c601991f0acb3087414680910509595e0369454a3f321e443988e8a1bf493c73b52178876485a855c62f215625fc86f51f7a3ee3b248fc90bb17d938fe8fa91f89c87390c71f8ffcacab23442148e0d20ed594e2c785911ced59463af914eac9f19943fd564da8aa2332b25c8dd042a56ba83dc8d110f641ea6c6cf671b1a3fcab24c25322f9591e3188e969bc7378c8ac5645a77e3d9a955c8d10c364aac91c8e7aa1df23343e6843f21dd462e1e884c12315590e10e828d24a557c627d91149c333b5473d83df1c3144968939125205e57c2b20c8d3013e4b92792c21d1e4958fe467856509ce45c2822c667208954a62cd9528ac7b423ca3a5639ac722342a90c21d2a4158eea078ea8ac7321ecb1bc4ed292158d6467856907a240d2b19c46908ba4b74466562992ea58a2b18c7c90f3d37766ee8f3e9de310ac43d8ef0ac5f23741bd92252c5b42348be5529887a54a2907c65f241d58062159600ac57319c13a8c68ac53370c6e39622ac4f4e049c156259b864e0aa1dcc6718d24cfca1d9016ac47236491791671fde19bc27c8e7aa25313e47f755ffabfe39ea7bfcf7f225158868fb91f89f731f247dc561f98ce09cc634561d9bae4562b0dc835106e23a2b0cc3eb207d585e23383cd22b5585673b953f8cb654fab09c6e512ae1ba2b08c3e90aad3f0e2c88fc2ac1f20e473d560da61e39ea7eec70d0f821e7aab6cfdf18794c662e785cd25da1be473d51638b72) (ReplayFast.packedGroup 6 0x5614bde81eb21aa35d446e8f1f03ae5ee43d581e70d421634306896911462284be692a12fb2233402382ab28c601aca264d7591ba3c7c19c88d9214a072c1bd8f21275645ec6bb8d75056a4464bda812f02623b6c46657d9a4421eac2c6860d11ba18b491990e31cf6423487b866122fa501481786c52b225e9438187011f3e4bb42e257bd91a22374bde97d92f715616468860d11ba5ef446b963909da21ec21588cb2fb21a840eb87ab10a24a64ac257d98b1a183419c979927b63fa408d97b51e3e2334b3697b3808e0aacbd957a5af4a5d52b8ec1492e395136977944ca65723442c6860d24a2196c94b86bd26561b12a26d0e3211e59329e7d3570ac556169ca972eaf2f1a843d59014aeff15a488657d591ba1e343be879112d207a419c97992fa63fa408d97d51196184cbeb923511ae5dfcbcb8e7f05465614bda88d0ab0b2334869958511a23bc4276887b279e51349c4577f867207a47f495a12f7a5dfabebc8cb2afe0f5ca3584271f9240d4a97d3732a5d5f560f483391fd25e64bea8047054e5f5c468860d0b1a5ed4bd957d7ab425ef4bbf57d583d20ce47f488cd2f6a2342823d04711a1530e3dc94c2afa7404c88957d190f654cabe7d46523455f3646884e7221238948c257cb89ce5cbabe4c42b20f55f1e9e78e76af7b5ef446e553391ae2144a9957c5a81e035abe1c7b907ae3e9abe0c11f062d564e17d82f511cd424634d90909e27472478956c5ad8a43e2bdec51d2f794cae29691852e5e1c0c97657bdaf7a1a840eb932b11a25ee40f58d930c1a1634ac988cd008e0aacbd981eb1b264044162949f211a4822bd9c8cd2ee25e54847806b2c99564e2c684772f6a18b4871908d20220b14a4f532b8f56234430688d710f613b4428939526565cbaa57c70d255d5efe3e495c71d715ef64688fcb2f7a0ce4bdf88d0af7b5ef4a57858d119a0aac02383392f321834bb8908f2b2601acb2697b8ab2704847e583392f2a564c6c897b2a95f0ce47f557b38f565ecabb8c11f2ee248dabdec3392f32234430688d72f7a5e7443d84ed214a43f4421858d269652babdfd7b51fd55ef646b979d10f65eee2769530a8f711f4a3d4f05a30a442496a8f04af73232c2158f6caf6b11dcbda54e38b2a538ab78d01322253cde7ed8f372de15ede15e9120af6b16343169236af2b0484bca57b384061a5437a9308ab1b23641bd958caf372334023819d2f355ec66718ee6af5f041c88f54b5a96a335a947d005251d5eb646b84e921fa5eae70e8e290b7d5ea61bc88e6af4f23641bd93acaf4b264438b8e9b200a4242af1c3792bc55e8e27490fcaf431eac802879eaf3f3c2c867968c9deb18b477a4f6387023d8aa1cc8d906f650e2bcec85522255e6e46682ab2cad5e667508fe8af2f0ce49ed97951fd1564e0db95932f2b046c73a579385460a12b94cb25165e5ca4468572bae5623427bacb591e29459e8b389751ee9511e4459446ae174fecb855785981a5e12bc8cdc109d65c82bc2cc532f095c4646584652e21589e466862d2c4d5dee46587b92ef55d4e34a858d2ea5429e85388daa847232c52c9422af1f263cad8578d9846580abc5cc3d23f55e268f990b911a15e1e46891af217247cabc2cbed215e2fd46119603242959d66008b3b17da59d2bc1c6670d795e0633386c6aeff0794b36577d9d023a6abbdd6171d355de660090af1c7d5dde8be81490296536abbac6f726315dce31588cd08ee0fac81f95e12bb95dc64b49100ac87077cb21576f8f720f347d3576d965e523abb5c7c3111218dc74b576983da445ab3ccb3b2cf14c1e9839498a90b021ca424f178866171a7d2cfa51e2d5d9e78f962ea417196c905576580ca3592a92c1ed05064234a92576391a6183c234971ca8c3478c62393fd18c25182b19c7ad2c663f72bb0c7ad2c615d7e9df917cae8b3d14ba2574182965d02baed02f2bed5d6e315858d2e2d5d663509116aeaf10e487452b38f9a4acab28c87b2ca146a685c91a8a29f3c548e3525787d2495ab28c4292ca141268249351229d5d56998941f1ff95d4e3e4862d24665d426b1c4771ac55d467a2924507c23d1aba7cc6f1dd15d36ab68ee8a69b4d3483a55dd919a18bc3e495dcae970224a6255bb9e8a56ec73d5749aa1e3032ba3cc711dd1466e0a3919aae8b0f8c372571789ea1734b8b51339e3e44caba1cf871f515d060a48f32a55f1d7c95752db9e8a4b6c1f19322ae7f389473d573d9f6e39dab9dc62b0a520f9475b551f91461f2ca8f573992c6171ab9bd23d285639dab69d1df2da54586917923d22c151161089444ae6b3e8491e544587025112a42d509290958c622e9630ae6740bca4f5731aa123aaca42d4850f3d5cbe2c692c123095c9e33c87c11f6e5c9ab96c5ef23095cae215860f29215ca678796c0ae4b4954b928e76ae4f559c73b572587d218ac75b56ff919a020cb7f5723919a020cb43806b06e650d2b90c58d258216ba88ac4df22293c167128f369d5f3abc78253e591b21404b7e562991b258a49f2571f89ee45a2b8ec8d30b1a18ac871571b8ce25592b69cee92da5578646695e129315c668209054ae2f171c4b1929cae2b523cb3857138ade15c4474571191961ee41e6922cae1f0b5c8be4ef191a216543078ef0ae1b3bec8da570b981a5c266119606ae0b0874b8256c3ad86))))) (q (q (q (ReplayFast.packedGroup 6 0x4e4a927c525249d616e0e582ab04c9616679998029f3f56441bd8f9f1fdd615ea9e961a9de33bc474d5855ab220decab2585388d2228c3e39412b0a3233c9289106b09f18ac80053db91b607ac9ed51038f7221d442686152205613646d83312231612ebd988ceb09356847fb5847842a5d2aaf9c8d5119611a43d6860f085657cc8685845833a011c09e5843883e39dac06d80d0d895ea61b997a8b08323640e59204b07f05140a390d4b07b3c1ca9a53c9a792233ac17c1cb305d60ee22d84270f7212fcc1cc3d70c261272c1bcf451e8d60d68f08adf1e1160ce46c83871121421e80983229b33366446657a5af4a2352bebd7d7119d45168a288dcafc74014bf151a9a3522342823d047119d3cde79b88d4aa4b07bca924ef79dee421a9f9cd5327e55b06b6088daaa673704a9957cdaf9a233a950d2a1119d5d166e097449ec73d8c46e57919b925e42b97d72f11a15b1eb6388d6afdb5fb4467523b8fb648eaa18c7db286138a670e8e28af2f07a4bcb53c78e1a4f1a77acef51199495e2949256a6034c0446b5705ae0a2372b28d65111a95da6bb488daa90b0244a4256e590c65b92aedd5db11a9548e6a89522b063429c1a053f7828a4fda7ecc8dd1fb245f28cdc2192335460602d9180ae735ce42e2506b843e41aabecd08f2fb154a63889528a42f1c4490b4dbd9b6e36f275dcebb18cd5e7ebcf88ceb05f0e1412d508391ae32ec841512fa18244bac16c1c11e5560ae7c38f46ab5356a446a582985723d92c13c8db03de07b41409220b04b3e1cc11d0091e8d5b4e62f968b2da557ce6ee95f2b0434efc81790f6a0bf564482f581f90ba3a42c0ec8db063a56f2b69ccb92da5606e9df959122f93ba6bca8ff6aa335464774581987d63e22b69cc53241a4d1cb695817a7de3fa2c0ac6a12ff1447646c9121123a4472c09c6af1e8a1aac8ab4ebb98d24cfc75d50bda17a2342c08c8cf09c24f32c07d05d292d60364a886c0a17b109485e580b88ee60263e48eb8b00f2144467546780b2519a81dc1c9232d5bb6b76903b0305601646d811b2139600e46d831d245160068a68e74a33701648cd551f8c5a2184a8f56a391ba0874b5157ffa5da163491857fd99b6333ca2f94d71fbe31ca83dd07b11a15fee6ac8d531e3e0e0412c57f9a026445abfbd02f2bed5fd6b4690cf119d5fce7509116ad7b1a54b5e553595e2233c56f90cf2a695fc686a8ffeaa9f553c8bc57ef864e0cb4a0757ed8c3658faa18c65d28615fae85395a2a69b5e1c9a691f2afd3233406f82a121914cd685a8c3ead93236443295649b333664b649334af5f413c3e0825e9cf3236473c8e2f2f5d3dce3e08f72afcf31c4a5b50899eae422487f554d91ae06ecaa657e5919a518c73a80411d513dee6ee8f7aa66b4cd44665765919a0364bb24ec180d63b026bec62d2785388e93d8e231cf5360e30688cea9a71a5495c4ec391ba0dec8c1544da89a1c0476153f3a7e6534aa2dc8d528b644fa99bcb2f16924cda9f2c8d910ca4f926bccd7929d2360c6bf913e9af335e46be913eac6f234430d96369e7f232c21587ad1e7d5f8e73b938f249d5f8610781c923194606136806501b24602b60d7b3119d5266466863508ba0faca4c50879e0e46f457c968d1662421cb6088d09cd7336c7738e6aafbf233c28e935aafbb0f5c428853eae970a2cba557db8b2e43b276dd3c1241d5e16600950f2f09359e37994e6aa67370c1e995f4a35346ac8d44da1ae523c52b2ec8cd01b25972b0dd61b19ad48566299214adcf233453793991e21455646d833122315de65f697789cd746ec8618eaead8b528c1bd917aa49b235438b924ca7770a449dd523b8cea48eabcdc8d1084658e272ad0cf119d5f667ca84af21f15ae67a69448a15319e43e686deaf7b1a74a2b53df87aa4f7abd9c8dd2f66075c46881e92f725ef435087ab215246243cc860d1d2a5ae4bcb95050b1a5f6432d93090a3a3954bcd858d119a011c82796c51f2a140431592310b7a39aca2657d1afa2235a854d7b30e2e1c5492887192d725ef446897b90c1a079c0f583390b1a5f6485491552dce182484690f7119a423c8be902f1b42021cabc95e32a66037406f935922315f6623b97d908ee2334023847d2a0a4944a2b96c51d02359abecc2ab11995ae646c97b303d22344bdc87ab0d425ef419c88dd2d725e5c8c4904f119a011cbec958d214a50e417590d51e565bfaa26d2ed0e063b0abecc8d12f66075c3d586a10c1a235c276887b10a24a649ca972ead732364468860d2f665ef419c870d0e2a1c5c928943906f6072c86a96b9119a4cae23b96e69aeb2144bc14d6780d64352b8ec8cb0f720f5c8ac53c78d2a4f1aac2c4212afd3f267e48e7aa28b2364851837d056a45fa6c5cd8b22895c063869700ad8b4bbcb624f799f2a3de2bd9c51d11a21634468860d2f7a4a0c3159100adcf18b4b73529b9f0a4752a59c421296538a67149739253541ee211907aa21318342769108a57f061c95f57d5a4a24b52b90c4292e415ef6468860d06721634bde81e72f725f5480991191d425ed4bd988ccafab147446e97d51d025ef40eb87ab0d425614468858d0c1a25a4be692a12e3a527c81783632696359cbd257d5afaa5ef40eb87ab0d42228c45090d51cfe35d4292852324a24cac74d865b2f2e39543624d7591a2) (ReplayFast.packedGroup 6 0x39ec1f18f471bca3784a2054bba3266344a5d94dc9e6b51bcc648fed1ced3f3e6d988d10c1e56ac20f84eb21fd510646594411f9e3cd2a4dd49b10623e7c9e0549b9cf60f8c7a28f469f331a54c7188cb31ae57a446c866f10ca19d40b5949f205e528446b816d2a0a23347cc862f07d6526c816904b09ee37d42b18e1f1c4a52946f98de922e95296a5296272781638ec6b95e911b219bc43286752942235c0b6816b02ca54140ae808f010e233431783eb29364c1c870904b09ee3e7c6fa88cd29360fac31785631c4a6334c7195911d7a49ac93785f50d5a1e6a6fac5f924aa37d43cb53cf8a3a4f3aaf4c16b11ba05b40b2815d2bd26294c6997051196235438c87ad0d2a5372b12cdbf2c49638ea4f902f23266344a6e92492bb61c9c46a58e18f5a637e215849cb1bb564493353d98d42075c9ec51039142440ab12cdc12c495b4e61f8c5317da42bc5fa8c231812581cb6958dba45e459ac6cd8a511b9635e0b588dd31ae05ac46e94a111ae2194c6a821d127e6332c6bc8d92e0a0decc6658d591ba45f428098549de3235446888cb1de257cac69c8dd06f63f62c68c8dd283624fc7ec58cf8386489aaf0c8cd0c5a5782c66cfd922fa235438c9278b197084492656279f3e20bc4189626b193184c46895ab09da107c87f4f9f91ba3a043ee8f1f1f3e45f2bbecf2511b961b61f0986cad835b0446a9701013e541495356c1ad8205ac46e837b1fb15cee3d89546a08f411c46756c1a9424f9446b57d79bb61ba2bcbc8db065e07a47f452a18c1e61ba81ace7b258210dc2e453338c5a10fc99954a591ae39f46b5923d2ff2443aae7c8dd06fa3f6288ac4f3222961f673b900530f938f63318e7aadaf109cb6b54698f36264c3cc572b89da14fac62c8d51e9a516aaeec3eb2bb93d7e3dc8f5ea943528414198c4a94305aca5096d911a943468539118a79b233c928885109da4f32a50d4a1318a1a840b595050f56602c3cc88dd293e5b6446695870e2e2344817808722fa16344659711245a4344215972b28d2183c1e98f8b1c7a3e7c72895cea943236cc6294a1294a17d42f6816b11a25b6446a88cf0f561a840b6816b2f72021c0469485119a561c8c993ff22fa48cc74d95911d02499cc488f3331064ae2a52d8c50d4205b40b594a5206a17d42fc85e90f021dcca4f96d911b6404481788d503ae404cbe69239261a4a8473d503591a2541481a88cea94b63140b59505294a6314350816d02d654142fc85e911ba527c46d901106c6075c0f39013119e23543d597972fae021c81488cd1d024ec474d54a58d425292b6cd6d911b9529646e94a51d72501446a582991b623648ca91550662042cc1454a191b22374c6286a102d65c14af4949f314a5284817836311a2528c2fa95f2a94323740b595052bd20dec46594a122f954be18e93b2a81b03eca064fc9863a0ce418b4e35919e148cc0858c5b18a23540b588dd0422501281ac60d0a3a5ba2a35c7b1119e0f5c306946b1eda455c20f90350d3238d49b992a50bf23f2281ac7b1119e0f5c306985124a2139c2709035200a54ba7c9c6951f256316c6288cf2f722342823c3d7220d5b5e25f875f2dad538ea7188d0ab2b06ccaca54d9a9b2236ac62c16d02d6023c0488087011a2334c6295eb11b6233c7f590a72ff2233438c87150e2e43dc8be88dd24a20b141c0837b11a2411c46c97532d823f5cb9d977cb18f3df488e58c38c5e630ac62c16d222d630e7d7855ea16703ec85958c190a243f2c5fc8cf0c1a4de2c5ec8d10c1a41ea845d08b05e60be4a0758bb9f2a01b4c5cc8cd0c5e11dc9834e1bab8e1f0436f4e179c2e386a92bce1f1c4a16ba9e0ce772782495ac5bcea11fd162d64c286be9c37386c82a56f58dce3d1cb7a50e1a04a4384c59cde51cf54cbe99788d8abe34af4af858b189da6142c57c195023e021c0be8178a3a3075c8e84e6b999e479473558ad92f2442ac55c8cd0f9a3bd2c54d3311ffa1dac73d50a591b20cbc85258a79cea3c7cb36c1b72cd95a2674d9688b14b0dec1a64dff8b8a37fc2de58a38b8e606c2df58a191b6047c967589f91964a2c30d842b12ca5c726bac3cf1ae9627646d831d2225626e46783d726f1493e6d99005249d62662b483db0ab93cc61ef85691e615c7e41d971eb03f1c242bc981eac7b35f4b1e93c2b12f236c86a9282b12b10a48a95893886e1d7c3ab4d61a466499c6b095feb1235d4c3169266b11f236c86a8fe8b11b2364445867922d14fce047803327e5459e8b388d8add75baca07576d82862344592976cb11705f48af5889a77e425ac43c4fb0c564b04b9c4ebb9ed23a1475d5885838209a412e56578322595a7b5d08f0c563daac41d013214e4462801d59106f6400c9e15881a5523d12c3fd5911fb14c963f29324b0fb51f4a184e7991ba4234a02500da0ba17129a7c8d906624d3c466900d1cf23cacc3dc03d1d5161e6817917ab0ef1a847fb587595c246b2c34d86911b961ce15690cab0e30cac19b88e6b0df234421293e8b0db1bcc7a3586b8a024f3ac34c1ed03de4234b825393832a0844152952527254c863799320af071eacbc153fd842a5fdaacdcf7d2b355ff63e68fa8a3b7311c63091db297e478cbfe93fcb0cf2334847843f21d1619685386deb0c7423c0ca9258b0c3147c467585fa96e3f7c637585d841a)) (q (ReplayFast.packedGroup 6 0x2194a8d4e4191b60ce4c4751b59e0e46d292dc3eb0c6a496c72053d18c1e10ac43d97909f37417c9bd57e38b9a4174bf1582da0be4ac2a46c8d500b609ec14a9136a117422ca46900b020e60b27aad58f11a93a967a297e3acce4d82b38c8d51d365802c5acd670de60f4cc5a576d91a62d94bb69670afeb2be4b465757919a54acbab8e769e273a6c93c4f15ad223c54bb68b62b10b235474e9448a967232c3d6846329654e6e0ee914ca9a3429cc5b5827b04e494a931c62b24c53b0e38c821d23113f3628e88cea057232c8158fcca70706140c988e6aa6354c446b4f2591ba487c79255e591aa1c347fe543991b20cf4a1c4d6b91ba0dec80e552f83ae54ba7eec7ad1fb94c1e31a843f278550062728e9aaa4f2d1c5ad558f91ba0dec1089182aa8b13d4aa2503f91b22374c1a93b71a062d9446988db19c640fcabf8b3b2b1e314c1bd98d31fbe08449d1917b029235dc0b388d1164a235c65c97f121722ccc8e18b4716b6549ca849401237a4c1c46988d911b640fc46e98d302925424108837b22f640bc9d188d7277e4e146b5808720522334a4c946d0d2a18d43e484330f6257949c18f45091a198c3614d6ba07e237446988db11b2563cc6993bf04220dec8bd902f2746235c9c28167029235dcbf895272a1231ec6008d6b11ba60d49db88d311b2236cabf8b3b11a242e48e18b2516662d1c5ad8b652d22471c9d18cb911ae08441bd917b1fbe314ca3681c90d2a2fb43d890af27f6473c7618c3f04565f84a68825c9ad739d47558d6b119a52647d584332d794c1e4658a59010e40a44668a6d1d0651b40e4863507d61f245f693071f2a10e49cd9885045630fc789976d119e5fd495e97e31d4a13ec97b8f552a9d53467ca9498aa4f2374c69814904220dec8bd8091013e61a4a9394d111962334b3081c907d608a47cd558f91a6563c46e903f02ce23641bd8fd8ab1f234cac788dd207e084446988d911ba236c81f950927a24a9c043809511965cecc0797f10292634ac07c8d311b255fc34a87c131a6232c46888dd277e603c441874d1112417c7d49377270a575ac07d3bf11a21d3c3a8980e9d87303461196071f0a475ca5f88cb19c6332c6818c5f18e6535ca2f88cf259a214430d83d719ae336495291572741603ec078fa8ad3330048579698a7a3236446b903f2747237410893a2aaff23740a195cea07f236446d88d3207e049409381671e4140fe46c88db11a640fc88b97f92afe0cbc19888d527a223741bd88d5014a0244053809f043a5c1446588cd2c5e3b0c46893bf211a1ee41f58fcb1b220b14817842b252a563ca9390eb2b625b1ca1b8f9aa7a331ec9e898a511ba60d49db88d328022bc48de8af92fea2cd48e288d50f561a5488b97f916ca050c0a48d7711a22c9485c8b2f266e5a448e3921511ba60d459a87ab0d2a542446c88d319c6332c6818b6529b63eb4b3a88cf19764a2c16396c52909485646b92150de64b24bc05215987a42bc60088dd306a4edc57891bd15f25fd459a91c511a62c9499b8b652d22471c8e78f852eda59c44688143277e23546718ccb1a06235c65c887b242a4f2c9a588cea42b300457891bd15f25fd459293372d22543c60692152cf22fdac52c8d50f56236434a88dd11a6629410f9587232a5cc2b3cd5352cf14f46a84870d2ab13c4eb388bf51e1a5a449fd8c01181a472c6658c7b2a123c4c9e890252ade4f2a81fc8dd11a6236446d957f11aa40fc0a498a52b0e234ca8486a111aa1eaca428d9511a140fea848d6b0d420cc485388dd1e4242344688e83119e1eac94590c7010e521446687171d360fac81f519591ba234c46c8149293e40bcc5295872a1223543cf94850f92232c46690f32a0e23442158f3f119e39248a58ddd1c1639ec27394909b2b235494588cea07f4af481f557f91b2236c4698fe9213a4464c34957f11aa1eaca8488db20261a8446e88d91fba36540a4810b232a60a4c52949f291a235cac3902f0cce4a6499895509b2b236446e837b202635ac35088d51e423c7c0a18d77211a23447618d9525ea40bc6d482b51b4a235ca7d866725320dc493491eb26c23a1c9d3825d231a3b82abfc8d311b2236c46e8fe930d250048de88d5213a1eaca848c7b17da35ac3509119187a338cc1a93b71a062d945788af92fea2cd48e28f0d2afe050c0a48d77211a5db4592988f1b2e3654b38933718022fd4b4890af1fba473c9fd8c5327a20dec9978ec318ce553c8908ee51b52369c15a907f022555fe46e88d311b6236484e8fe930d223543d595092232404c6b586a1314a3c84ac38e810f3e52143e488cd21e6541c46788cb2afe0f5ca3784211f7941fe83f94fab1af2c0458185770af623a2af4c8dd2942235c0b595052bd22364c6b8091013e5df410e88cb119a45f43178501270256449f68ebd245e3fbc3ee87db2781635eaf488d931ae52840b5950510ca19bcc7186d91e6a021c466862f204a14049e788ce9e6b1b4c46c8675293e40bc46b88cb1e6a233ac71d8d72bd2236433a816b2942235c0b681652a0a057434a98e311963e64a4d8419297618ac280859b086237fc87695912b0e45f2a4dc8cb27823edc4684f998d2a638c46598d72bd22364337867502d6527c81794a111ae3e6404d949b1f9e54140b594a111ae57a446c98d70cea19bc465809b2936) (ReplayFast.packedGroup 6 0x236aaf9d5f311a162a6c5488d49eb73d6cc5355edabda234ac43c595310d5fc6bf888da9def3bdc8d45777aeee2372be4d7c911a1560618e9580a08b411446a5037a06e2362a0cc1e928313a360a58e8cad935b2446c50c5a18a236ac13c20d304d59f6b3e88d8acdb074cb365873833261caa2ec87728b95c7eb8f88d8acaf595c4665867832a619a9f9c1d927e536d66da924ea0070e0480157459b7e5d129c0c09b03c6049c7bf55e991ba0e040a38221207144563ee9114a4771a4c91d53eb9b824faa9cbd70111a93e7e46792091f3e021c9cb95e89f3f2b7c78491e1119e3e7ca1b93812e52368c56f8f0923c2233c7cf9437270252ec2f485f90bda29bca048a591e0e54d475e8da1238d5ca677d95351d7a5ca48a754098f920fac46d81d70d2a5f7c46787b107ae50249e792e11e8a540446c86eb0cde365a6d1c695297617a47cf97df119e2b7c784943711b647842fc85ed1b4654d477d8f0714de29641f587c90f620f5c9e7958b232a23648168169024e04947904da3a7023af46d091c6a79f371c9e74f9fa976236c2fa88dd023e3e7c4668da3300648d418e91d103c60774c26909d211a236485387c9319a56441c098909b473e7c46694bb11b6047c46785e90bf2235c2768851220e1a8c3598da311b6075c9414da3a05a52727cfd4bb11b62b7c78491e1276e233c2f485f90bf623749cc8b25166647147cf94bb11b6486446e8195023e233c2fa85e90bf2600c18e81dd309a423446c81791b4613b4428950325aa6144be78e7921ee2354926902f247a49eca4d4da3a976236c90c88dd3006077484698af023e427419b832b214e0c74c2688d923a207c42fa8da32976236c90c88dd30060774846923515be3c248f093b7164a2ccc8e285e90bf217eca5194412f3e2cbc99b914f291e5f3caae946523463c7a6d1d17d1b465644a07922131225b2a7cfc8d709da21448238f9f220e296435a8f072f3e2cbc99b91c7229e368478a948f279229bc7bc94a32c863f827bcc8d710a213b479e88d92a6240bc87b57cfa976236c08f88dd213a0cac90c980303ba4234c57819502f205ec19b8b2515be17ec91a94a328825e7c5978f0923c24edc59991c5266e453ca47907311ce3a3ca07831d309a236445088a3119e17d42f485f90bda04ec2b585451f5e4bb444097cf1ef21722be7cfe11e3e5f3c7cf54419df63c1c5378a590f623f82aeed5dd119940b6853909ca97752ec52c8f07237a478456f979f270240b42c69440a05b2334537939927923af4b94914e9f3f1ae435b9106a883233c317847724c9358e34a87ab1d36358a7e7c7c92bd1482e46a93b11d36482c73b54bb919e11a4307858d24c5526e276922f0cce21ec3fd4f998a3a4d5cb9553cf884a57d2a18c6990e3650c2c58c8cf0c1a62c2b63d1c52d8d3cd6c1a8b6527022cd47639691164a4cdac71d04f23294f06b488ec6ad8f5b1c7634fef9df646f275ecb35166242c2b18d3b50f5a3a6cae39630a7db2cec85c9526a7034edc59a91c4b19f083cc6758adb15a233a7ded7b3119d5e267a19212ad5b5ab46b04f8386f64d3a9b4c8db26d23e0a8d5d1ab2f11574e46588d10c3610ac94495d321fd420e6008c0928414ba665d91d7297e4ba4841555daaba233aa66c865299951be7c388e910b61ba2b0ecdd52c39448628e88cea65f0f5435f4d9790ca555c76a8e7aa2e32344467860d09ce46147129170ab03404cac08fa69f0761c49ac9118a6ab06340d09358b0d72194315986aae4b2194b9258278516609a76ec8cd008e3b726adc8d51d12356c73d93551f053b867c390090dd136be08f81292a3536ae35081df0f3d411643d90449b631f1480a56b991aa0844b5c534798a64d1a6d6cdad1b6236ac6d7808727de4c440a190d8a3d7232ca318f2b00b644aa81bc37b206d53ee880896921c538ee853832f0dd158b6b1688dca01b3ea4315900ca41f1f6c9078e3b26595f5ebeb86de9b531a5496d57b7af6e4532aa8c8d1085258e2c14c8cb07ae455a7c7c58d0c5a48ca6b8c8dd043a45ea862c331218935b66b68d711f1d528ea5188dc9fc723340438f2b1fc547d6a8484691ecd57c673b84e12be1605ec0b88daad931404b645609ad16582474f91f49b2b236c0938ffeaa8723640e295429d1b355c6aa8e8cab4b222cad252d790a24b5ac56d8ad221955be40d881d0dd1409633191650eda09bc46a57318cba39da8cacf451e8e21941f19244ac1732e465e960a9fc31f247f0558783ae047c7e45679919610947b652c98a061404bd3522d919611a4916524b91ae139492556c5aaae25c4a665851919e36dc6d98851079e6142b3ad5070c1a43d2963d013063a235c467861b258d4fae6e493eaa42b319c3b48c68a0a7234430d90529cd7517c73550dd833e4372c52c261231a3e54ac885bca86f2bc486797f4ad8f4cdcb485153898a454aad8cb25266d389e7138e1d0ab938367248e0d26ad636ec6d88d8a12f487c84b50eba09e1f24b264d919b22528446b88d10c1e626a94ad02f293d3646af488cb010e1f24466583db07a46c2af1c33f2bc5575e6ac8d531e414bfe46b97d325fe54c28e6c67910ca559aa33c2111cea4234a3351cba396473474f8c0ca82350444665377964a4cdab8dc8d911165c6c81a580f87d6219429392550f9219d4ae386deaa37))) (q (q (ReplayFast.packedGroup 6 0x1baa6f5d17d1fb25c14a4f8f212946235481781252232427480997832f4237ac92455bba36a5a02c2dd85b2b76634c46a88dd11b66364110837b22fe575cb878819101e0b1c4689119231e14acbca913d2479616eadd98d331b2616c46e837b22fe40bcb8287db0fba515ca5698cd0ee61a544ca88cf11aa199c42897a32f49616eadd970f1032203cc69909d30b62354295913d247a463c46850dd855a437289ec3e90c56155ac2dc8db11ba575cc6c909d04425e52a01c3cf31615dd6bba92c0a547613484e901320ba5f8633387ab0d8956ee9df87db0fba515c46e88171032204c407940906fa234403695bb231e235410897e10f821c7487692a30eae3d5c70388cb04de500cc2d913d1f6a44dc8178fcb304e1a54aa38da91f521aac98057e19026206446e93bf2812050cadd88d1231e2354bf09535028a1f6c3ee945721ae203c40b88131032502446e88d1231e235410894170d2a5d14036837d0fb61f74a2b88a311425fdc8e0904f0f925ebc3c0959f04de43b4951841b1196518c6cc8e891cf63d1476751c191a21ba482091c10c1a233a8e0d1c111a1435e86b860d119d5f8646e8211282e01b4468837d0fb61f74a2b88171026203c4ca81c90d2a5fecbf0904f04de1ba4378964711462284bfb90411d263b8430591c19d7e415420d84eb2329591e37486ef21ae591c308860b28de41048e055bb902620649df940900da23744688145028e205c407923d1cfa54d478f95bb0fb601b446e837d11b6205c409880f0f825c9c83582ab30b64cf43ab870d11aa08a4afb55bba82e632ac03c7c10e3a1e5a71dc7dd0fb65c92b87c2d72e1e38ec7ec88d50cce1eacc0395bb247a493446855bb9f4e0f3c4674e3b91b60cbc46e88171032204c3ee880f0fb626549df8e3b11a6502446895bb1d7a4acc46688d1277e1f743ed87c1239a515cb93947d249a4a8c9ec4ebdae021f0434a91cd28ae5c9c46a97450dd251f487686ed0f3e106c73d93a304221a9435584eb2fee43f2addce3b11a6236c197833105ae237440b881910261f7440787db132a1a54ba295baa7b3609c46558cb9cfa559c82793f4ab771a549df97250c5616f42e498bb11a24934960905d04224094a254e3ba77e236c19782d905ae237440b88191026203c4ca814311a21704779905d0b9e36a434a8e3b2e8a413c73d95bb204a48f4c6582629b531f046d4570fae1e4efc9ec8ebd209e236c16c82d7065a0c9c46e8819102626543e087c9119a5a1ca0a88db11ba0844a51821f11aa54d473e88cf247a37bc9df98bc9bdf234c9f78deea82b45ec8c69415205e23446d395390b7a1704847862b1c56234c46784ed1d56236cbbb919727dd3aae755914d1f9643f4424884f20113aae46884ed11ba234c0a493bf11b654d49f78eab1cfa5fe4878923d2a62541cbcd932511aa107c133931111955c3e46d833105ae20644078fd911aa5c3cab5862b0aae0fa491e918f11a15c3e46988cf11b62374b8782d71fb2235475e881910261f2446695d704424fbc46988d1297653ac92353d99d7a236c16d82d711ba2064409830d03ba078ca9a87c92e1e3f648bf88cd1e3e2354817914328ca4f6416b88131032237446d833103ba078ca9a82db061a3af4b878f1f228651947ec88d50f92233440787db0c565a74b08923ca7b3234c879950711a25244a75842b248d584692a96109d7b236c16d82d711ba205c40c88131d7a1a8418681dd03c64f6493088cd07d248f473f8f332a6a3f648a188d528ca5a7275ec8171d7a236c19787dd101e1f6cab3923d2fde515cab588d12fb6106c6c18695256d5a764689295231e108cb4e90f2aa6b4efc90f908d2a694ade9ad9194afdf236c4078817065e206475e88132ace48f473f88dd0fb6234c46797ef0422087c46a93ef11a6559c4688def2ca6234495b907b2a125a92bf7c8d3119e236c4078817065e206416b88132ace48f473f88dd2e1e45eca0d93bf029240bc46885bd09da18d4466924d28160d741b08e7527de3aac7b5950721fe3d5c20f88cb05325fbc8954def91a24efc0a192b720f616f4a8495071ed53af675e88db05ae0cbc46e88171032204c3ee880f2ace528c91e8e9b2e1e61e473f8df91bde2354468940b119e13b487f95070c1a186c46988cb27de050c0a490291ed616f275ec8db05ae205c40c88130d4207740f1926107d2528c91e962d212e37e4a9ac8d3281318ac2de54bb91a210ac43d96369b471a840eb87c12fad41f6418857d20f95ca61eb87b10d7d366eae18d8b1b35493e5a18f749db73b6c73b4dbb91ae36cc6dd88d12b5662f446755dd919a11dcaee4efb9df65a34b0295372e1946a67f78af92c0a50dc570970caf1f2354333887b2f1e5802b63cefd2d8d4f067878e6d238a4fb49e057e38b9e5f8ab03cc252c0d5bbe61296eeac073094b0151cb98465bbaa87d50f2395629ea878c0ea7f74fec8e555e1a7f6303ac1ad835166539cec1a8b34a76f60d49db51e1a3c22cca736d1e116693c3e8f093b6a7934f2478751b1a79246c2785d3c916613c1e7838f0aa37b3c1c8de4efb9df63c2ac52d013214e444aa4dc851293561ae28e986aab6f56dcc52546ba8d6232abb8c1232ee139be7378e6d1ce63e1c34a9308a12f425c46e55f1aca657c2c64cdb331913f260eb8fc8af7b5ef4af05859b0b2) (ReplayFast.packedGroup 6 0x3bb46dd8d7d247a37a4a5190189afb0fa446e88db29aa078c78f822103ba24d46d997350fba1f6c6be986111a65c94c31c8db06626012c30cdb311b6237484693ef213a613416d9725228643cca3295072922234421588cb30c2618ca3a4dbb91ba36ec1bd88dc9b7708447768f951b765ebc115917a9b77236ca6a81dd03c638b440b880f2ace48f47ea962d1b76234aa6ac6a11c5a53547768f9511ba205c40787ab229a0dec1088df111ba08441bd8e5b04565ebcab34e5b91ba08441bd917aa29b1a8498a4df19f2a1f7491e8e9b1be21e7cbd7822b22f54c563d59315247a35d44674d7d90f6234280cc7ab2522234298ad24d11a138b671693151c5a235446d901903ae1eac3508d75119d4c5691e924d11a15eee0238556a03338b446a88db065e5cd477688dd102e20643ee880f0fb62654c5b88cf2032236c1978fe9024a049c8899013119e23741bd8f1f2f75406646997b30c5652042ab930f07da5c947ca84311cf60dec15581cb203219948b28705040538b6c6988d11c5a3bb446e8f952e6a4c5421e923d1cfa236c3ed88cf280613b442888d3211a079c0e2821726ea35f48a6543d91a613b4306925121c616cc82a4e2d919e1f8c3f293bf1dda23747ca9735262a10f491e8e7d11b61f743ed8e2d0d42079c0eb908d2122234446983cf0f4e1ebc438943d0c1a515c92886c11146438c72d972a9c5b3bb446e8f952e6a4c5421e923d0fb638b446e8eed1f2a5cd498a843d247a39f446d832f316e1f8c21b88190fba203c84692b528f26264b319005079e4b5a716c8d12806234a72dce5b1c5a23a298ac37b0556072c98a5735919a5cd4b3087db0fba4e3c469862f119e57b44685735919a59844698db30fb6500c46856618fb61f74a6a938f1dda236c46e88171026203c4ca966108723bb2b30d23d1cfa5984b9a86a11ba6374495a8f02ae6b0decb9a88dd06f6236c11094a30422087c78f88d5211a4fbcb99917f213a446480982c72bb6492433397a1234e55d4ab484a9095a45b48185735a2fa506cb1687c9277e23444b0843324ce5cd40f39750ae6b4ad4c5b9548a9ab236ca6a973530d2234ab9ac8db29aa07bc0f697351e4a2374b8293bf11a208740f486a11dda3e5440b88191026203c4ca9745201a41e482792c120ba40948c85403919e2144a01573591b653540f681ef03d2205c40782812da2425cb9a54d5a9aa3bb47ca88dd2f3a0b5c16c843d08720874aa088ccaf3b233c46e821d11ba5e748898eed29aa37a46f98e7f06f635c4a2888d1205e0b1c46984ed1afa502aa6ac8db11ba3bb47ca8817101e48f4a6a832f05ae0b64b689567209e087412c54d5919e236c46e8eed0fba1f6c7f494d5256a234ca2b837b2e0a35c446893bf205e13b430692370b664152a6ad23d29aa23346e588db1fd239f47768f95102e203c71d8125013e4dc415394c51d9a4eec46e837b2c5e35c43a58fcb045a37aa766c8dd1d9a4fd29b8c8dd2da23b34c654e3b9c76234ab31d663119d5eee8bd962d11a240bc16397bb26e135f67e595309bd740bcaf24ecd82965c126e5c21d11b9598eb318dcb20c9535691e88db102e203cb30923d316e535446988d1119e13b491e860d30a1598619787c92acd535640792b52a9151468bd88d1205e13b4a284daf9f9607d41e78fa6af773f2cbdd570f8bda17d42de5109a212233a776ceed119a5c3c46d88dd102e206440987dd101e1f6c3e4938f1b5e0deca6a8eed119a36bc3ed87dd2cc24e3c3e486a11d9a528c3d5879e9d9b1a8446e8813102e3bb44668daf0fb61f749c787c92e1e236c40c880f31b24efc4688ecd247a37ac1f388d30dbe60fc6be54d5b16e444c7f488cf20265354c6c917b277e234481782c71d9a13b491e95311cfa37ac7e59225244235f446954d5843e08849f7979529aa234a6d7ceed119a1f24b8788db11ba205c40c8813101e2354c6993bf11a236bc77698b89b5f234cabf814b029217049de8ef31b5e3fa4bf886a12fae57fe82e95feacc33bb4466970f2cc25fdc46a8eed119a5c3c46d88dd1032204c40788d110f635f497f8eed119a206440988d11afa5df446d52ffb16e444c7f494d502425684afb9097058e4bfab30c8d311b661a46d78fe8a5ff4bfc7e59224afef3bb446688db11ba2064409821511a235f479e926d119e236c40988191dda233446888dd042a35f427695af2fee5c3c40798b71fd25e74a6a8121212e54c47e59660aefb07bc0f688dd243e5df2c2dc61b313544f61e793789ddb23741bd8eed247a44f4776923d1cfe616c469970f11ba206440993bf028605242e088d1278638ac2e785d10b9a627482e869511a64934ac7902f1ad639fc46788db11ba205c407899509da2144a988fcb0cc639ec1ea86bf0f5e502c86a86e52fae3764b5f513d9fb24934468540bacc2605ac4ec8db101e4274799989d119e3a8408f93ef281613b4bce96c524be2352776c8dd06f6616c469970f102e206440987dd101e1f6c4ca8e7d0d3e37ac3e08eed277e052c0a18149211a17044688f1f039246342e685cf11b641748128e7b07ba1b9486a9897316e53344674eed9cfa23741bd88db11a645f47ec949f1e42528c46a902f024a446480982c72bb6492477695689bd71a7c73e8db311ba0dec46d8deb11ba4efc0a185c111a2173c2e68f4507d2)) (q (ReplayFast.packedGroup 6 0x39d65fa8e74a197052c799540bad063e42be3c8cf24a25f1ac6dd2a131b537566ec8dd5221544b61bd917a9ceb629c73a58df8f72637a6b9cb252d01476e46a8c3f23b541c612090709aef2354108836323325014c2c8d771ae643e4a2d57d383be0a2490d50a1a142236a87cc23f048643e2974cd0311b24ba49d18c3d1ce95feea51879f043a23726b6c7ad08d2183c6b6922c9baf375c6ea98deafbb13b4bee539790a25ca2a7ec8dd06f645eabdbc4eb22d5456e2d8915aa27723540dd83632275434e7998d732809456e46c85b5258219bcab24e998c1e528474c8fb51d5202b48ad516f91aa06ec1b1916ea8c723442c685d32309504631794109adb0384c70553daa7a52ac267961aa78b5c249e296069cd7317c8eb8c73297e535c735509ba13657929efc8cf10a2545c9ab93df1cf5541633a97d6a157234c23b90aaa27f44eca24913f11963d5c3de860f22b557a61b9835d230538b69f68b27266d57865fa95e0b1bf183cc6f54ff86c657dabddc3ed2f754a8695088d0b07f233c9ab8e7b07aa62b2c60d8c111ad3d56817887b1ea9437686e88ceaccb1474b3250dd8c1a5f7aa78d01322a93fd60a593eea347354490f91a2b05360a47fa56ed97ee4212af3d08d28e9538638c917c9c0b234c0438e04b18740bc87b58a9870661ca986d3992e6a3dd45a18adf1e153cc666b884119b155b6629956ca1b35e3474f9602a7073c1ca1b8ae09dbb433c7e6d70d2d0146a657891a89ceb5c24b038e9f9d3e30229f9d3f31ce936b66d6814311b936b66d68fcd11b936b64678dad11a2448430696e89b5b36b489096a32b8a23548c988d11b224ca42f685e90bea2374a0d907307023c9c10f8221119e57cc9f78edd2706404480987ab2fbe48e486c88d50f5622844518f311cf619849868e492b5262a435087830d32108c3b38ffb2abe13f4c6150d9919a01b40c890d92fd253826d6d5c511aa5ecc467538386324042a70d4e127053b760eb94d89f9b3f34ae288d523260e044688f271b224ca423b85eb0bce17cca0d9073119a3b74af9821f04420aac03681911b5a4fbcb2b97e90a020fb42ab90a72bcd363e85391129aff35fc6c796ed29e14816a83860d1fe56106847862f1ecd3d7e8028f5f1ced5a8e46e83812d454ca6994984111b2072c19788dd028636549025329b08223640e5832f03ce07ac9949204a9171ec4a45584191b20cbcc2088dd21ba07acc1f91a4a1bb236446990dd055623343178477039653fc71650dd91b2072c71690dd1c5e0cbcaf488d9039638b446995051ada234c46c81cb065e38b486e8e2f11ba61041c2803f00da080c102820928c623748698d71043a5edaa31c69528c653f49cb97faa8c7518c46597d3225935b6466862f29fd57a6af488cd1ada00fc10155e991b2234c31781cb1c5a11dca7f512dae52233a86ed0dd225a234c23b88d9039638b4197984111ba57a40f5983f234957a6469862f29ff4b8446788d1056a53fc9df949ea25b236419781cb1c5a610489682b5056e0cbc46e95e9281553b60a195c4a8174354a05512d91b2072c197911303ce07ac9949204a1bb2364197984121ba07ac86a88dd028e3c8286ec8cd11b20e1419790dd11b20cbc0e5912d29da432c13893592225432e46c832f2226432c03388cd055623640e5838504ca528cc1794ed065e44b47169841275a0ad415b935901ca43ecaa388cd055654248648d65029e010c7b15547aa8e1ecc3d5914111a9551ea519546a1f7232c87d9495294240fa87dc8d308d25cea8a0c05b228153b646682ab00ce23641c281cb065e6104a7680e3031643ec6b48ee9119a0aaca7680e300ce062c87d8d6911b20cbcc2092251e3e2372912c26d11aa542446c81cb1c5a0cbcc209113056e233c912946325162342774c2651e3e2372865c8d903d20e1419781cb1c5a444c15a8d70a70705f498893830552432a902d205234954dea5198d8ac0b235c2768877109e54c2753d46509da235c1b18ea6ad1b236c9098ff6b0f7233406d987aac1f1b5436786c4ae3f23648b4971f2c1d45868b088d89e0f3c1cb4696052a6e46d275dd3171d75635646890b9237135668179038ac9f5f3493d8e7b245e593a75dd4b71d7631bab9acadf1df548fe56f91b0a75707149d54e2d91b20cbc88e531390a24c4a6f9d4d326166294b624eed91a25356a6a88dd1dda08449264eed91ba3bb421e837b086237a46f98e2d1f2a205c407899522f640bc34a923ea9ab535471697351dda236c46e881710321f7440787db247a571c73e8d5931aa356491e94d51dda1f6c46d88dd1dd24ad4c5888cf11a637342c6837b044245ec817943cb1ab5c941f488d30dca42341bd98d5252a3f64790822111aa4c540929861303a43cc46795071f12147c2dd92809ab348f47168eed1f2a237440b880f1ab2355cb6898cab16348a495a90133162234aa6ad4d511aa1a847168eed1f2a237440b88130fba203c3ed8995204a0dec10898d322f64efc81788d12ace0dec3508f951bd210c491f5567a47a39f4ab383e9209e1f1c3df86e504b2072490f908d11a6436ca2b907924de22846f09318a47f48fcba292412895409621e96d12479512ea2590251cf5535677688db11ba1f743ed94d503c607746dd837b2c5a234ca2b88cf11a623442c688d110f6234cc5e943c9b77) (q (ReplayFast.packedGroup 6 0x612e52c9786a68f338c9a34e2191b62364bda90a0abeb36d491d8e76a0fb13e483e528fa412233ab98c8cb08d23db43d88db5083e5cc49474d6391963db4428841f27993f0e56f91b4a41b314c9064f13858e45ea906d20d1d3e317ab89cc5323b2475462f8fdf187a39d274fd1cb1d3e5bba90ad03d242a5c4ab5dd6bb19b552d6a5a8f3111d139aea8796311f0a39aa75cceb908fe3c4a93cd27927eb413c875804127e956e67a295b91cf55aeeb5d9684aa1b2a1454196bb09a259fab89d7132a1943e64668f4d007a43e2be5c60d1b823724be5563198025d24b1858659efa61929e8d68123e650865fb8c092841492e8579620a7d72d449f58b4ea00336fc6e09026ac6342bcb844d6dadc65e12ba5d74b11a93f3643d860d09da62f493d8fccab072354108836305920c6c8cc837931095f8e9da922b1ced5d7e9ca92c0ac1742e459d968316865b8c5929680a3d3233c30684ed10a25092842cbed2de64214b774e8d91b605240ad811f032a3a34b4654b7919e13b4306885128495f6671a97d91de555b6ab694b6a8bb1ebca2e53479a0623549a394b72a2247a49d1960aa6ef39b49bb8f14a8c33e1473a91d7297e518278bc5cf1e2d59aea6b8d032cd5487eaa1921e9baf108c2d74da38cf2368a7e6d23d29355006817953126f649ec71e52cfa8fa4b3a6d8c70d1b61601e23e9806aedf404cc2652a39dda526a831ceed220945967a29164ac734d2cb1c937b0e62418aba5c1e92e953e2e8b592431c454576117915cb0df529c2aa860f08d2236c198858d267248dc7fb984d0d42404cc3788d508563e2c46b887b0cce4a8c92485af2ede5002c37c37b20261ec42c6860f04223f5446b94fd205e61bc9c28ea4accf11a487dd0fb2cce10aca5385550c1e236c7e687b91bae0dec10e975f246e3fdcc26987720265c1493697e311b6560c46794831bf95f8e46b97e31d7d3f362c693389af7233c56f8d7b1f9943ee2c694a72cce236c23485550c1e4ce4bb88ff7309a1a847c597d1119d3e2e23490130c1e236c3d68dd70856560c467906f2e5260e43668f8b0f3d599e46a8211294e0dec2aa860f08d2236cbaf9339246e3fdcc2687b10d42404cb338fd511ae3bb487d94fca447488c8b6533991b648dc85054a788d22364a5393391ada0f9cb18900111ae1ee46eb8f8f245e492c9e88e7b0cde3f0c6b15001ac6235b4a5388d9267215542c688db246e48d4467858d0f72375c215860f30724004afa563191b24ce46b68f8f07ce529c3dc8dd72c62388434a93391ada529c3dc88d90aaa163446d92371bae10acc2588cf12ae1634c1c90011d31388646b922f249540062508fd09adb529c6b688d92fa2233a6b6d4a70aaa1634466860f07da233c1eb8d6d2002614e466819529423aa2c25d84b11b54ce646e88d9294e1ee46eb88db26721554c298e212fa2233a710c21d0856183c91a975d0b1a388491b88cf2beb1ee41eb983b2bea4c2c33095812eb14ce6c2985550c1e0fb446693390b1a154482d5853a94e10ac2aa860f30a60f9c4ab8fb91e2616541c0941b30f243fc70790e2b0a7614ca5386950f7210ac46c85550c1e0fb44669455033a413c3cf87170e2a434cb9e88d6a1a71a54bfd838107da434cc3c858d21c643fc6e78e0f1e25614e1f594a70f720e0434a8dd7085623642aa860f119a614c88193bf2baa571479394e127e1440e466819d07da434c2a890e2b0a75c44b8098530856183c46b9103203e492cbbd8f132ce253948279444a497235c3ee924aa1a75284a0d90d32ff5529e46e8469294d3f0e3c68fc32e6d529e1f5860f0b1a1554a53855121c5529e46c88d5294e3614c6e88db31220fb446682a50422027cbe9869525de3e546ed85550b1a2364918905d0b9e4b04331866f1d9e60342a98865108e21342de88872ffe4b9c7299244b123152489a4ddb8f621a546ed52cfa9ee39dac6ec8d50422235c8cc88d711b61554a53858d246e63741f088d91b0a5644b5792cf0b1a1ec434a9890b1bb235446b98dd04224662c6ec58d0aaa235c6c2860f07da63742a890e29d3316346fe8dc72b06434492258dd919a0a94a5092ef1f2a400a6c2cd850c1e626a6c2c555294e163446d92370d2a1ec446a821111b2235c6c2919907c23e3cac898dd2d5e6246c48958321a1361646a88d706c6529c2aa858d11b648dc10888d90c1e0fb446791991b0a56449339001119e0f5c46686950f62183ca5081951d5243e474c913f01663f2ca3598130d85529e2c688d50422155430785512836438a99cc8cd054a4ce2c6ec8d90aaa3f24c6e94a69bfb4b0473d9231084a37f4c1c4ddbacce26146ed516fac12311a967d2cf11b538d64459266b1bb63748cc54e7a5da5ce2967c469246e4b3a6edcddb29cd599e6ed9666afbb183ca8992512fb94f363d888cf279a38d432e928ea94f236c3d8833920223fac80988cf0d425ca4ac194a6a67323340ce93389aef2b7c785573d87d25cf26b9cd7323e5385e70b927b1cf5434e82787c92671361646688d50422235c18e9405300657ec84e90931b0a434c6bb916f031a0a4c14b9870b1b72364307962931b64b0433a984322e53d8e85c8f74a84b233c2a494249f171c847c55547ad165bba87dd86f205e44129bac1e726e936060dd83631b0160be46a829900b245ba9e2d7492789) (ReplayFast.packedGroup 6 0x4074b6c8363042256441b9837902b605840a4814b0d2a233c30684ed1c82536ca2e985120e651ac4669393281e228cc7087ab1bad4e4ea50837906e608441b188cd2726503cb4498e0a8d716343e4862d30da5abc3768f46a0e70c641959118ae233f342c6971111b64a3c83988cb08d251ac87d9228ae23235443d97111de143ee46d928f20e6232c234946b023e43ec8aa88d8a1f7236c94790730d2a1634465846928d63f3408f88dd1ad64074b6c90fb254256440a4814b21aa3ccc86887b1316a588cadc87e7270941ce7e688cf246a358ac45c31b06d20a6cc454eb38a4a3aca7c1c8d92cba3e0aaf9c31d2bd7404ca5b4fcda51e235c46e8fcd29da506c46a95eb251e23740a188db294253b4a0d919311aa0e0479386952be6047c0c7817902f6527c1af9073119a01b4bf4987131524d6488c55f3919657cc23485f52a41457e95c902f26953f3694788db11ae163446e811f0d2a3f34316915f119e3f3446d928f11ae237408f97b32f9660b48aa911911b2429cba9515f91aa35ac80e96d911b256440a4814b1f1e499c72087c9232960b6be5862d0b1a0c7480994b72bd660b49a54fcd9f9a236c94788dd11ae528408f88cd032a457c94788db11ae3f34a5088cd032a237408f8eb92432600c84e81dd06560cdc84698af293e0d6c09d963a9d73235c7e688cf1d7236bc94785ed11b65f2c46681950b1a2374a50811f261a0deca7894b71d0e4d2c2e7934f205e3c9c91894fd02923e5493c530d91ae3f344678eb91b5e31ec67188a111464a3c2fd85ed11b62c945378fef23c24fb4466819511ba1a5485c8b3b2942047c986911906560cdc92788db251e047c46e88d9119e5ecc7e688d70d2a3ae42f685fb19c636bc63d930d21a233245928efd21722cec8e18a6f1fde47849f68bed2392300485791cf0f56228445194a1119a0654c3d93991a0632ec0ad8adf1df62cbc9bb8b432f0a413ca6e871726da0fb4b33985314b2036491f96851ad94db6306858d1e8e4db4270957aa49f527c0bc835b15be4c4477d82a1165e493cbc2515f91aa4074b6c836304220dcc1bc815b0292052cc7080dd01be4d6488c832b30e24e748af58e191aa5f940dc9449047e090ca60578596764a3c46d88d7164a29bc77d8b2f1686332446c8efd2172470c7f791e127da2fb48e497b3180242bc8e787ab2f965284466819530f64e64306858d1a0632ecb2e96852f0a5b8c8d88a5907ae6384b598f9d2b3237f47ca84cf2ffd4c3666488d9251e236c46b8b251dfa42e459d91c314de3fbc8f093ed17da4724bd98c01215e473c3d597cb294223340ca987b273216346818cbb20264d74a5b8adf20da371c77d8dfd165e29645a1930d247e35b26d7cdaf26d248a275cd28f119a06547e688db11ba235ca50811f1d72401c90c90df06620dec9be81dd211a58b4a4f8f21281a042c8b682bf05ce070412582472d69437e7e688cd11b6401c90c8f9f1d72235c46790df18f65ecc9478b2514de3fbc8f093ed29420654c3d860d0b1a42e459d88dd1a0632ec08f8c531992338c914911903ba0cac19b908d315e5b64a4f817915be30f41ad817b26223beca53963b2d2a0a84597812d2cba2d0c58096851eea5a04b718e6aa00f3ae446d928f023e455494788db11ae233c75c8fcd21be047c88c928f11b6235cbd98ce319922c9477e90b91676470c5378fef23c24fb45f691c9180242bc8e78c7b294223340ca987b2732340c65d900708d22b7c52c8efb261a48fc6bb8b432dc65e14b4280d92d95401e306858d24c53ae646b8fcd119e437c46d97b318024a3cbe58b2514de3fbc8f093ed294223340ca987b0c1a237434a8efd21722cec8e1858d063a404c9ae8bed296e2b7c80b8e95215e47247438dc72696173c77d91cf2d0a5cbc817887309c2527c75c814902964ddc3e387bf200e529cb058ce317da2fd48578c012b665e3463d819511ba340c65d88d718a65e149748cc929fa4fd4a568f950bd648c2a53d42308d2498a86fcdaf24524da66d788db11ba2334b2187ab251e0874afd97b32f96065434a858d2942047cc34952503da07bc46c815b02f605f4b1690f706f240bc9a58f45261244649b4865b06565fa4b1d8f9500d60fb48c792131e8e4944740878721bd36be46d88dd119a590c3d5928f043a57ec15297cb032a183434a858d2942404c18d831926ba534c6e3934b2e5e40bc270949f1ae2056c0a4814b06f254949f0940f2c76494c7ca82552fca01048c798011d0636bc73b4fcd919e232c307858d11b64a3c46e88d72942047c23486951f9a17b4bdc88d51ad64074b6c836304222364a539591029205840a592671c82536c3d883d72cf23d14c148f472612404c3e48fcb1b1643e489f4fcd919611a4467860f0b1a498aa35c31d202651aabeaccd927961f7c7a04ecf8cde1bb4767507ba0f65f547e6570b97da3004857970aabd7087438c95eaa96f1eaca69579b8c1a5e6ca5b8fed1b6a3a6cafa546382aa5194a31521191ae2144276858d0c5a3e3c3e4951f0d2a51748f48f4724221bcc3788f45220a41f44389824aeaf18b47f691e92ead416e428923d1e82526a6ebc58d0c1a13b4428887b1fda48ac94c8d752fc239dcbba8dd6a6db36d49b6575997ea5a62b44cfed24565a2293cc221294649e2a2ec8a128b93a6646e82112331)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14741ea955d0ada15142b5854b0a8e5dac467860d09da61447db94312b56466abb5c8dd0a3a236cbd988d52ed62364aa188cd2afe42aabb5c8db0c1a5174b98858d2ed65c6cbb8973925da513496090a10d2a3f328cdd45724c9550e46c9543021e0ce48cd97953089601e99188db119e1834276985110a25cc43e08695300e23749bc97df0a3a50947fc83d52aba3d6446c854b1b8e0cc436f8f731efa39dc7a89886a647236c467860d09da6144428945d2e6225a445193790a3a50941ea955d0ada15142b5854b0a8e4c8c90f8fb7286239dcad595ed1cfe3e8491b954b11b60ce4c228109312d487e46d97b311aa5174b9888d9243e163499c97390d2a51349608fcd25d94c8e3e097010d2a3fe446a8f7326462364ad595ed208255fcb9c554b919a1f14aa54fcd8cc61e9c984521f91ba2364ae793db243d49c646783d524e14ac6c3f92b126663d62a30d1e91eb1442e3e28ef5919a11dc77a4de79bce442aa9ecf872645615ec2b84c92a79476e8578c012b665e3466588d71f5a32ec6818bf52d323a7c8ed90b528c24e8c61e54ff91ba0854a7f57b791ae48bcbdb8f44ae635cc47e6928f119e13b430688db023e1634a6a88d521421a54428957b2fc15356b98928f11b6047c85094d511ba4a3cb9898d302960dec108922311b6047cbf854d598024a3c5928efd21725cc4abf8b3b23861634467860d1f9a13b47aa927b26f6409cc698fdf29aa332c68188dd1ac631ecb888cb918a62fb44288adf1e124784a9391c9279a52dc8e78a59187e3e1478391d51e2a52fcb858c5f18e6535ca2f8ce3259a335c66c8843307d5356a6a88cf2e225f42a6ac8d5119e3f342c688db251e047c46e91e92e6253541bd8f5509da1834b88821131a64154911814b256a5fc4350916b20ba201c7f6c80b0dc95cc646788d92e622354b8897d0ac9f48f4b2757319f9a236480d8cc91a062374b988d6318f65c4465c88db251e047c6298fdf042257a4592941b0b1a3bf459d90b923863fb452c91bd23c2549c56f8f07165e2d0c7ba91c724220a64c35902f10f64a548c18c3f0292052c1bc8f3327e6338c84e92291cd60cac19096e32e0e46c4536921920e24232c35cfcd11b247a446784ed0c1a5c4446d928f023e415493d85cb0ba24274853833930d6370c337915b25421be472396052eea402444388a31d2d484656f8fed14b24a3c46e8211283616345928d032e62233cb888fcd11b6047c9089513252a05240a58e40aa27236442884ed0c1a49ec9bd95310cc660fa9f9d8cf27e54a86370898d0dc93fb646788d91f9a4a3c46e82111fda16348f4973109da183446d811f2f924a84a89829921fe1f6c84e90a7067262cc73f841f31923c74a418ebf28a221c443b92950fc6172c0a48f332b725ef490c907128cd56e646c95b907a262b46f39822a1ff4a3c7e688cf1ac62374108858d283623647f695130c1a4a8423484ed11b6047c87f887110ee4a5482f814902963ccc84e97f9214e588c1e892d5315a17e42c185872012504a87fd28f1f9a233c46c8fed2a2611a48f4973109da183446d811f20aa43fc247841f213a429c19c95c72c523acc9608e770cea54148b3919d0dca458c3df87c71056379cbff884f315941c68389226b047161cc1158b388d248f4ae38eb2aa2713b4306869530a24a84234885107ae1ec4b94951326e639dc20f9483316660e2b98d73111b64a3c08f90a1251e233c4658fcd11ba4a84b988d6330de13b446d811f11b23fb471992950292052c79997f9213a429cc6d87db2f8e107c7b658db91b258a4c354e33919e4a3c46e8fcd11b23fb42c688cb1ac661bc276860d2e22236c08f905521fe107c71988cb251e23742c688cf0c1a3f3427690ff083e41542e588d91fda5cc46b1986f08d2236c08f86a103ae24d475990d11cee48f433a98db24e64272719d7f92a625f1c32c8e311c664b041e892d5250662b4a688de70dc949ce93991670dca49f43e39274ae63232c6b188dd30de11a44678fcd2e6221441eb96790d2a1ec46dc85950a464dcc95297dd1cf6445471288d91eaa414a6b1cfcd119e13b446d928f023e237410e941b0b1a358cb69969f03be590cb2c88cd209e11dc3168e212a3e47a47f693e32f7a439c87486df0dc610e433786751cb23794b5790e124ee220489a857f20fa40cab69d28f11b65b4cc3492b4ada7233c9478d6311ba0874a0d858d1a065c4446d88d92fa22354a0c8b2515be5b4c46793cd1f995b4e52c921198022fb478491e127da42e459d8f07165e2d0c7ba95b3119e5c4446c97d111aa3f7c6298c3f215e3bf48e191c9239e3e148ea921119c6233453796d327325e6a9e6d2a110a218349e686950f62107c85b8ea49ac74a3c46d8d6303be4ad446d8d6303be4a3c08f97f911b2232c2c68fcd119e13b43069711245a4a3c46d811f1ac6427485388cf11ba08747e688d91fda47a446584690b1a13b4be988cd2f7a1f243168eb32eae58943ed98daa45b235443d87ad245a10ac2d783d124bd358e7e68d63119d5e6e8d896e2a40703ac90157119f9a5c4446a979b11b2163443d88cf26965f2c46d928f023e5dbc46a87ab2142534ab27d2d52c9d5e6e7e6971111aa233c9158fed28ae5e6ab88d28f2e2253b446e5711ae2235ac46c57119f9a236c947811f23d25c44c4594a111ba) (ReplayFast.packedGroup 6 0x404cad788cf23ca1a5446d901311b25684ba555af9fee0a04ba553b99976235c46c8ccb1f5a4ee282cc8a121a241628f2c8cf23ca2374c1388d711aa0844ad751e5a3ca609c46b88d52e625b3c6b588d8a3d312ac53651e591ba235410888cd23ca065490455f7997647648fd94bf2fce53fa8f2d731119a4794023982711ae23548cc88cd0556095cb2651e591aa237410888dd23ca609c46b88d506c657da8f2c8dd11aa0844c1388d711ba23548cc973106c647940dc824528914796c1388dd11b6479446b88d523d246644669209294239e402094c0a90f430cab19486a983609c46b86950b1a5cc43e08679119a094c1b982572c9a530484780df31024d5486886e8a3d3236c08f9208a9eb430c7d25353a1024d4a76dd0c31d5d479646e91e5042223528f2d82711ae237446a836323c9400662d90012ced4c4e56f8efaa3cb44b446c54ff997a53fab35d1d525d652fcb355171a102336c9a9d3531d5d45568aa8ee6a9134204a6b94891d5d4ee6a2f93b8b093336c7d293539dce430aa44d48921855f5e95c930b31065f5aa7fccbb11ae53fc9a98ee721863abc7f39097a3ce517c7d68cc8a2ab336c936ccbd29fd428e46d88d90662428c46e88db11b207b40f7926d22aa425a851d0a32225451660090af239d49b646c833111ba49b48a250a391b6236419888dd2146612415a95f6af9b233cbe6895322e157368db8c712b993be66378ef8aa2354448f24f51aa223342a2fd45f23c953fea2f8cd09cdf318463a51d998be47628e1cc5f18e93c3e78791c2a76f4edc8e14efd9dfa470a8e2cf0f238947ae9db91c4a103340c84051bb9a0646ea861cd03218543b67ab90eca8030d8ca004d539aa647aa7ccc60d1f315c866df9720a267353c899584fb09e234a6c0cd8111a957a610895e8a25b44b446e5411a8222332a01cdb3280535fe0558d7e9ce339c47375849b092236abe5d7cb11a153eea7d88d2a7574eac46c53c99e164f22c28cea12139633e0e998cea78b4f14b184f0b9e0e3c2a991d34b26155f6644597d8ae971634be5915f8f56457c8964eb59efa3ad2c13d82711b5508e7c291d6aeb32fb4bac589bb136508abdbc6f32f6d609ec1388cd2e964c8cb9888cf0c1a13b4c2894ff10f6485cbd987cd1ea248f433c93131db653d48f488051edd3d4646e88d906623d447be9731119e5ecc3e691e91ede6224ad0984921424262c44c8d931124ff479e54ff91aa4c8cba594ff2f314556ad09154a7fb49b4a68579991ba5e6499188d5119e1834276985110a2609c466974b2e624ff48f495310cba198cad5905524f65cfc35081e90f9a61b47e38f46ae7f5cfca6898b7067242a43e6867913161b82b9fd55d25aa5cfabccd3232e965e64a7f88d4af332354991974b11ba23642c68331119e2144276860d27fa415493d979911b208541be926d22f95e66bcc955d25aa389471e94289f8f3d643538fc6a853236419884ed27fa428ca1498c0b04f2374c139731220e483c83d5107a20e233cc13974b26465cc446c90990a3a6124c44507b919e13b430698512b56214483d5889919e214430684ed25aa23641988f511efa21ec85186672e62622493d97cd1e0a58e49d09164a13321ec46c833121460df408788510cce1a8493681ef03da3d0484c9333042a3cecb2891a327424d0c8d353339e7a2362883d827119e4c8c88392352fa1441eb989827119e5ecc3e0885109da1834ba588d9066214747a8910723d23df435986a30dcd58e696a927b2f9a39eac13d74b2646609c46a4fbd86624272ba5d74b1f7a5cc4ba588dd0b1a58e4466933323d2511ca95533391b25cc4999974b11ba58e446687cd0c5a10fc43d858d119e183427691e921ca2144938972130ee21ec2c6937ab0ef3d64c3b851d023e4402b1cd74b2c72611c467885110f65cc4386927f2f2e52dac23d643264558e634a974b119e183499188510cce21ec2c696431e8258e2ba5d3232e622354ba59847119a47a4885584783d2611c46e574bae625d2c3e091e91ff25cc2ba5c8dd2e96236446a9731119a1f34316843f06624ccc2c69323119e183427694610d4207bc0f68851315611bc8f490e524e23e6c9289101211a4ac2c55d73123d262aa7cdc215119a1f34316858d0ce61b9c82e8f9b1d7e4d447a254618c1a5e64995574ba3d25d2c46e932311aa08541459252ae975d2c467860d09da2144315932303da07bc34a88d52e62237410a88d90b1a51843bf847d255e3a342fb81952a4a39e4c6192d52ebe4bf2957c58d119e183427686950f822364a7d92510ce61b9c82e9055205e53f2a30c58d119e18349999262ae974c8cb2188dcaa572334c55920f2a5562064458e3531013bd6438887728dd5e5e467887b0c1a16349bd57219b8e5c82999d3232e621e1446e933323d25e5c77a81e9308e3ef446a5797ae6247a4a17533391ba4c8c46c933303d25e5cc2497b51f7a5d2c4665333ae624c8c3c293332646233c428973111ba1e343be946110f6199c95796432f96534aa30c8cf11b22354a309208a66747a477a4f9b9f364ccaa30d3232e62237410a88cf10a213b430687910f0a163474685f90bda61fcc6192d525524deca3054e78b1a539ab4ccbf52d32311a752c7b11d4936c63d58db0b06f1f0434a9836a647233c30684ed2e624c8cc0393792fbe)) (q (ReplayFast.packedGroup 6 0x609c46988d90292052c46d811f2fe21f2434a8143277e0dec94294ef21e2065cb7a82f52b264e7474e948d226e50fc7ab85cf20ed5bd688f85031e2e3d14b7a8e7a9c47235c27688db304e234c46c811f309a404c8108fcb2486443c46a82112b6205240a597f10f92422c34a93bf06f6541c97e8e231f1641743d9932ea3b73004ad990af2f1a236446b8fad1976332c8ed552d86324d6414f952ca3b7476c97956f587c25bd2b5cc2b72d713d9656f8f08a2ab4554979586595be3c1a711c8d511b2541c9d48e231eae3a141f091371e9a4c5c083900b30ca3d92bf2cc69202e1c7ca3f57a989f23bcc9df963cafaf0d8c87b5155a6265db28e5c8d519c654448e5908128923abc1b190c3197245528e5cce32a22420475790c31dce336cb508f51199232f4c2682c919714f4e469814327a5497e44188891e915cee22e973aaaab40bcaaa52e59676508497291f2abc71f3423a83e730cd4b9672a9680ab6356c4c1388cd11a6065404388db1e86047c97283390296623a845c8db023e428285fc3631e3243daad8cc012b6229bc7f79827119a2b7c77d8e6d119e234c0ca808727322d9479a8b25266e2cbcb489145217e422c8788f5d28ea541c59d9715277e05240a590b92e92578cb2d925f17da5d643d58bf523961a54aa897d718a64834bd4821d043e084463d97e5187a535c0588c4714b2316c8d891f32ef2338cafb57a991b6422cc1388cd119e42fcad8925f2fa241cc67188d3032a021c7ae90f12a0e51d49df965b0f56052c0a486952fae2d945378adf1df62c945979715167605f494295fb2f52484cbe08337250d5ea663d97a917da609c5b28a6f1df63fbc7368b25266e5a444668f35228a3004ba495e32e26234c0ca9475277e596c34a955119765d645fa920d23be314c857808730f64e64a6b94ff2bd642e46df84292696173cb3f95812ce557aea5b95eb29e20cdc6648ff0af535f9406f940f30e25ea4c3957d78cf2222c38687c131265f5aaa8d55110a24a649b057c1810e0a94909952d06320cacbe05581964a311c6248c3d2ef206e439991f32ab65604b2e58958e52625292fd827119a234c0ca908b28ea052492f8f1f2432236a92fc8cd304e234c0ca908b28ea052c0a493bf010e43c4a8390bf2b62233c46d92191e664f8ca6d97f911ae13b443d92fd2a62497c7e58dd530023df46f092a09fe33fc4979508bb04e234c08f88daa5e75d245fa9713181252fcb4591e3241a52227f8cff11199624e33c87c131255bae12882552dd64322b2dc5cd2cb542fe46c982711a623340ca808711b63d0c08f92e521e2052c0be90bf06964bcc10f908b2fc942fec1388d3119a065404388db023e43c4a8392e5277e2364ad888cf29fa40bc85f92f91f7957aeaf991189f7b3ef4af5984ca39742bc8e555e3a15e5e32abcce7d2c5956c646d982711a6233404388d5032a3d0c972814b023e43c4ad890d5119a011c19c817d023e065404395792bc60aac057947103860c5caf482031b3e58eaad8d82711a6236c466808725ca052c0ca811f21e205f47a188d52b62235c1b198e0ab6329bcc1388cd15be3bec46d88d3010e4b94bb68c3f1fde39b408f95b11e2a58c479a950f1f0a23547ef91d704225dc480d88cf09da06547ae90b91e86052c59d93bf21e2541c5928b6510a2626c67197b71992379c1b19401197255c4b4093d69bcf609c46988cd11aa236c0ca8087023e43c4a8392e5277e3d747a1814b2ee25edc6648ce3313629bc56f8efb2eda30fc7f78e6d2b623c54b188f352a1e3e147ef91d70422406c85c8b3b02fa2c945b298e119724f5c72a96809bc337846f358e191aa084408f88cd203a41ccc7095e906f2503abdbc8cf10a208442768eed1ad653f47aa940124f6443cbdb8dd5100e202c950577191aa2364bb88c3f304e234c46d88cd010e4b940a581951e86236408f97f1214229bc56f8efb2eda3fbc73695b11e2a58c419892870d4261348098ce319963cd4a878f851eba42e446a8b3b277e43c40be9507250a2c94467939916ca3f7cc3d82111ad60decc398f55209a475c65c92f927ae42f4b2e5771a746235ac4dcadf31355a168618eaeacbb29648d853d791aa3f7c61f91f317ee420c62396f723be478c8408eaf21863b9c66d95c929ae5d3c63d91fd0516494c9eb9778a09b2334826965d2d1d4bce15692f29fe33fc4b42965d85425972c70c8d5119a065404398e127f147968fd8ef8a17b5ca485e8f44a3bb535ca5c91dd2d4245c68f19170a9ff32eca7f582791ba233cc1388d723ca236cbb897b52f665cc490b87c508ee1c3434a8db10f564ffc9e390a32c9619e4c36821d2eba3f6c45188a10c1a1c34ad584e70c1a1d743ac946f1e9e176cb96955cab5756a432d95ab24a15ed6bd997310f8a1c342c6862d2f6a1a5496587ab305a19e47c78e352fad60b6bda88d9305a4312965c6952f6a5cc421f862d0b1a1f1418e923521424b2c46c88a320b248c2928d2512f995dc646788db2e621f048f2870d2ee25ecc30695af0cf2222cc49947b2f961a543d586790f8260dc7a297d7261637641ee93091d42557432d931caee34794b98982711ae48d4b8055afae624794b8088dd2b5e236c46c982711ae233c19888cd0c1a1634044911922265dc413f908f1f0556be8f288d9304e235c4678695246a) (ReplayFast.packedGroup 6 0x3bf6af195b1304e234c46d87c91802047c77e9475030e065c8458cc927a6338cb468f6516ca1a840f181df126a31ecb49871904223c7cbb08c3d300a2964a4f90d1065604ccc3291431cda4f049f68b252d222cbc8a297151f0a4f1484188d71976576415f961f19ae59ac629843f1116368ab49c8db03be31ec49a95e31802609c469811f1dfa51d40ca8a6d030e065c8458cc927a642e459d8ce32d1a3d94ad88b65293e45f484e90d12b220cac095969316025fd473693c127da5a448a292f118a64f4480d97d1293e077c63d90b916762d94aec96d9164a52ec857961f2d2e30f45978a591f0a5c547888adf278a4b94b1091dca7a3235c65d95d92db22c94b0f8c3d165e3e14b8a91d5278a52fc97594d729fe52e462d8adf27a2311a841c2cb2fa14f46b8693d0a5e31f24386843f1b47624caef8da325e147768eb8c4723fa5bdc8ee55e3abc65a3446a8efd304e234c46d8211280a235c80d8cb91d4e3f7c61f8c01023e51d40ca8a6d030e065c9e990b916763d945b2949f213a5fe494a95e906c20cac095969315be54c459294a91d3a5c1c58097f52e1a3f2c8f0968127824cdc5978e2323e6473cb4897151eae2fdc8418f85278a4ea4b1b8c4723ae461c52c96f7012258848ef8c7b23fa535ca5c91caabc7236c0ef8c7b126a1a84b4688d51dfa609c4698211280a235c80d8cb91d4e0a647ef8c3f2b621f24600811f28ea061c0cb8195211e422c66493d319c63d945b2949f22fa427494a95e921a20d84195812b2d262c94c3894a91d3a2c04bfa91e127824cdc59791cf2d225c547c293c52cd6314c33c8da32bbe578cb7e82530dd213fc105947d2272569492e8e4d21de39ec96095091c0e48148214efd91b6609c469814902963ccc94195b1304e234c46d87c9023e052c0a494db1e664efc9e9968d2fa21a5446a986d04223bf48478197030e48ccc26917b213a445c9f195e9205e0d8419581f71f7257fa77ed8272d1a234c46d811f02960524a6d97d11dfa235410895b10f921a54c368f331f1a235c27693bf11ae236c8bd911727c640bca0081f72a62541c35496a72872584ac26d3bf2b224f8c6b054399efa4e6a77ec8d50422234c0a588db02923ccc08f83790692427488b832b064207dcc42944902f609049cd96a6a7171f149c54e3f988e316cba794ff1df247ec71f91f31caa5a02aefc43f11165ea2c4ac43324664d2c2529894b127222cc49516d86f60cf40e58f2122da042caef917eabff41dca3f95fead1b5a3446c982711a6236c95a98d904423bf4a1c90d49dfb236446d8331304e234c08f909d17da2d947b293d3167642e47878f0d2d1a51d40ca8a6d1dfa1eacb828c7b31a630f495a86a1309a404c1bd917f1e4e6364a9b8ce3199630049ae90af290a473c9028f8515be2c9477d91e1266e2cbcb48971523b60b1c333927f2aa232e49e5926925e60934805557b95be3c1a7dccf571c47235474e939d226d3bf646a82112d1a23641bd917cad1b609c469814b0292236446d811f2d1a31ecbf8984d2026050c5928f6523c24fb485c8b3b1dfa2d94b4891c721162fb49fd869519c64efcad88e231f72609c46988d90292052c46d811f2fe2613484586951c464d745b28143164a3d948f093ed2d222fb460095b321722cec77e91c727f642bcbc6968d18f6404c67193bf199656c427694c32fc23d543338a590de24174377957b269652dc9e58adf1e0e5db492f93bf304e234c46c88db1eaa422c08f8e230d2a613480997e120ba4bf4276957b0dde1bc43d5837b2b624e8c78982bb0e323b0c88f94852bb6140c7f28e5f1cce3d2292fccb921fa4bcc70e843f24be17027dcd1db2eda2b7c7838a5908563ee4a41915e9c47609c5b288d302862c947b291e127da5a4446c908b17da05240a588db023e5fc460095b321722cec77e91c727f642bcbc6968d18f66134809869519c6332c46a8c3f1fbe35acac7970b11ae32e481791d709da52fc71197d51c0a29b4a77934123c6420475790c31dce336cae494d72dee311cbac976d15be3beaa77d827207e609c46988db023e332c67188d9211605240a597f10d2a6134809968d18f630fc46a8fdf16ca050c5928f6523c24fb4b48970b1ad6235c65c958f205e13b45f68c012b6642e459d8efd238e4fec857978d23ae52fc71197d51c0a29b41b095e92b621f249df928529de43c40cb92f51b3a4afc9ce96f51d4a4c4cbb69759188e5bdca6b95c923ce420475790c31dce336c90191d2a5eb609c46988db023e332c67188d9211605240a597f10d2a6134809968d18f630fc46a8fdf16ca050c5928f6523c24fb4b48970b1ad6235c65c958f205e13b45f68c012b6642e459d8efd238e4fec857978d23ae52fc71197d521e20dec09a911eadeb38242a98f16afab234c9df950725f249ec85e8adf14b23c1cbb69759188e5bdca6b95c923ce420475790c31dce5f5466d4e23b04e234c46c88d51ad6235c27688db2b1e40bc65c8b6502862c947b291e127da5a448458bed0292052c08f97f1180256cc85c8b3b1dfa471c9fd90af2f1a5a3463d984d2026338c9df837b199656c48878e231c0a29b4b7a85cd2682211470e92f5205253bcb9c9154adeb609c46988db023e236446a8d6b2b1e40bc71188d709da613480990211f96490c88783612bd240fc46a82112b62))) (q (q (ReplayFast.packedGroup 6 0x56c4b6c949f22da30f4592902f058e0ad46648f85165e32ec66b97151cea59ac62987c50e1a10fcaef8fdb258a4c7ac4bc6952b62236cc1388d329be1f2408f989711aa0844a0288d710a213b4b46901b31b2332465c9475211e506463d8fdf187e3d949e98b3b21723c3c5b295e317da3c346718fd9252a2c94ac8953123c219749f6969127f63e149d896532466621493383e11d4a2964abd8b2f2e2a39d4b358c53087e619cb1e84ff271d625ec1394df11a6052c0a49896a9bf1a54c1388d311b6047ca6f9475211e5a34af1928727a656c43e493b50f5661b4942858f2fc61c6410e969b2abd5f8ead8968d304e236c9e995e3250e234c08f94df28ea065c0c397d120e6527c84787c930da4a142c797e3197625f43d590af1eca2cec85c8f0f16ca2fb47868c01239e5b6461e8f8506be5a5459291e127da5a44b8591d706b65c1c817819514da338cc6c8cc92086537cc1388d311b656c4b46811f27a6578c9439475211e1f24c36928530365622821cf812616139caef8c5325d659ac8ef8c7b0122481456f90431df610ac5978a592e2a3bfcbac8e3eafc71eac6ba97e2a50b1eac919930b2cb6499c902959129c25212a6fc695250e578cc1388db2d1a5f44ad88ce311a6047c9e993bf0292052c5b28f65164a47849f69691215e2cec85c8f0f17da3c3460091cf2b665e34a6f91171fd60cdc94287ab276a31ec7fb8cc90f9261b4bd493bf22b55ea661e970b2f521c6478f905b1e8e52149bf8cbb1f024c2cb3f8e22a50b234c08f8091043a4a14afd952ca9bf1f2446986a1242661b43d5915b187a5c2c7a3930b09ce13e42e6965b2692541c30e97a90e32537ca6e9485211e3f947e888871102129cc1557a98f5661b47a3930b2cb61874aef8c5309ce4d246e48f81276a416c65d8c7b2f525abc443888120be3e1ca3f956f26121cac6648c692cd55ea6b2d861d2a0e139c9a484f90f56423c31d896129ba5ea4a9c905f1f0e51fc39193089e8f173c9a5923310f221cc314863b1f0e3d1cc4a9308a2b71eacbe88e992b22456c3d584330852173c9a592330e661cbc314863b1ce2454c8fc515ba6165ea44b09266a0b721ec3338d752696416a943d82711a6236c08f928728ea423c46a821122b61a54b4695b10f9261b47c693d3280a235c2769448a50f456cc1388d311b64a1c19b939d11ae13b4c1388d3277e235410888db22b61a54b4695b10f9261b408f8f8d27a64a1c9f195e906565d448478187309a35848bd905f06c25554a985751a2b6609c46988db2d1a047c9f1939d11ae406c65c95e3187e2d949e98f65164a47849f696912e164efc46a82110d2a56c43e4986d1fee33248578b3b21723c3c5f68f0d1802473c7c28fdf19c65d44c1388d311aa57a48ad88db2d1a047c9f1939d11ae406c65c95e3187e2d949e98f65164a47849f696912e16084434a8ff7199242bc59d90b91e1e2fb47868c01239e3e1467195b10866173cc38982711b64f4c2e795b10866578c46a88d322b61a5408f8ff7199242bc7b28b3b21723c3c5b28bed1e1a30048e78c3f1f0a3f7c671968d02f64a14b5380912a123a0c63d966b18a619e444595fd2dba4b3ac38d87102fa0d848788e052d4e45ec56f80912a1229b474195911df631ecb6e976d25e619e4afe92ceb0e356c4c1388db27a65a349df92330c7618a4469915b250e0cac46b84ed11aa084434a87c930da047c7c698712aaa3a3cb0295311f8a417c77a9111102a4ef2ba8d7510b9a577cb568c5320be59ac97e8c7b012243c29ced82711b64f4c46a88d322b61a54b4695b10f9261b408f8e990c6a61328add82711a6236c08f915b28ea423c35088d504224f4cb4695b1280a235c27688510f9261b4a24d88511aa0844a0288d710a213b4b4695b1252a54c432e93b12ca5621646b8fd9252a5644a9886632d5d456e46a88db304e234c8ad88d706c632ecaf18c3f16ca4f4c7b28b2523c24fb4b48970b0292052c9098c7b0d425a34ad887c930da42bc59d90b91e1e2fb47868c01239e3e141088fdf023e338c74c8d6b2b223324c42817b030e5a9c0dc9449048a314cb3595891f016216c1388d30292236c46a814b22b6235caf18e9906f2564410895fb215e3d949e98b3b21723c3c5b28bed1e1a30048e78c3f1f0a3f7c59291e127da5a44b8591d7242631ec65d94bf023e41ccc4583630d425a34ad887c9277e338cc428e9d273a364c7da9063211e48cc9339194a0c75a9c05a8adf14b23c1cbb69759188e5bdca6b94ff2972316cb678c52a2b7609c46d88d30292052c9098c7b0d42456cad887c9277e32e4af188512d1a406c61f982716ca236c9e98f65164a47849f696912e1656c4c3690af167642e47878bed1e1a30048e78f8511aa3f7c67190630c6a48ca831d6cf18a659ac6648f5520c555567e5866325825552711d66b2bbe314aaaad8852aaa388a8add68d2b62609c46988db0f9261b49df88d527a6047c74c90732b22456c84781871ac2560c868515b91aa236cc1388d31d32564408f907306c65a34ad887c930da4efc10893d322b605ecb5381b9289209bc76786352d5d456e46a88d31d320de4ac88d6b31160d8caf487c930da4efc10898851d3a560c9ce81b91f6a4344b538f571ac2541c8ad8ebeabc7609c46d88d32bc6075c94155e3ad1a578c77e98032fa1) (ReplayFast.packedGroup 6 0x4f9c65d8dc720ea41bc67190b91676531cb6b8a6f236247ccbbc986711163b7aa63d88511a62374b5d88d10286232c9df88cf0b9e109483b902f11aa0854a638edeac2f31ec3d887c12c2e476c8ac947d0cf2222c7058756b0cf23646659866a0df41bc7a288cb11ae4e5c467506fb10a234446588d7277e4f9c30d88cea7cf10949f356bbb0da42bc6008b6517da295c8de88d3310a2374592966b1e1a473c468814323c24fb4b4895b32f1a42e459d93bf1196233c56f861b1e0e5db45fa97592e264834b5d906f0b9a596c273905511aa30fc10893a3188e236466493451d46338c82f92671de625844668a6f2252357a837d6bb17da61b46008b6511a2621446988dd0286295c8de8b2523c24fb4b4895b315be3c1cbb6975917ea4834857966b1e1a473cbc697131196233c30d83d718a642e459d814902964efc8378cbb23be45c43dc842b313e4a2cb8e8a6f11b6338c34a8f972c2e5acc83a91b123e65de4ba694ff2ada31ec10e92130f1e1e543c396f11d2a4ee4853933f29fa4184b58533f9992572499f9097187a420474c8eaf2b22430c7738cdb30ae18dc74b517196ca2344c4288d311ba050c52b91bd164a47849f6969130da42bc6008bed2cd63c348e795b32f1a2b7c783976d2e265d645fa920d20de32ec8ef96bb1196233c30d83d718a642e459d88d5187e3f7c9d18c4711b2332462d93452b92425c671917121023be475787b123f6430cbbc8ee723e6336c9438cd719b2357c41c902b14dd41beb5d88d1310a232c467861b277e214434a906f0fda42f2b5dc8d11196616c46b51298fce44a26afcfdf1976235c6298c4718b64d14a7f95c91df2425c8fd90812ef23abc8f990c323623b9c6af96baa2e353fcb5094bd22e15ca6adf87c10d2a4b6c7a297292c2a3a84c41553d90ae54f2752c6951d494e5e34a9396b0db61b446888cf2f722374c3688d1119e232c30d928b08561ee4c4293bf11a6050c0a581492f92235ca4190d90e1a561423388db21aa5bc47af832f20263e3446c97f3024e3fd44458e831dbe5b6c2709067243a4a4a86ccbed11ba295c56f8f07310a5db45fa91bd1cda234c0a18e2d1e2a629c8e28b651e1a4fec86c88d1217261b446588cf0c364efcbe48cbb11ae2cec592814902964a2c21587b92e26561423388db19c656c486a95bb2de23d7c8f9832f20263e34b7990852fe6049c7fa920d243a3f5c74191df187a3f2cb6d948709c231ec83391850f261e3c96093091c9a454290ec211211a070c90e54659efa5c7ac33cfad18925bdc8ef91e321023abc8618ee719b65724ba7986723f961b646d986d119e4824468586d91ba62140a4814b21aa235446888cb0f620844c36836329f251cc9f78e7d119e0f5c30d8f8d1f2e616c7bb946509ce13848028e770d7a4dcc8ab8e371c623f2c815950b224623347bf82ab008635e4b348e2f22ce3fec46c586d91962344c2d88d6a85750acaf84d879b0e4352adbcc531fbe4baa74ed08f03123a74adb4d879b0e4eb2943ca571196233453693d5236158f6c2f926ca54b485480b83e325496216c4288dcac2b233c30d935b0f821a547a28da91f5225643398f591cee13848334e13919e56fc30d87c10d2a524c9ad8f4525b63ea44ac86731eb239dc9e98e1320cd3c2e7858b42a6cf11749b391f4a66b52e499a985eaef7235494588cea2af4dcc8ab52a58a0221942b15157a2ae4a9473d54439c16510aabdd0032d5160464328cd929561ffcba24edf886e173ca4b5035911614043159034b0932c9499b533f988e316c65d974d23f653fcae48ef923ce319c634933f21021dc4c24534598a63f7c9a24f5f919e0f5c7af8edf30216216c4288d12af64a2c467557b91a255ec46b977b31095bc646783d7316e5bc4c088f5eaef7232c23184670856527c81788cf0c365244270977b2c29619e6b58c3ca90f314ca43557b91a2616c465588591aa621446b821128096216465985b11a14c7e19483192225616ec2d88ce9f2f232c20f8f96b093558cc2452c5a97a32e2c2fd1fd30bd3f6e7ef96f6a25323644189128abbf211cc0f5353a4565c92a43cc47241a316c66488d91976235ca6b95c923ce521c9a955b191b60ce408f95b0a367316c8579676ab9b57348d98c3d1fbe3be2b35d1e123895c561f68560a2db4fbcad8d0d51fd53b7e1eb851f1dbd561646584632b09625ec4b94d8b14347ccb765073a11e5eeaaddcaf12b75521e6338c69267e42043b894871d5d467e74d919e9fbb11a47ee55bb919e2b7c86795ba9df7508462353db90ca14047c4536b90ca4daa7f4c1251fd1625e11093eeaa1b29bc4668a5711964bac8e18c5b188e5084a8691aa9dbf146c7af57c38cce2144be157d3841a5f4a7a8ccbf1ea1492e600924a9bf3517c8f3901b199552f67d694bc9bef37dc6fc8edeb09f184cc27568d94de537e280886507d618d47c455e3ad7a13d47c44f0f87c61f047fc4d679f96359a725ce4b26114e0e8de9382a7a756fcaf854278ba6509aae0c2052b813d9680b92eab1271c34c495353a3ae52e4a5f8cbd23ce333466e9352b04f233cc138f6511b64f4c59d90b91e1e2d94af18bed1e1a234c08f94df2d1a625cbe88adf27b60ce47f581e7211a51d40ca8a6d1df639b49f6969127f6065c83990110636061cb4a908f0d2a628463d87ab19c6)) (q (ReplayFast.packedGroup 6 0x52ec46a82111d0640bc8bd4e8391962344467861b1ab24efc9f394bb11aa13b4a48841f11b65aec904814902963ccca7d88cb2b7e48f4af88e991d063fd427688cb0c36236ca7d96bb2ff2443c921922f26ae4b1e1e892c727b9356694a8d5906f6564446788cb11a213b430d9491083e40e6a7d88cb2b7e5b2491e86752be1356646888cf119652ec46a821109da186c7e08d592922107c27694fb119656fc91e903925a24f4a9eec8cb2fe64f72c07d3b5301e546a72ace5523ed4b169628cbaa3d761948f54ee79ce647aac32d8651ce5377eb9a8e72b1ab502cc6a56e58f865b92b0ed61d1bbe1572b70c8d50eb65b829b7d61d26dd3e46469814b012a3d9abebc1492fad47363e091ccaafb173c960866f2e3d3546600967b1aa1452eb76916eacdb087cb365443a93e40bc72494912886452a858d0b12afa580aa59d047293d5416a828e7aa3ef314cbf391fb217247da7bdc8cb11aa1eb42158717229639247bd55159196186c27385312a2a39ea7bdc8cb0c3610ac2c88f7b09ce17342d74f7b91961eb42318f7b2965411e0a4814b1eb53bee6008efaad5718d49199589277e5aaaa7ad06512aa3b5275dd5c923ce42047d290c323b25ec466c93411d764ceab77d1d92dde53d276dd1d92dde3b6aa01ce9b2ec1354e6c8903e9aa342bcaa35499a15e5a2aa94cfdf216146aea6b8ea323c642048d58eaead0b4764b779684a56b52e46f1d0c326765ec28d5d5c923b2430aa7dd4fb2356236446e88db1bc62334b5d88cb28da0decc698e992b1e54349df814b11ae40bc0f192b5302e429c467863507d654a4a4c54fb9bc6233446588d30c5a23442c6860f2ad653eac4bc21129f954a67c485b720a546ae46c88dd11b6378c46696bb119623543e4845d0f5a46aca9488d7312e052c0a494db1e664fbc8dfc21f2075625ea9b98d92bae36acc4b51ab9196234c468956b2ec53bde77b91ab17ee46fa6aecd5d1aa2354a8ddccdd23755ec666e97b0addf336c8dd4fe799b63f9a8ecccdb2f61629e5fb98a6a103338c840578daf1a4762b01d60323b13e167c291d8a3ab580c8ea51d7af1a475a858d60323ad5a0eb4190b0ac135824b775133ac123122b45d68b18915c5684781372e2947de8fb924aa06b163481a516da2da236abebd7d711b942fe85f88dca7cf4f9c4684fe99fd2236ab2dd65b11a14e2e9c588cc9aab355489955e9abd223726dbcdb72805353e8e39144af735b1c8a24de3ad76236c4658de311a62344bdc8d4f1aa2049ca6d985b11ad5ee6bdc8de311a6236446e88db2a1a5aea6f1c8cb119e184c28e88db11ba5aecbdc88d11d4e48246f1812703c65fe48235635ab8e58d26f1c8cf2f722374b5d88db11b22344904950d86f60844a36962ca5134a2446555d39196234430d87ad08561c6438a871729c261e49df95d2af732354bdc88d32d762374a8690b51bc6233c8678c3d16ca295c8de93831cda2c9499b96912d8e2364a9488d7240e45147c28c011f5a32ec59788d121722bc446d8ce3199640fc82b8c7b15be46d47c898d52c62475ca5f91e321023abc8618ee719b65724a6b96f7188e50848f995bb16764b740a18125024e3c8282bc8db03be415aa86d50d2f72234cb5d88dd11b254a446b88db03be415aa86cc7b18a6378c46790cf187a5ee45b28a57237a4e0c7368b25266e5a44b6388d92d7654a446b9207228a3e146008fad19762cbc4688af119c623546658adf236a3e44c6a963123b252fcc4f91e32a1a522282bd05729b23fd4b82552991962354a5d88ceaf73235446897b9119d378e46588db11b25aec46e90a1023e234c46a8de32a52233c309812130c60dec78f917b11a252ec817842b11ae538c91a95c71fb9378e46d88d92d76428408f88d32e622342b6dc6db0aad574ea4895d309c25b6a6efcddf1bc5496eb0c95c724b558d67b98e769da723542158ed32c6a3ce2c42d6db25130f2c9445621967642e4b1056bbad762344c4288d52f72233ac42d88530da237449388cb04223f54468985b11ad5deeba2930ab0db232c468986d2d7611a4bbd4f15964a46b2c36d6bb119661b478a88dd11a20844c4293bf119e616c28e88d706c64e3476f8e129e2b232cb5d88dd310a3c540a188cf277e11a4c274f1591a25aec4678f15238a232c46896bb2e62616c46b88dd06c661b41089885277e233c315851d21ba4e5c9d188650a024c3c34a917b2b2241e46ff905d2582465433787751c9645a28e2d7b911a93c5652b88d12d765cc49c19885237a39b446790cf15e22b7c8da96832162237478a986d215e30045f691c52392473cad9978d2c165c4c465985b19762fd4bac920d23be31ecbdc94d7268d4e5e46896bb310a236446593a311ae183c9df93e71e8a4e5c46756bbb0da2344c4293bf1196234c46e96bb2c2e173496186370c4e233c1eb861b09ce5514b1f90551eee3984750854d0a9e6054a9e5617ad7661b446888cb2c2e233ca499728ac2f338cb5d986d215e30045b28bed14ae46f4469988511ba2c94b358f0d239e23440a191e127da5a449df88cb084a173c21b88cf15be0f5c30d8f0727ce45ccbb684e12c2e5aec6df8f6930da42bc6008b6517da295c8de88d3310a2374592966b1e1a473c468814323c24fb4b4895b32f1a2b7c783976d2eb22fd474f91d7119e4efc46585cf0c36) (q (ReplayFast.packedGroup 6 0x186c43285012fd619e40dd831d2fe653648899067024e049478c95a723323b7c16b9161224d5fae9b794ed21a147d694d8e751f8159068a596ed313d57e64189544a1a3232c468985b11ad3f266008efb2cf6627e7ed952923554dbe46e88cb11aa236cb5d936f023e627c7e488d72976233ac4fd89f26de065446d811f1196234446a842b1ab253ecb5d8679119e186ca5d88d7063a43443d6870d0f82624c34a86e92bf25f2cb2d93bf2c8247d43cf536f91b6232c46888d508563564a7d96bb119e186c3d6870d26de075c28094bb11ae0c74bf594d92fe6587409395d1205e52ca9b7cd5911aa1c3446587ad11a2233c30d88db085653ecb5d867910ca1f049b7888b2976235cb3593bf0296052495594db205e049c7fa8f1f29fa4e6ab35cd5911aa42d452b91bd164a59ac8f09383266e234446790cf15e22b7c8da940b1ec6353c61e978f21722cecadd96e32c62508c465842b0c363cec3d694fb10ca19e43e0936f31263e04a4994bb19765b3c537870d18f65aec741851d1d424af45b2909d2dc24d3473d8efb09ce5bdca4891ab2c663c9a741c8d5119e232ca5d88d729f621946ac88d10856186c3d686790f824dbc38695d11d063c9ab19c2d719915e3e46588d51e76356446d96bb02865e3c35081e32c6604948d2578f82865e3c817949eaf1f5e3c46b96bb11b60c74bf988cb11a2235421588cf0c361eb4a7d88651ab219e43e0936f0e1a5742bc7c8cb11a25e3c6ac55d191a2232c467861b11aa10ac6ac95d11c923b4ca8a94909e7753ec6ac96bb11b6077c46588cf11aa222ca5d88d729b2049c0928f3b20ae5aa4a32902f2ba55aa674196a8b13f234446688d5313e233a9ead5112d09378e8408de31d5d35666ac88dca33f3004b615731a9725cc2893d71f224d39565928e5511a15bbe62d8e6f29ae3a8ca5c95112d425bbaa58d4b1233e39dab98d26d23b1356646d96bb11a23564b9888d3023e4f54ac381951f224d9c0a49858a6cf3564468973111a6561c0ca88db023e3e449ea88cf2db2232c46d811f26ce234430d96bb11aa1eb42158f3f1bba616474098852885561e4688d592e62234c9ea96bb2b0e052c0a49858ab0f4f54b6c88d11ab25cc446988cf27aa5aec46d95870d2a047ca7d928319762d9452b91bd164a478446588cd14da4c4c99b96912f721f2422e861b18a6235461e87ad0856462c73292891f0248d446588d50f5a236cb5d91931b56536291acb3b21724aec8dc96311f0a48d48508c7b280633242c794c91eca46aa941c8cb29765b6446a53d591a2236c6ac973111a65aec9ea814b02923ccc94196bb244e236c4688d592e62234c94397d318f6232c46788d70c364f549df97c9187e314c7ef8b6514ae46f459291e115be3c1cb6393372d225db4a87929b29f6406c65c811f2c6256dc8508cc923554a1e46893d51ab25cc446988db2d76052c0a48f33250623446ac973111a64f540a190b916ca2cec56f8b25250e47cc46588cf11ae186c9df97c9187e314c9138fdf14ae46f48f08f072d8e4cdcb48976d2a1e4a6c46d96bb29f6406c65c811f2c623becadb934523be517c8508cc92b9247647f390c31d5d4f5646888db1ab25cc446996bb27aa075c94153d591a2232c46b88db1ab25cc446993d5023e233c91394bb187e42e4b5d97d318f62d9452b91bd164a478456f8f07266e5a447ef94fb203632e462997b925364f244688d592e62234cc689226a7932cec95d91b92c6256dc8508cc923554f5646d8d5911a25cc446996bb27aa075c94153d591a23564b988b6514ae46f459291e115be3c1cb6393372d2229b446588cd27aa4f2485c91b92a1e314c9138fdf11ae233ca5d8c3f2536236c469811f29f6406c65c96bb2c6256dc8ef90a11992478ca8e8b3b250e47cc77d93452b9247647f390c31d5d54764688d592e62234cc689227919e2344a7d97d111a93f0697591aa9ab3234446788db2d7648246ac88d7063a3f04ae9902f244e564449f837b28ca3a9c0dd95c32a9a0dec49f95912d76236c46b831d0296052479997f329f65fac9df88d11196186ca6f96c5119a5474abe91731eae516cc62824127026002913c8cf1ab23f04ae988d7205e5aec46d88d12412052c0a48f3322f6087c7fa94d8aafb1404abe551d91ae5aec46d814b02923cccbf593bf29b24e6c7fa5465ad76236c46b831d11a248240a581491e665fcca7d97eb277e1404465861b11aa1eb4215961d27363fd4a6c539b9196234421596bb11b6235c18e94fb0a0206dc893955b2736173ca3255d3ad76236c46b88d12412052c0a48f332fd6232c30d95d3127e0d24a8e8ea729223d5c215945b0482489c7fa94d8aa3b53ec28088cb2b7e5472ae9d3bf11a25aec46d88d7063a48240a581491e665fccbf5901d29f6140446888cb0c3623543d6842b2ba658749554fc19ab2233c7e08e8311ad3f0646788cb1ab2235c7e088d511a210ac79395d30c3652442708f7b271253ecadf8e771c6e4cb2c42c8cb0f5a1c54c428e9a9d0724fc741902f21ed3a0e46595bf29f6219449f8501280a547646888cb0c3653ec46a8f7b085652442708e9b1cee4e2471b86752a39356646788d12412236cb5d8d59277e052c0a48f331d0656441bd88cb11a2186c9f388db29f65aec81c96c9083e19bca419357258e39ea741c8cb119e) (ReplayFast.packedGroup 6 0x3d9c8ea55f3a15e551a7b3cf6711ad5b563e086950f56624c33c88652daa4c2a919d23311b54c16a4294a328353d9e34a87ab11ba050ca7683812836464c7938221043e52149f78f6725ba423c46687c907d64c14af992b926164044c419320a467233c34a91d520521eacc1392332a7e17a42fa85f911ba050c1c0941b23263c9c110821f24724c8c9f793acaa7f48cc61e8695215e475481487ab1976235c5f69734a75b4ae4c4196c4ae6b2d94c1390cf18a631ec57888dd02860e04592941b232660d4110821f290a4fbc96e947515be233453681532e6a537cb8693ad266e6354b4897b92a7d48ce8ea88d729da2372ac4c7ab0d32196cbaa51d5a3aa236aaa4c42911ba1eac31a95492b1248ccac893bf2ca65384811949ea83f507cad44e79a9f239e27d8c6271f6139b69618ff2ad0b314cb0396771992316c7d69684a90710ac30d9482a3ab475461e8bed304e2bc485c8b3b276e2b7c78488cf219e5fd47368e2d239240a465d88d718f660ec38690b52e7640a4c1d90b523aa30f45f6982715e242e459d93b715be3c2446790cf2fea39b471691c90f5632ec46b8c7b2d9e233453793991e0e5c347ba93fb224239d4a1194bf1ae633247d6869510ca624cb8087c10cf25b545b2930b2a8a20048d0916f29264f4a8b7ca592f0e5bb48b796f729ae517c8408eaf2186476493694b923fa2c94764573b91b2332c7d686952e022d94b4893fb2e7646e473a942323562c94a4596f6ae772bc456f8f09119e433cbfa966f1e0e46d4537973b14b147d69fd91f49ae72fb457890b916764edc56f8f09119e433cbfa8e6d1c5a4724b678a6f1e0e3dd49fd90b5187a5c348908e75284632ec63d869510ca624cb8087c10cf25b545b28f8123565bdc6b9914aa243233c86790b916765b8c5929680b077475461e8bed304e2bc485c8b3b276e2b7c78488cf219e5fd47368e2d239240a43d58cbb11ae31ec6298b2525763dd49fd983b11ae475461e8adf119e40a43d58cbb304e2bc4280869529be21944668a6f2732448466495bf16ca56b44b497cb114217b42fc8fb32aae3b5c991856b205e21cc80497fb29f944865f690b916764edc78490cf2fea39b471691c9164a4aec7ba93fb18a65c34b4096e31cea3e14af08c7b2c0e5bb48f991ad16ca29644b497cb114244842f688a307ae637c95298571f8160ee85786952a7e46e4b718b652d0256ec2f497cb2e1a2964537842b307654cc985553f91b23eb466588dd1cea3e148d592eb2386316cb3b8d6f1802429417795452aed56fe46b8fad197631ec5f690b916764edc78490cf2fea39b471691c9164a4aec7ba93fb18a65c34b4096e31cea3e14a5f91f32dda45bc62d91c329ae517c8408eaf2186476493694b92fce47ec7648a590856186cadf9483277e594ca9b953ea907319c63487710d2a1eac46b94832aee405caf98d6722495a16a5c945f24da5a12b03cc532c0e580c95a53c3919e433c56f8b3b0f562bc4b4095bb2e1a2964537845d08560f5c30d8635093a128c9e152b598a650ec62d90af2ced50eea5f8c532386535c8d595c919ae33648f3883b06164204a1d92b51d5d51cead98d6f2e1d47565f6982715e242e459d93b715be3c2446790cf2fea39b471691c911ba235cb6c937727f635ac46c85010292052c1b182112b4e332459295e91d323f7c8148cbb18f642bca6f88cd14de4e64b86960b2d0257848ea88cd010e0de4108988b29f20aac86a947328ce45b4946804303fa50d474e963aa3ab30049598d6f18a64754aa394bf25d6535c8d595c923ce420475790c32f624ceca5c8c5b2d165de478a91f314b22d9423483d71142637c4519856ae1f4754aa38fc0ad1b0de446682ab0086503c7dd94e91f2a400a814c8db11ae235481494ed11b940a68148695215e300446b88dd11aa0d8cc1390b916764edc61f8cbb17da31ec7ef82111ad65b6480e8b252b4e23646649591306a140443293ed2392473c9598c53253652fcb46862b0bf25c3c0b08eb7261e4a746ff8f9507da43ac922568d98a642bc60088dd187e23545f68b652d225c2cadb94d72b92479c8408eaf21865ec499d94b918b659dc6b7976d119e5a348d452b391b2219428095910d2a50bc3e0825704a63b7c959988d25b60fb4b26908f1c5140a65f68c7b2051522e8a591f32d0256ecb868a59291629ba9bac8dd024e049478c93751cf140a6c1388d511ae622c46e95e9203a4b241bc96d929f242340a490291fea052c86a928d286a314c57890b916764edc592983527da47246b588d91ff64e94ac88cc906c60844ad38fdf187e32ec80888cf15be433c78497f526ee4fec94d96b9235656dc73a976d2c165024315970d1f1247a453756b991aa0d8c66b8cd906165ae2a1ad59104ae094c98388cd008650d2a33c127024a519a783d1a915e2233c56f90cf2e1a59bab7dd5631f025074bb28569211e5beac13d82711b96026043950930122332b9ad7351e0e29bcbb08a58ac7b58f48ec57bfa57a44329c7d38f2f7d4dbe46e936f11a2356446d94fb2d76232c868831d06c606ec44591cd03ae14046c792e120225fcc4678127024a186c7538f1920ce569c73c96df25be3b7cab29126a39b236c868936f2d7647340f181dd211a5b628e6cd5911962344a49936f21a2236ca7d83631116473446796bb1d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2364665988f180236a434a94b71e8a3d041f18d6f1cd2217c61f91490d7e551cb3b95290f4e1ebc7ed92ed2356336479887eb1cae4152acdcf372466566c9198e7b230a3cdc42884ed1da23bb49f2559b91ba236c46c8e7b10a213b47aa8695272a1dcc72253ab91aa52bca5b57f18292052c46c88db2fe24eac7fa513d886e5b3c280943111162334a758edf010e4efcb29967522793a1679b9185304e48ccb6787c5087e3a126f2c85109da4de48868ea12409623e46d832f02960524c478ea12219533e0a58149299d3a1646e88db11b218d442884ed04224b048018f5531a64efc34a8e870f661ddc3bd8e451d0a0f541ef84bd1bca566c360935f2a9e45e47e5865d1e9a140c89b94cb21da4af2722ce7b0cc6391487e93a11c9e42947d454cf82d2623a783cf0723713cde9198f37230952be43d87ab0cce52ba780c8cd273229bc5b28f009e6f236c42884ed1e6e2144a1892b3299d3cde46c8d6b1eaa235492687ab0cce1c3479b958907aa15a4bdf54cf91aa49343d58667257a4244a67987ca5675b3c46680870a022374c4596d91ad6407410895e9277e052c0a48379256639e486a8127251a50d28c2c8dd304e42e459d93b7246613b45f68c7b18a6461465c94c311aa30fc7ef8d8914de3fbc8d48ddf1c5a472478b88d919963d54c6993bf26ee45ac2e7927b22ea18347318dfb2eda525c8fa8e671e622294c1991ef115545aec1388dd230a3c5c46c94c311aa634c34a90b91b1229bc7f791a926ee48cc7aa837b19962fb45788b3b276e377c71691c9119a08447ef8c3f1972314c27690cf18f645ac3d987b10ee629646a996e72c163d148fa8fa923a609b4a27516b90a23a1a78bcd8914de530c46a8fdf187e4614629923309da31ecc138f171eaa3bb4c69916b277e2c9440491050b9e45d46fd94969e2f609c80d8ddf235238b446e82111fbe32e485c8b3b10a213b45f68cc91e2e3a94c138bed167642e47ef8ddf235238b480d8f170a024edc8e4939f23ea173cc1391a9217223741088b3b31462c946fd92bb23722d942f493e89d4b4f6c1f18e7b0cc619bca98905f2d91441665c8c7b17da42e459d93b71bbe46a471691c911ba3fbc9bb93fb253652fc27688511da2406c88283d51f322d94bb68e7525d6535ca2f90811d5e430c8ec926d2972316c8a591f3307a3a9452c539f96763dd459292ba9e2f4edc8e4862b16ca3c1cb4891b923e93626a6188d51fbe30fc8c28cb918a62374c1390b916764edc919885109da2fb463d93b11b12609ca6f4d8991b2332c7aa98d3277e2c94c1a93ed2392362431a885109da173c78b939f24f641dc27d8e670c1a398c20d88a51cee229c32e91ed21fa3974c194d898d2a3a1c3d987a70f5e1ec452c91bd27064ddc9fd929b1aa65af4b858e6910be4bac97691ab20aa185ca5a4d5391ba236c46c98d30292052cc4b837b04225e9c8528d53065e072c6c397f11b2a3624c0b81592c5e565c8ae4e87a72a39ec1ea86f30d7d583e91e95f0a987461462988dd304e2bc485c8b3b276e236c919885109da433c5f6887b0f56199cbe890fd2582233453780870d2a46a46ef94c32fc24a647168a5923925b9cb378f6327f6583c60095b32c16021c46e97d12466214443d84ed0cce408466590fd0f5632e446d8bed18f6609cbf09783272a4a6486090171cf63a1c214953b215e583c6008d6f2e1e5a3c06d91312f4a3854991560f91b2214496490a50da20aacb0782ff28b257bc7c48f2b007e3eea960c695276a214443d84ed0cce5f4446c87ab11ba4e5494c8e7b258210a470884fb24163b6cc694e11886618d478b98a31c2208449054edba77e4c8a8c2d233304e461476d9233304e47548c24edb919a4e645378b25246652f46299827219e31ec76d8bed15e242e459d93b7164a60d49f691c923524aec7ba93fb10a213b48678c7b10f61eac33394bb21222964c1e96e32bc2580c3d588510cce42447ef9017249a4a6491e86992be1580e59294bd18a62b7c8d696ed2c12580c97594d71d465e2c7648b652b5a17a42fc98bd2c9d3b6e46a8c3f1fbe35ac664951197da2bc485c8b3b276e60d49f691c923524aec7ba93fb25362b7cc2d970d14b2582c8d68e7522964bac62d94d729723a8ca8896a11db55e2e62991332403316c7a8cc53297254448408eaf21864764b508f51199248046b5978aa30b2fb485c8b3b276e2c94c1a93ed239223646b588d5297629649c192bb1eea4fec3d58c3d1eaa52f4629885109da31ecadd96e31cea3e14bf391f316ca56b42f488a10bf2228cb90918527be5574a2685d11f5e5f843c49068afcf332c46c8c5311ba236c5f6914b18b6470ca6b8ea323c6420475790c323b25a84a5c97e72aee47ec8529778a3ab609ca6f5233a466233a814c63526c548ce5f69233304e235c81491d52952236c86e8b6515e22b7c78494371dce3c3473990b51b823714a55931b197631ec46e8143255a233453693292466609c1f5863526d54ca6b8688d919965a0cae79691187a2c949fd98d51cea508c99491ab18025bdc85796c2a55b43740439734a953236c46792332052609c2b294a90bd217b42fa85f9255952a68ea9029197652a446b52ada55a3b5ab9ac19102864b74b3a8ea126b552a63d58bed11ba53b461e94a90d2a5cd2919c8cf11b640a491997012052) (ReplayFast.packedGroup 6 0x13b446e8bed276e47247ef8c53203648f4a009897199247d4280901b119e433c7ef8c531d32564459295111bfe526c61f51f599725f448fa4f1591b2332c6b58cb91eaa3c5493d96ed204e4f2cb87509797da609c57890b916764edc56f8f09119e433cbfa8e731c5a47249bb985b14b246d4b378f6327f63f7c62991eb18f62d948dc95e1212e4ddc80d982715e22b7c78488cf219e5fd47398e2d30b629648da8b3b2cde3d8c5f690b916ca46e4af093b723924fec7ef8c5323d631ec59295bb23e65bb4af995292b6e535c751973117da2d94c138af115be3c2446790cf2fea39cc716937730b629648da8b3b2cde3d8c85c91b92bc22c94add91f32dda57ccadb93b723924feca948c7b29ae3a8c80d8fdf2f164754780573199725f44a2f8c3f2102452cb988fa4a12f23646658d6b19722c94add91f32dda57cca9495b7297e535c8d595c92682479c8408fa521865ec499d94b918b6452c8998c3f25823c02b98cc5b2e62430a9bbc8dd04222fb4c138af121722cec9db8adf1e12233c86797f51ce638b48e48fdf18a647ac63d88d719760d8c74c94051ad6569cac8937711b233249fd8501212e183428e862b21ba41e4931932b1bfe174c23488cd14de529c813918114b24e64b0594331e2a5784b1d509797da609c57890b916764edc56f8f09119e433cbfa8e731c5a472446e88db0422235ca02937727f635ac6648b252bf63a64c458cbb1fbe314c5b2976d2bc2425c6b594df11b1425e4668a6f2e1a5a048f996ed2be654a4adb94bf29ae46acae49051212e42047d290c32f624ceca5c8c5b22665de473c80872d1949a646e814331a147ae8f588ce9cdb3dac7365301a60249a485253539f6e4d4a9b0c8d91992406c8d552978d2a235433387ab10f65d5494b97e129464d8482e93a7085241147009003231a528c2e3923109f6236474d81c92af1533ec138501299e36448538f8f2c1958eeb76970e9b2323346c888db02c2533c85383352f7658ea8facc3f23e93c1e5b28f06b0972cec5788adf30b6612a76fc4371dbe53acb2251eba3d644d4919918510a213b446e814327564ab446695cf226a4eacbe88f3711a9573e46c95cf11aa21ec333926921fa3874b8088db304e40fc46e88d902863cf4aeb8221049a4fbc88e9841214e60629d5d13524664eac8c251eba26a609c8c2856511b648cc42884ed17da2bc446e8f370286235461e924d10f61eac33393ab197254c493490fd2042236470e8f3d2bae54dc11093ef2c021a54a42920514b24e0cc3291eb2a2e17b42fc8ed6aa2f237446d814311b23cf411095d727de332c6299341219e31ec5b292dd1e1a2b7ca8b88cd14da5c3495e83eb0f922c94b4198d51c725a448fa926118ce08f488e53ab91b63cdc46a87ab10f6493446e8381028621442769827275645f48bf8221043e0b041638695260a4fbcbf092052232429c7ae88a10bea228cb8c4f5d8f561a5498281430702538442892dd1eba545c466908f257a0fac3e4923b1f121b7c2818eb4a26b609c8c28565246644d46658dc11b8a55149d08af127d62cec9db934111b621448678bed18f62374bc1975b16ca40fc7868adf30b63c2452c943730ca46d4716966f1ec646e49fd95e5304e461446e97832eb61594919913515be3c24a1b90cf15e2616c52c98651c5a2cec8da966f1ec62fb45b293eb237257849db8f0d27f6332c63d8fd31af646142b29233226a35ac46c4d7b99722334592939914de2d949a093eb17da609c5788adf30b635ec52c91f31e023bdcb049133313d579646a8c3d249a21ec3d586670e1a42d473a95e521224924a11942b09ea17343a287432f561704847859d20a550aea1587e1197246acb7b90a52d31414ea7995169fa713d49838635087e3f4cc3f5783b04e46142b29233226a236446d88dd199637046e2954527422bc49f58b3b276e17349a08851219e2fb463d8c53214a300485786952cca2d9481f8f0d239e5e0c5b288dd1eaa35acc698fdf19724efc5929053306a29649f693832d225db4a39578391aa30f492687ab2f065f846ba97c314b24e0cc328e2d2d2256ccb85978d1c4e32e48d591c318b659dc6b791b91f8659ba713c565226a23647aa954509ea1f84af88dbd0d921b2c7138f890a5e423ca79937aa30b46149c58e852716461446e8143252a48ca742c8dd028648cc74288dd02866342742c8d510f65f4493f953711b14a56ae29295232649fa9c5d185271648cabbfc3d52efd4e2e4288f37296e23529d5c8dd11b645f4a4f8221043e0b1c9d555099cf64d5c1ea8de5010e5424466863527153cde46e814331a14eae9f79010a30b48cc428918527563cdc65c918524663a1489e88d922ea18d43e288dd11b623642e784371b8e36fc27682111eaa634cc5193bf2592385c76f86951cc6185c73388830eaa5d0a8baca6f31a6609c91993bf1dbe399c5f690b916764edc6ef91a91c5a472446e8fef26ee4fec59288d9199652bc61f85cf09da31ec7aa87530e9249ec8ba90530c1a398c30b8e0314b22d94bb6983d2bc239d48f99641296a1e9c37791469d0b3cdc65c918511ba609c85c8b3b276e48cc42884ed17da31ec8138e85119a29bc04391a91bbe38b48e4959b1b860f542b48f9916ca3794bb69691277e543caf08f410ad20f5446e885109da3c3cc4793e49e83)) (q (ReplayFast.packedGroup 6 0x595456f970d2d0247ccb3d8efb18b639bca6b8ea32c565a149518cbaaac7609c86795f3164a30f459d90b914de3c1c5b28af11bbe46a471696912c623fbc9e0950f18a63e1463d95630c4e2b7cb86968123e63bec6298c5b1d2a586ca1d96ef260232ec85688511f89558e74a98270a0229bc46e9015063a4f6c1f697652ac640bc439949f1f5e05240a58ed71e665fcaab1d82727b60f8c86795f3164a30f459d90b91e0e2d945788ddf235238b4b4896311fde4f04a878c531f0a1eac63d96552ac62b7cb86968123e63bec9804f51964a5a147a88cbb249652ec52c567f91ba0dec8178f27225a087c846562bacaa319cb1590172cfe356c97c947f006a3cb27e2cfc5303d4c066298c5b28765bbc65d95f9202d405646d869511ba40540a1930124d223543d591eb304e464c3cc85e70bd617dc2f988cf21ba235446e814323261eac1c0941b1e4e087c110923927de4ae49bb930aa02b1a54934901511ae609c98088d523d65c04c0588cd119e18ac2c688dd0a3a4d8c4289296a02b1a5480a5265a4ca233a80ad26911aa4054c1393010e2a1c5c92a94a311ba16343d593ad24d2235480a982726021c5438b92550c561eac92c972507c6371c46753ad91b254dc1bd816930f2233cbe5934b2759371e30697cb09c24c2c6e3972ea02b1a54c1391eb24d223543d593010c5640543cc85f7285a237496496db8dba5b6aa16cbed304e2bc485c8b3b276e47ac980942d14b261949c18e2d239249a446a87ab23125b9c53788cd27323c2c7ba93fb0f32179c80a8c3d18025c2c85787c12d6e1f1c6298f85164a48fcb718d6f2cee4dec8579269187a2fb460090b9304e2bc48f588d50f564624980942d14b25b9c59d938314de23349cc8f0b202a1f04592923f2dc635bcb3b98651c5a3dd4b858c5318b639bc9db91c927f63e1463d94d71d4656cc3cc85f708fa179c315850126a64964432855f19760f8c70f9684a6f723647d68ccb18a6316c7378b250b1a42e459d87ab18f646acb778cbb207a517443d937b31ae5544c3a97e69c3f319c63490170eda387cb97530191ba236c8f5926911aa4c040a1838129c21eac8be821f04424fbca3a8191119a1a548c4530191ba4c0446d5001987a235497591c32002405a9bbd8832aad4c0693488d50f56233c9809377249a199c428958921221c54b07537796ca609c57888cf15be3c24a1b8e731c5a5a445f690b916764ddc93488d52fa22c9495d91b92bc24edc78693fb219e30f463d8cbb29be233453793992b7e5c3466496813142581aac4c8d50f56493443d866710a257e4ac490912c1d4c065f68b65304e2bc485c8b3b276e3c344678adf1e1250dc7398e2d2d224fec867937718a649a446a87ab187a47ac81f9301164a4aec8dc8e751f0a3e9c8f996812b765c3452c8a6f08ba3e4a980cccb17da2bc485c8b3b276e3c344678adf1e1250dc7398e2d2d224fec8678c5311aa1eac61e8c7b11ae616c43d866709da214452c9091236a59bc8dc8e751f0a4c04baa87150d2a37b494c93951ec53e9e46c8fad1996314c46a87ab187a2fb463d914b2fce316c73791ab1976493433388510d2a3e9c8488e272fc14c0665c88d718a64d0498091ab238642bc8cf8c5aaeab235446b887b0cce21443d586952ea94b4e46783d50ad24b4cbbf5377a3d649a4af988d4aeff5dfc4675269a4d247ac9bb97a72d8241e495988daa0f3222c2c690790a025b947d0862b2eb6235ca18945d1f6e4954802987d28ae5ba4a34929f0b42167c3d3903529ce198c4239530ad8323646b588d711b22374bd3862b0b1a4ddcbad96c123d6233cc2d8db7317e1474932885109da0f5423e910925523d54c69908902b644bc34a87b31d0d4aa646c862b0b1a371c21b85cf2552621cb9c95731e5e61fc28185430a825fc48028f72af4f2374bd394ed20365e9c9bb92b311b5406ebd38d6b11b1612e46790cf119a29bc9cc984aaf4f4ddc46b97a72afe4f92bd3cb65304e2bc49bb97a72d9e29bc6ef91a91c5a5a445f68b3b2172233478395e1276e3c349fd939911ae406c65c91eb18f6233c56f985b219e5f4452c9787187e5bb4b04914b2a523f6ca5f94d728be42047d290c31e0258f2bd3c8d92afe5e9aaf9c7c10d2a1eac38687a0af4f5e9c8578c0117da2d94c138af121722cec9db8f0d239e332c65c88d711ba4ddc8f58c7b119e2b7cc2d90cf1e122964bfa9865236a38b4b379691164a46e4ad995bb1ade47ccaf995292ef252fc8998fdb29ae57246fc91ff1fa646ac9608cd7187e47f475d51ffa15e332c63d88cd14de4e648ff9335267646ec7d297b121855e9e46c957f11b6236419788dd304e08441bd97a7214a625cc6c958d06c205240a58d871dca044c77792e11b3a421a9bbc8dd04224ddc0a1838122f93c2e78593af2cdd60462808cd71f5a558cc08967d31c64604a13941ca53b219434a945d0a021634315959130aa41e46ff929d0cde17442e58e7b232a402441595dea75b4eb49914f63a69639ea9bbcbed304e2bc485c8b3b276e2b7c78488cf219e5fd47398e2d23923f7c62991eb18f64ddcc2d84ed14b246d4b378f6327f6425c306851d0c56163486e8db724c64cac7a9847d119a29bc9cc91af2dc6578478a88cf219e2bc456f8f092fea2cecc2d8a59236a59bc85c91af2dc639cc7168f6310a2) (ReplayFast.packedGroup 6 0x475ca6f88d91f5a332c63d8b252b7647cc77d96f7235632ec43d96512bb61d243a393072ffa13d47a2527fa1722d94c139383202a237446790cf16762bc456f91b52cde46e47d698651c5a5a4460090af237a4f048e78c7b18a635ac5928c3d2b7658c48f98f851df6316c73794d723563a8c65d91e310f62144aed908124fe3abc86191d92d4252e4633961f04ee1db47f993651f7d3d667ac97819e8a5e027dfd2d31cf539563d5948511ba405472a988b1f7e35ac46c4e55b04e1eaca428b3b11ba42e45378f0716ca2bc46ef91a91c5a5a4461e9631202a2b7cb8688cf219e3004ba490af1fde4f048e788cd273231ec592968123e63becb3d90b11caa42d4b7b94d71d463efc46c8ccb1f5a46ac8f18cbb210258047578a592186492c8ec91fd2e05395660090af16ca609c53791a91fde4f048e78b3b21723c1c5788ddf1c5a5a44ba48c3d2c622b7cb8688cf219e2c94b4091f32cf642c477d88cd273231ec6298c5b1cde535c751943b11b2332c7d691ab23c632ec84096011d5e29648618e552499622e46e8b25311640540dd8c01304e2cec85c8a6f1e0e2d946ef91a91c5a5a44ba490af1fde4f048e788cd18a60844b6c8fdf1ad640740a4814b2b220de479994db222e049c0af8cd720a25bacc004fbf8f82233c4328679312636a437484e70aca551435886b31f7e4434a838ea11cd94936b5091d8a877609c59d88dd217229bc7838c3d16ca2bc480a8adf2e1a233c8678b252d0247cc77d8ddf235238b4b48963118a6316c7378c01215e3fbc9e091cf2e9259ec8588c7b29ae3a8c46693990a0250ec2808c3d219e300485791a91fde4f048e790b9167631ec5788cbb258a493491595f91ea24af4a669016a87750ecb428cc918ce31a4b0f8fad04ee517c8408eaf218647649368e5514b20f5c7f994cd2fda405a7f9c31d1d425fcc88c81e303ba0cb4193908d26223fcaab1c8dd0f56558c0a1919323124e4446692dd024e04948d25563a02a558c38693b70e2e1c54a519827119e4af49c797229d8f2374b36837b2a5e049cb165723919a0aac46e966d03ae0c7480895a31fea4fbc194833503fa0804a4f835f2e454ede5b2982721722cec9db95630e1a2c94c1a93ed2d223b1c62987170e2a528c46e901518024514c0488cf257a4e3c4668a6f2dde3c1c61e974903760d8c3929199280a3f7c6b595a7269656440a4814b11b2604488b56efb04e558c4678b6521722cec9db8b25306a4fb4b488ec7228a30044668a6f27323c1cba496310e1a314c7c2982711ba42e478387170e2a4af486790af18022c94a518b6518f62bc456f970d2d0247ccb3d8efb18b639bcb778c5318b639bc7c294d71d46433c85c88dd15e21404a6692b519923eb41bd98d91ea261e49df97e4addf23646658fad06f663648d596ef30f24efc65d97e509da2144bbf538f863a2374a8d938f11b23a04b0c98d92197432ca8052b5a56a4b149805563a02a0c743d59189119a558ca7c95630f561e848c48c012d6e1f1c46788dd2be65b6480e9591119a609c1b1989711b214040a5901502923ccc43282111fbe314c59d90b914de3c1c5b28ddf235238b4b489749164a06ec7f793c12a1e0c7474a97f31f62586c88b5375a6ea4ecaa7cc8dd29f2519c8085117a02a3cccc1388d90a02332485790b9063a2d9463d91172786049c8f998012cf63df4b8796c91975558ec1387ab272246243d09015063a558c0eb97f31aaa4efc46e88cd259259b4a4f96db06be423c7a18ecb28ea35fc87a4d558f564e448c49563119e1e843cc904f0f56237480a92c91ead35fe9f78d7f1aa93d5e46e966d063a075cbf988cd2022568c09381251fea4fbc19483351e3e527c6aa806b2bf640bc1af8f57281e41dc8078d651c1a5c52ab1cc3d16ca609c3d5918914de46a47f793c127222cec46e90b91e0e2bc46ef8e2d2d22543c46693990f42405418e8c7b2c6257ccb5b8c531f0a2c94ab193bf293e233c56f835f219e5c34b4091f31df63634c138b3b21723c1c5b295f3164a2bc456f970d119e433cb4091f31df6377c8d48e2d2d2258c46298c5b1cde3fbc9e0950f1f0a31eca6b8ea3180259ec74a87ab1bee5d2443290cf0f8e42bc85c8b3b18f62bc4b4a858f18a63e148578c7b07c60fa436b96532e6e468465d9685256a405c66488012a895a569ed908f0c4e53ccb0d96c520ca405c7a84d8d91b2332c7d695d731b208849f794751b1a0664b779119064e5a52ab1c8cf1d2a609c867956311b23eb466595f3164a30f43d59391167642e48c48a6f1e0e2d945788ddf235238b4b4896311fde4f04a878c531f0a1e843e388cd202a31ec56f970d2d0247cc77d8c5b2dde39bc81e91ab197613b4428887b269258ac7c3978187aa5e02ab1c8cf2be62c9461e98270f564e4459d90b9231229bc7838b6515e2377c8d48e2d2d2258c47f793c12a1e314c7c28c012e921e843e396b7215e23349cc904f202a31ec8678e952ac633247d696550c4e2b7cb86968123e659ec77d8c5b1cde535c7518f5110ca40f490a90ad2e8a3e1c4258e912cfe202c7629476ae8b219481e92152c5642b47c397451096202c7485655abe64054c1393db07da51dcb3f982707c6433c5928c3d167642e47838b6515e2377c8d48e2d2d2258c47f793c12a1e314c7c28c012e9242bc3d5901518f6))) (q (q (ReplayFast.packedGroup 6 0xfb470f81d7202247c4b3682ab222656f40b1949f06520cd4035835b06be5f1270fc8d9304e54dc31588cf0a3a3adc1f688d50c1a4c3c46d88d70a02157c70f856d202a5c8c85c8b3b15e22b7c78494371ce6549c59292bb1eea314c664831d1976433c2c68c3d1f3e31ecc07914514de4a6cb8696812dc64f1497591ab20da3e0401a80db2236173c21481f32ab5546ea8d88ccae47236cb918c00a9ef25a446a887b0c5621949a9930f231e1c5ca7b8de92f2239ec33793871c921dcc3bc8fa8a54f233423b92a6aa6f54dc46d4ec182963b02a5dcb2529763ab4a0551b398a630f48d991c2aceb423cb3a4e7d824e078c7d58e7ca3e359b48f890469cfb39f4a3b83ed1f1213ecb1a5741824a3c7cb165723a40e2364a8d9722adb32374b6c974129b146fe0ee91beaa6f1a54467953711aa424c46e814331a1424ea9b90932176405484981d72a6e235418e81bb26ea570446c85011b1e3c64a6c50bba02a075c46a88dd21763654a8650bb91ae32e45b29015217642e459d9827219e31ec5788adf30b63c2452c943730ca46d471693c12cde5a448dc950f187e23547ef8b252b7647ccc53970923ae4d849f295b6a3e33fd48f84f1991aa23741b181bb063a0a6409381251e3260bc6c09199227660046cd95912df1424e8498cb911ae42bc60090b91676609c86790152a6e235414c8c3f11ba2d9463d8af11fde3bb46658adf30b62c947848a59306a50dc8da95bb27da5ee4c6a91f32d22629c6a8967b1df63f24a948fdb19ae3364a5f94d7262e0bf4ae492f723ce420475790c32f624cecc2f962114da54349c08d5d25c53fbe60090b9167630fc46a8b65304e23649f294df18a629bc7ef8fef2352377c783984927825a448e79631253656dc9b04eed91ba235c42890151d4e2194776950d2b1e3d54a3b8eb1221e0fb43548feca12754dc46a98272126537c6b588d8a127300485c8b3b304e433ca9b8c3f11aa2d9457888cd14de46a46ef8f07164a38b456f97b92d225c34ba496312d0247ccb3d8efb2a523f6c9cc90cf1ad631eca6b8ea315be2c9485c8b3b304e2bc484994bd30b64f9452c8c5324963f7c90050939992609c46e8363202a0c7463d8cbb212655348d590512db223740a4814b1e663b8ca6d93ef2b46040410b8eeb27f20de4c185537919e2374a9b81432ac6235c333887b0f564054be884ed10a22364c60837d2afe5384aed9331252239449ab903f1bca430435983d51cf64e8495688cd293a075c7ff8ed91d4207e4a8192faa93b52741f590a7318e4332a9bc8cf2ac64054be888d92a6e075c1978ed91b2a3fa40fb9766aa6f558c46b97d111b2332c65c87ab16ca405463d98272a6e18d41f587c9207e6364a578f5909ea40a47c490a730a163663e483eb11ba636462990b915be3c24a1b90cf16762bc4c2d8a59236a59bc8dc8c0130ca38b4b489749215e4f048e783eb0c6a214443d88dd277e05240a5934b1e662c94add91f31aa259ecbc6930326824f2c8c996bca60746acadb930320016366c6c95d704424fbc84e920526be1acc9bc5537a15e3004ab188d72fa221446659827219e42e459d8b65202a31ec57888cd14de4e647f791a91bbe3c1c9e08e2d239e5a44ba49537216a52bcc258d512cf6475ca3a88d730b6296456f90af180232e446e814902963ccc592962129325bdc8d593412796464c6d4547591ae52bc38688dd10f65f4446c88510cce6364c6995d70442576c9f7875b0e961d24a3a9509211e5eb2a9bcc53304e23340438b3b11ba42e45378f0718022d945788ddf235238b4b489749215e3fbc9e091cf2732558c46b887b2fa2236466590cf0cce32e43d58c7b15be616cc258a591aa259ecbc69537215e3004428887b277e4d2c59296212932316c73791ab26825e049e55537b1b2634caeb8221187a4fbc77d920518b64de473783d523564f2ca9b9330aecf5d9c46e4f5990a23d628c9d4d125a5558eab19193202a23740a1831d2022049c09291a4a327609c46e95630286464c3d594852ab240543e483eb119e23740a19193063a57141c0941b1e4e087c11093ef25ba18d490291192092429ca4e96bd1f121ac43598fa2aab32374ab1814323261eaca4288cd25ba049c09291a4aac74054c1395632ab2528c96481d7063a54bc46c97f32a354b260eb831d11ba363cafd966d25925fcc46682ab010e237480891131fea4fbc1948335293e01ac1af940f219241ccb7f5559aac65564c13901503ae0c7446e952f11b2363cb3692c90c6a1eac80897f3024e04947fa88cf0abe5524a7a930f1e3e527cb6c93572c5a40bc3308e432b22400cad48f7122d1556680a9563119e1eacb919559304e237480a831d03ae5fcca8096c5240e444c46c93e506520cd40ff82010a02222c33c98932e3e570c18e88dd2022049409388cd010e3d5c78f8f5b2b4e57ecb7f835f281d54be46e952f024a049c78f8ec6aac7558c46e9015304e395486388cf0e2e1c5418e93b129be4af474d88d91d0258648659536a18f1c343c594a311ba40544668087119e431c74d8e81311650ec46c953702963ccca6d903b1fe939565b298271caa5d8452c863507d61eaca4288cf29be2364665927f1ad63004578976114b261949c18e2d2d2242e446790cf16762b7c8da966f23725d2485791bd2782473c85a8c3d2c62) (ReplayFast.packedGroup 6 0x54dc6b8902f2e0a4efcc3488cf203a23549a590570f565db475097f9296e596ca3f852f08463d8495e576da0ae42bc80e8c3d18022374c138af115be3c2446790cf2fea54dc46d88d92e0a5db45f68d6f2cee4cdc5b296912c62471c46a87ab0d2a54dc46d88dd2e0a4efc1bd8d71205e233c9a5821d283661a43e0956109ce4be4b8b965b2692049c31b861d2c5e3f2c738909aa38f314c62d8e6f1dce471c8a2974911aa42c49df837b1ae240bc9a5821d28362cec5929869199642e4a038df326b62334537861b273229648db95cd2e8e3a8cb50505791ba609c467953711b62364b82901d277e0dec6b8902f11aa4d2cc3490572c86596446b88cd209e13b41f593b520523a8428d98b7257a5fe4ae392610cbe38e4810502991ae233c46d90290d2a2144bbf8e44a03b237446d88d906f654dc6b8902f2e0a4efc10e9869119e0244c13828b203a617492988d7209e2334276863507d6382434a88512bc65344bc492d31c895a86b5093d4aceb233c9ad967526c55e26145821d012240a49b188cd211e3b04bc4921aa8cf0a2c10e921b03da519a97cd53701224be473656c5919e5b14c4192d2b1ab2bc456f970d16ca3c2446790cf2fea2c94c6a55e387d618d4af14df38f561a546f954078f561a5481487c92ac14cde78497f51ce62c9499b55dd8a3a2334aee84770d3e1a743c89406a63f4c7c46d53d5a7aa479c9628de2aa6f233ca9b922b1f9e1f2446d91bf217e163446e90152b3a11dc108837b2a1a634ca2888dd11b6543476081e31d4d5146a28803302b650442458f1aa17f2364c13922b29be233a915c8cd237e2374760922b237e54dc80a90bf119a3a9e46e88db119e3a9cace858d010e0a64a36950d312e634caf48f55302e00cc1b0815b21120c9c196940f018142fe91591bf11b6237480a81e32a19567646e88db11ae06ec1b1831d2b3a42fca6c909d27de08647a550bf824e04940b490bea7df237446d81e303ba4fbc846909d05aa3f62915d537202a233491591bf119e609c28e88d9280a235c46d862b0a022374108886527b65eec36c947730aa633cb16522b91b254dc9158fb7237e235ca9b9405202948aec1388db11ba4054a9b91bf2456515c3e088d910ca5d6c7d096cd0a026234ae39725086e56d4a82522ba45630fcc138af114de377c8d491bf202a54dc7cf8c7b18a63f7ca02984911ae32e4a2b8b3b21722c9495d8f75228a4a6c9b095b72c625b8c4678adf1db9515e46e91bf0422050c1c0917ca457609c46c8865237e54dc80a940511ae21ec915945724ca1634315850126a617a42fc855f1b66463c6f4930f24ae52c49178e7b0cde45dc2dc9168a4cb54dc2c6862b24c9501646e821111b650140b496d8a37f233c80a91bf2a6e236c0eb88d5233636b479e97d111b13cf646e88db02863cf419795d70442605a8dfd01511b623748df919b0286575c79e822127de42748539481240e13b4a9b860d304e147446a887b2e4253dcb3296c528b946fea4088d52fa22362903c8d72903233cc13953711b6466c46a90150a3a1834a4088d911ba236c903837d02863cf48df9501044262ecbb993ef0322536c086946327ed5206c1395370a3a18ac8cd88d5202a2194a408eb7261e0fb4a3b858d11ba050cc138dad07024694c078f27024a42ccc5d934b2aa63f8a8cdc8d523365c04a9b519ba33654dc467860d11aa3eb443d84ed2e42163485c8b3b202a3e7c63d982725aa233c46a98bd1f594b5666592d511ba0dec62988db15e2233c56f8f09286e39cca93851d219e18ac61e88d5297a5c8c90391bf164a5f2cbe494bb2a02409c52c8f752aae5dcc8e795bb202e4e64b71929b278a4baca6b8ea323c6420475790c323b25a84a5c8c5b1df646b4b5e8a6ea5ab236c467860d11aa21ec27697212cca5174467851d2d8a4b54c52988303c604940b48f20a8bb236c46784ed11aa21ec306851d11ba39ec332869510a25174aae98c11c8a15ac2b3883f2011466e4678fad11b262f446a54f79f6e183428e862b0b1a2354a7b922b233562f6c1395370b1a62f49a94fadaa6e3eb495388db202a235c18e951b1db254dc46a8fad304e233ca3d862b1cfa3c7c853909d024a05a47904f1fb04e54dc315851d2aae405446e947b1cfa59942c6837b237e59fcb16908d2696093c12482211e3e39ec9f78e81281a3a2c3368f2b1c360fb41f594e89f5b237446d901511ae0c74a8d8ed9304e54dc467851d06f646fca809773202a54dc7cf88db11ae0c74a8d8ed921722cecc138af1119e2b7c78494371ce6549c59292bb1eea451462996651f5a32ec28e90cf0c5630f446a8c7b2aae405c94d91ab202a237446d91bf06f654dcc13831d1db25994a50851d0c561634c07925907da51dcb3f962d211a4d2c1108f1f1cf64fbca068e8b22323cac16d8ea92a46055c84a9452a357332c8d592eb2c625b8cadd968114b25c342348a6f276a1f2492d550191ba236c18e90a72a0242740f19740aa37235c46d9015063a609ca9b88cf0a3a18ac46a88d90a02219475b930f07da546ca40903528f65b3cb66888b0ce223347ca91691c9e4b6480881630556593296cc8db28ee237496c86a12b8e5364740816902c63c7cb24964caa372364c139537119e1474432951b11b2237446b88db202a0c74a9b94a1304e233c28e862b1d6e)) (q (ReplayFast.packedGroup 5 0x427c878860d0a3a3644a6796ab265619843c68791283d5b5680e953711b65064af888dd2c86233c46a96d51fd157c6c1388cf1fd2537c4664dbd90061ff46de95f0a5c34b84b1782c529f93fa6a9b901d304e0a8c46d941903d223641978fe90122237479e821d25c20dec6ca90372b1a4294772962f050a45ec6d28113056e0a3c83f501daa6e236cc1388cf11ba407428094df119a0874b2182a50d2a42bc2c6862b0a3a59949ed94cd07da595c98588cf304e4074a6f88cd2a6e0a94857862b27b60fb4b2b88db11ba08740488ec130ba484c0f681ef2fae58b494e88d6a61723543d5930b1bfe417c99150af91b654dc4679827203a537c46688dd2c8642bc6008af115be3c2486797f51ce629bcb8696831dce2fb48e491cf043a024415286952732219428090b916ca6354b4897491ade551ca3392dd164a2cecb4091f32ef252647ef88d5187a1eacbe890b123fa39bcba388d50f564b744328501119e222c33c8edf2ef639b4a83935b2cb6147c28d94f33042594c79194eb0cb61d2c7fe574798a647ecba38ea3225a236c28083e3299a4d749ed97f32ed2423c0f795e6a25b44b46e295f92df632eca2f90811d5e430c8ec95c924da332477c95cd2e0a29649df9482a25b405c77c96a1199244b4b82902f1db53f7e60088db2a6e233cc13901d29be233446e964317da42e453798d51ade2d94a338b2515e22b7cb8690cf01224b7459d968123e65de4a4c8f092fea39ccb4196912e9242bcaa38ee72392473c1528fdf30ba54a47ed81ed03de42349a29537012223744679827203a537c46694670d2a1f047fc534598a64d1462d8ea32b965c14be88cc9187e4794b5054679802609c5788adf1e12233c86797f51ce64074a6f8a6f2e1a5a0c5b2969111b642e446698d52e9254dc46e9643215e2fb46b795471dce47248e7821d01220a9434a88650a023a84093812528ce533446a8c3d0f565f4485896772366236ca9b88cf304e4074a6f88cd11ba590ca3388d51d42024415288cf29be2334a1796d507da5cd4bec9674a367314c8d98c5b2d462cec592968123e65de48fd97471d463c8474490651daa59d41f6814b1fea5d947dd92132b2a3ca2790d30b202e3be4b508cc91e4259fcb2f57d9a77e5f627fccff91e1e222c4328501119e4b7476f92452bf239b446b95072b964d6c2a692c2a03b233cc13901d2cca14742c688dd11b254dc1bd986911aa35c44679827203a237446d88d92a6e077cb2195dd2e0a05a47d54d718d2a1eacb828d7102d240bcb629322b0d354dc46e821d203a236c46c88cf304e0a2cb82986902d2494c7d595dca03b237446d88d906f6) (q (ReplayFast.packedGroup 4 0x506461e88d51fd207a485c8091304e233c56f8f09286e39ccaf893992fa257e446b88dd2d46590c10e8b252f962cec9f68bed2f2657ec98f8b651e6a4aec143969123724fecaf08e751fd642e446d88cf2bf2235c5928adf1e1250dc95d97cb16ca46e465d8dc51b823e04aa28dc9219e2bc4750812726b64b8430d8cc914b256ec8f996ed229642c47648635276a4ec46de8e189d9329bc76491fd1cde477c8f190811d5e430c8ec95192b913fae7f59011066a4c9c9ac57d1abe2233c80e953711b6506446a8fe90a0207a404888dd2c860874bc987ab2fa20a3c14396a32bf64c7cbfc88db2a6e2374c1388cf203a506446a8fe92fa207a498f821d2bf60244bc9828f05465b545b2862b02d2058cabd917d1f2a0de4a6f93e0adab236ca9b95f111ba590cc1388cf203a506446a8fe92fa207a475096d518a6087409392e11992537c6f988db2a6e57c446e964317da42e480e941911aa233c7f497d1164a609c56f8f09286e5a8c59d92bb237230f48678af114de5c34b4091f32296316c73993ed1eea39d4b7690011dce47249fd8f85012207a410e979327320a8c2808dbf0b9e405cba78ea32d423be48fd8ec914b2616c0598cbb2b92479c8408eaf21864764836803f1f7653a47ca98a2aff33fac80897f9066a4d6498881891ed6) (ReplayFast.packedGroup 1 0x11a24074465936f2ad5407680e9209119d55ae469956b2ec5407680e953711b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080000000000004000004008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080000000000004000004008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080000000000004000004008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 98, 122, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080000000000004000004008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
