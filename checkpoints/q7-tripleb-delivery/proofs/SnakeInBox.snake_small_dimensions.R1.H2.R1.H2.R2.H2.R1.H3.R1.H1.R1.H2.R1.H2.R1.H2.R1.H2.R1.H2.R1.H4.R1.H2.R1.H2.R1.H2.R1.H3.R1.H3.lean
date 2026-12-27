import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47b8b9)) (.fork (leaf 0xe21bc3384f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122e3e272)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1021f43a86d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x109e0c416)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd7da8248)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1418d2)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14620c11803)) (.fork (leaf 0x1ea1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfedf63ea)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x120810)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13165b27a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14227c4e89b)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114621440)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe3dc024e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1458da)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x5602c)) (.fork (leaf 0x1021c434851) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x10210418821) (leaf 0xf8dea25a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12964b276)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c2c857)) (.fork (leaf 0x15226444809) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134838)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12681c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x144e82286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43a869) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x103e003fe)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd0d9a244)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1376674cc)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xb0d5a2b2)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe95cb252)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x15369f28e)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023f4768bd)) (.fork (leaf 0xde19c2782f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf4de2258)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbdd742e6)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126645274)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xa213c2684b)) (.fork (leaf 0x14622c41803) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ce12266)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdbdb024a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x14167b284)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13a2340e80d)) (.fork (leaf 0xfe1dc39867) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x101dfc260)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x121892)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1346614c0)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1722dc5a8b3)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11762726c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe65c5388)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1468dc)) (leaf 0x1f63cc698b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61cc29833) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf03de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12d653278)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2bc4f88f)) (leaf 0x13a2444688b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11161b434)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1448d8)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15a29416825)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x107607262)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd45a1246)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13a66d4d8)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb4d62234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11ee36270)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xed5d3254)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x157ea8290)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 70 [69, 72, 78] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 24 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc758bb)) (.fork (leaf 0xde1ac3382f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12c828)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbbd702de)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124e42274)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xda19426845)) (.fork (leaf 0x1021fc3785f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ae0e41a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd9dac248)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13f677282)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15222414809)) (.fork (leaf 0xf21dc39857) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xffdf83ee)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcad8e240)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13365f4bc)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc578a7)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x115623444)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x128820)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14ce92522)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 40 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x6a054)) (.fork (leaf 0x1e61d439863) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfadee25c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc357f2fc)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13c8c8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e440879)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xc214426849) (leaf 0x110619430)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdfdb824c)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xf616c1d81b)) (.fork (leaf 0x1021e42c839) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105e04262)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd259d338)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1386694d0)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x138840)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeb5cf252)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1488e0)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5)) (.fork (leaf 0x1021c43786d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12d8aa)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbfd782ee)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13b846)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb215c2a853)) (.fork (leaf 0x18628c41803) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10de14266)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdcdb224a)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14267d4f8)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13a2540e815)) (.fork (leaf 0xfe1dc33837) (leaf 0x151872))) (.fork (.fork (leaf 0xd216424809) (leaf 0x102dfe3fa)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xced96242)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13666527e)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc6a8d3)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x118e2a26c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe7dc8250)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x150e9a28c)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 4 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 6 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1d439865) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12f82e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758723e)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12f65727a)) (leaf 0x1ae34c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3544e895)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11361f26a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe2dbe24e)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14968b288)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x7a0ec1682b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x108e0a264)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd5da4346)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1da39452865)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1398c2)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeedd63aa)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x15aeae292)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3ec798eb)) (.fork (leaf 0xfe1bc35867) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf1ddc256)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a844)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722dc1c837)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10a60d418)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd8daa248)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13e675282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x10c175) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xff5f73ec)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc9d8c240)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x132e5e27c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17a2d4568a5)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x114e22442)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xe45c124e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14c69128a)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x5a034)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12e82c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc2d7e23c)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12a64d276)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd219c32863)) (.fork (leaf 0x1922a444809) (leaf 0x63e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10fe18268)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdf5b724c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x145683504)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1021e43a839) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1318b2)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd1d9c244)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x137e684ce)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb1d5c2b6)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11be3026e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea5cd252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1546a128e)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 27 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf5de4258)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d88a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x126e46274)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xbe16c2784b)) (.fork (leaf 0x14624c41803) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10d613266)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xdc5b124a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141e7c4f6)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xee1cc33837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1025fd3f8)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xcdd94242)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x134e624c2)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3946a8c5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x117e2826c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe75c7250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14fe9828c)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2402803004003004)) (.fork (leaf 0xf21d439865) (leaf 0x168eca592))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfcdf225c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13d84a)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de33c5788f)) (leaf 0x13a2344580d)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x111e1c436)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12781e)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x148e8a288)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xee19c1b827)) (.fork (leaf 0xf61cc3585b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x132834)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd55a3246)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13ae6e4da)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5d64234)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11fe38270)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee5d5254)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x159eac292)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 21 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 70 [69, 78, 6] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 10 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10ea1b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14b866))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf3de0258)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbcd722e2)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125643484)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xde19c27847)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1338b6)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12589a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x142854)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21dc33857) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x130830)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcbd9031e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x133e604be)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3ac578ab)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1368bc)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe5dc4250)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14d693524)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 7 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x72064)) (.fork (leaf 0x1e61dc39833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc4087f)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a432)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe05b924c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x146685508)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14227c1081f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x106605262)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x123816)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1408d0)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x11a804)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11de34270)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x156ea6290)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 27 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x7)) (.fork (leaf 0x1021c437851) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf7de825a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128649276)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbe16c2b853)) (.fork (leaf 0x15224444809) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10e615266)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdd5b324a)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee1dc33857) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1035ff3fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x122814)) (leaf 0x1be2fc4f89b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x136e664ca)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc738e3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1378be)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x129822)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1478de)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 23 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [77, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11620c05803)) (.fork (leaf 0xf21d432855) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfe5f525e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xc7d8830e)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13065927a)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2dc4f897)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x113e2043e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe35bf24e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x149e8c288)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1622b41882d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10960b414)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x124818)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13be704de)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121e3c272)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12b8a6)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14a864)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 25 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xe21bc3382f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf15db256)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12363f272)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1021f43a83d) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10a60d264)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd85a9248)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13de74282)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18620c21803)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xff5f725e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x120890)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13e8cc)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17e2ec4f89b)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e2226a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe3dc037e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14be9028a)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 28 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x5702e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf95eb25a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x20238440861)) (.fork (leaf 0x19226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1348b8)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdedb624c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x145683286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1021e43a859) (leaf 0x152874))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x131832)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd159b244)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x137e6827e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb155b2b4)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11b62f26e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe9dcc252)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x153ea028e)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf55e3258)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x126645488)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba16c2684b)) (.fork (leaf 0x18622c41803) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ce12422)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdbdb035e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x141e7c284)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xda1341680d)) (.fork (leaf 0xee1cc33857) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1025fd260)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xcd593242)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x134e6227c)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11762744c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe6dc6250)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14f69728c)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 19 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 33 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfc5f13e0)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12de54278)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c4f88f)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x111e1c268)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe0dba372)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x148689288)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xde19c17827)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10760740c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd4da2246)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13ae6e280)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb5563234)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f637270)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeddd4254)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x149862)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 13 7 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 24 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de1bc35867) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12c8a8)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbc5712e0)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643274)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xea1942a845)) (.fork (leaf 0x1021fc3783f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x133836)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12581a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13f6774ec)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19222424809)) (.fork (leaf 0xf21dc39837) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1005f93f0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcb58f240)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x133e6027c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1622bc568ab)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13683c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1288a0)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14d69328a)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 40 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 7 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x6d05a)) (.fork (leaf 0x1e61d439833) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12be50278)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023f44087d)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110e1a268)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdfdb836e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x146685286)) (leaf 0x1181ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1422741081d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153876))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x105e04406)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x140850)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xb355f2bc)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1388c0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12a824)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1566a5290)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x85)) (.fork (leaf 0x1021c437869) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf75e725a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc05792f0)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13b8c6)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xba16c2a853)) (.fork (leaf 0x13224444809) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10de14426)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdcdb2362)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x142e7e284)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbe15c0f817)) (.fork (leaf 0xee19c2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1035ff260)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xcf597242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x136e6627e)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac728e3)) (leaf 0x13625449883)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13783e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe7dc838e)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14785e)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xea1cc32855) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f8ae)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc758730c)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12fe5827a)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3545a895)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x113e2026a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14968b514)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15587a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x10960b264)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd65a5348)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13be70280)) (leaf 0x1ce31c53867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12163b272)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x12b826)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15b6af292)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 25 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3ec798eb)) (.fork (leaf 0xde1ac3384f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf25dd256)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xba56d236)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a8c4)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x20230440841)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ae0e264)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd95ab248)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13ee76282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1322240c809)) (.fork (leaf 0xf21dc39867) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xffdf825e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xca58d240)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13365f27c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ea3945a8a5)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11562326a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe45c1380)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14ce9228a)) (leaf 0x1ea3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [122, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x5b036)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12e8ac)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f23c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13c848)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023c440871)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110619268)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdf5b736c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x145e84286)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1021e434859) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105603262)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd1d9c336)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13866927e)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb255d2b8)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11c63126e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeadce252)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x148860)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10a16f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12d82a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbf57723a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x126e4648a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c2884f)) (.fork (leaf 0x18624c41803) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10d613424)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdc5b1360)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14267d284)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0xba1540e815)) (.fork (leaf 0xee1cc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x102dfe260)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xce595242)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13f84e)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be35c678c7)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11862926c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe75c738c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x15069928c)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 33 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 29 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d439855) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfcdf23e2)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc6d8623e)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13d8ca)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d44e895)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1358ba)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe25bd24e)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x148e8a512)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x620bc1682b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1328b4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd5da4246)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b66f280)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6565234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x139842)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee5d53a8)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x110a1f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf45e1258)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbd5732e4)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x125e44274)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee19c2b847)) (.fork (leaf 0x12622c41803) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x10c611266)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdb5af24a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1428d4)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xba1340e80d)) (.fork (leaf 0xf21dc33837) (leaf 0x150870))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1308b0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x121812)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13466127c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63ac5d8ab)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x116e2626c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe65c5250)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14685c)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 26 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x73066)) (.fork (leaf 0x1e61ec39853) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf025c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12ce52278)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2b44e88d)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11161b268)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe05b9370)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x144858)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xda19416825)) (.fork (leaf 0xfa1ec3585b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x106e06262)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x123896)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a66d280)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4561234)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11e635270)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xecdd2254)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1576a7290)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x87)) (.fork (leaf 0x1021c437831) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xf85e925a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc157b2f4)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x128e4a276)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf61cc2d853)) (.fork (leaf 0x19224444809) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615428)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdd5b3364)) (leaf 0x1171a5)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1438d6)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x103e00260)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x122894)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13766727e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc758e3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a62d26e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1298a2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x152e9e28e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d432855) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfedf625e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xc8589310)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x130e5a27a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c4f897)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11462126a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe35bf37c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x149e8c516)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021f43d875) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x109e0c264)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x124898)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x141852)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8569236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12263d272)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf05d9256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x14a8e4)) (leaf 0x1101f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 25 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ee6fd8a149cbf37ec5094e5d9bf6284272dcdfb141d39666fd8a0c9bd737ac5034e579bd6281272acdeb1405394e6f58a009ca337ac4ff4de99bd227a2727cde913cd39366f489e49c9737a44f14e499bd22782723ce0b13b139166fb89869c8737dc4c24e419bee260a71fcdf7130138f670189649bfb37f44aa4e3b9bfa254a6ffcdff128d37ce6ff89449ad724dc6b58df3125138e66b589249c6f207c2da4e35903e16ca719c81b0b3138c640e80549c5f0d1c4154e2d846e1b7c4164e2b8fc213c43344e298e3a20ac1ad832e9c4f0cfc1984e259046185c45a86149c470b246e24e218b4a185270fc61b0b1a181267cccf91b89387658c86e91635386e57b8dd315f138664f5859513d9385e0b288229c2b1dc43b98dc6999f0a0c667828a9c27208430288af0c0538464ae895f1c1f13cc4124def8a0e02344134de993ba37444ef4deb93f627f46fccdf90b5a16bc4138107105d37e64118103020a209c2d8882e9beb27ac43889ec9be3285c50c8ded825204cc41085d3104537ee5048dd9141538264e589c910d62682706c0cb1369382e70589c5136a38047058e051bee27147068977130e26647058df71c06271470689c7135a26bc4d08995130a38244ba4e019316219c4c64e0d936a25b442e896e9c17382c7068df7131238144bd8e0112d637f44ad8dfb1bda37c46fa8df91bd637a46518ca111d537a66f488f89bd737ac4834df99bf224426facdf5123d37c66f8892e9bdb37b449f4dfb9bf62532706cdf71c0a380c6fe8dff133a267c4c6898712ee25e44b7896712aa251c7068df31bde249c4948923122e35b448a4e0d926e156c4994e0b9bee381470189b1136626847038999130e25e4704c96512ba21644af4e079342262c431898c9ad735ac4898dcd122935ae6f789169bef25f46eb897e9c0b380c70089689c07380c7028df71be637bc49c893b1266249c4948923122e35ac48a4e059bfe2522701cdfd12ad38067008dff1bf6252a700cdfd12b137fe4a08dd5128537f64a78dcf12a137ee6f68df7127937b66f88ded125937c66fa8df1123937d66fc8df5121d37e66fc8dfb1942327c4744dfb9bd223da6fccdeb120937de6f68df3125537b66f88ded123537c66fa8df1121937d66fa8df7193e32744734df79bd223d26facdeb120537ce6f68def123137b66f88ded121537c66f88df3193a326c4724df39bd223ca6f8cdeb120137be6f689091bde37c464c8c9711c137c66f488ee9bdf37ac47e4ded9bda37bc64d8c9911c537be6f488f09bdb23fc6f5c81d11f537a640c88ec9bcf0024456800a9bcb0024455800a9bc70024454800a9bc30024453800a9bbf0024451800a9bbb0024443800a9bb7001442580069bb3001442480069baf001442380069bab001442280069ba7000442180029ba3000442080029b9f000441f80029b9b000441e80029b97207c40d88369b93207440c88349b8f206c40f88329b8b206440e88309b8720540054dc19022002a6dfc801001536f63e0800a9b771d940054db98dea001a6dbc6f3000d36d637880069b671bbc0034db18dda001a6d7c6eb000d36b636b80029b571b540014da98da6000a6d3c5c9000d36962e380069b4717140034da18b86001a6cfc5c1000d36762df80069b3716f40034d998b76001a6cbc587000536562c280029b2714640034d918a2e001a6c7c515000d363628980069b1714440034d898a1e001a6c3c50d000d361628580069b0714240034d8189ba000a6bfc4db000535f626b80069af713540034d7989a6001a6bbc4d1000d35d626780069ae713340034d71895a000a6b7c4ab000535b625480029ad7129c0014d69800e12940024d67800e128c0024d65800e12840024d63800e127c0024d61800e12740024d5f800e126c0024d5d800612640004d5b8006125c0004d59800612540004d578006124c0004d55800612440004d538006123c0004d51891600226a7c4890011353624380089a97120c0044d49890200226a3c47f0011351623480089a87119c0044d4188ca002269fc463001134f623080089a7710840044d39883e002269bc41d001134d620d80089a6710640044d3186d20022697c367001134b61b280089a5709640024d2984ae0012693c2550009349612980049a4709440024d21849e001268fc24d0009347612580049a3709240024d198446000268bc2210011345610f80089a2708740044d1184360022687c2190011343610b80089a1708540044d09822e0012683c1150009341608980049a0704440024d01821e001267fc10d000933f6085800499f704240024cf981c2000267bc0df000133d606e800099e7036c0004cf181b20002677c0d7000133b604f800499d702740024ce981360012673c0990009339604b800499c702540024ce18126001266fc09100093376047800499b701b40004cd980d6000266bc06900013356033800099a701940024cd180c60012667c0610009333602f8004999701740024cc980b60012663c059000933160158000998700a40004cc1804e000265fc025000132f60028023000d32ee0028021000d32e6002801f000d32de002801d000d32d6002801b000d32ce0028019000d32c60008017000532be0008015000532b60008013000532ae0008011000532a6000800f0005329e000800d0005) (q (ReplayFast.packedGroup 6 0x2a544428a8c9f8f1d3441d4fc58d06209a7e1c7bb081620ba7e0c24507813efe08083be9f7b0a2c42782869f7739f42194fb9846620a27dbc82708b602147c14fb5904e06bc7c183bf19c23c7a7d9c8291d123ec641482b7067e0b9a7d7c8250fae19ac3314fad82da208a7d5c0ff01fa209c36088229f531f743ed883a9f4f0adc19a4fa5905a1f843f2882904660e5a7d1c33511260cba7d0c7430e7e20ea7cfc82d045e0f1c1cd4f9d905a08cc21d83969f37209c0458f9988b63e0a7cbc5d50bb2371a6b5c20b0d96209a723c1f303c538360d281a31b89381e41185ab1e1537de1918747105138162f185e51b8d380e1dd882e9c17104479b4e439b9a12ba722c5df0bb6371a6f4c8250cce231c3314deb904a1f7c6fdc58b0cbd37d6186830910713e4e7c98df51bf637ac72789f91bd239147218e0b1c0638146fb89d91392276c4c58e071c1a26344e5852f12bd38364b289791c1a26344e5854d12dd38364c38975130a266c4d68e0d1381390e72189951c8e38244d44e459c8e382472289ad1386382c4ed4df59be2288a7c9ca37146a3e4c5128df5144d3e4e72789f51cae397c6ffcdf11441393e7278dff1bfa270c7c98e45135d37fe4eb8dfd137a26d44ea89cb10da27226fecf93135626a47038f959c8226427c9ce411c86265a720ce411f263e546fe8dff1f2235aa7cace1112c53e4e7be89729f2324c426589329f1f2ba46ee8aea9f1b2c9c6ed8b289f172cd459b826d10553e1e5ed876317b93e267c48f87105a30ec3d38c3c9f13208461d83fd18793e1e61d83f918793b0e7618c651e5a318a761cec3105938f66428de5190d3e166468de7191d3916721899b1c8a3df470289769c87390c7c28e111c793e167be89749c3b2c6c70e882f048e2c627c1c1a7104d3e0641287df1eff164c32f4f7d92da37bc4b74f7b96ca2ddc5bc8b6b16da2d7c44b8b569ef3372c6eb8dc89eef16943094f759ba6099411482249ee720942c988250fbe1adc3324f718cca20927b7c7cf0f393db67988f589ed7147c25984ae9ed31c6c27384de9ecf15442a34f659bf237bc33e81a69ec73cac7b0c51d0a3e371a7afc82709f215ac6c786889eb720a4276851f0e4e3d766d48dc69d17208c3db8e8b1eba1b9c7ad4f5d9e421bfa7adce8b1b8d3d6637d8eca9eaf13b46e7871b09ee3b327aac8250fc219827a9cc1d079a307a7a6cdb31b5e3d327a8c8251b3a36643304da1904a35f46e58da11b4a19827a7c8230c22366c6be8dca9e9b20a47a588d90e5536466c48d910ad53d2e39188289e9319744124f47832a20e26cdc8231e16366c3084f45856a0aac6e44f4390461b242d38f0a9e83209c0d781a7010a37240dd81b510713cfe41186c91e163aec2d184f91b953cf65d78bb11dc61d444144e3590463c2c3088df91b3638d279dc1930281388e1628e229e7306c44134d1f85f6347c1804f37848a0eda79ac76b0eda371a799c60110413cc61a2882a9e5f208c6cc8da10c1d3cb63f588249e5715b46c28f298af2372a793c82b017a11e41994f25868a38bc2a44f2381fe069a790c6f70df2371a78fc3c70792372278ec0ab015e371278dc8290e5223543954d858ada36142b44f198e4a20a278bc43b06e610ca78ac7a10f4a20b411982829e2730743bf8c1e9e231d3c787c7531b953c360778e9e9e1718344114f09905a0f24077839a9e0f20b41e480ef07393c162fa814710f20502781c82f047a0f1c780c3c110e60eea77fc82701f206f40d44efd847a0c6c17e4efb9542070c5514ef998d6117c6364ec398c6319476187e310513bde635845d18d93bd630a88b10c253bce3a587491b953b663628ed89da320bc3718ed10f021e0c41d4ef194a629a2777c76110753bb645985729dd71cb44144eb98fe23ae2743c8231d5e21cc7434ee9989e37846284ee79102078a772c2051d653b8e5d7831117613b86415833311360cba76fcb891735377e5f38ddf17d13b5e6378ed69dbb20ac163832e9db71a344134ed98d5a148440485d71d7e1a9a760cec118f13b5e7608c769d933b244144ed58d921b143678eb3104d3b4e2b788b10ae13b4641788dd0ef93b3e3b184c91d753b3628e84de9d970cc44154ec985c6222c1724ec791be1e72762cc1d0796307a761cc6308823192760cc731bc631d275fc6530ca2371a758c7211d613af640388169d7715a4460856a9d731fd441d4eb78c9e19346e34eb5913a0cc2759c19b03c13ac638f8dc69d5f05bc4114ead904e1a3446986849d57363c6d18dca9d531834465860e9d4f0cbc4154ea58a8623042a04ea38dd220ba750c33310553a7e1cd888b07393a7655081b915453a6e1de888f077d3a666f1846a9d2f08340f54e9584c609746e24e93905a0e5c1cf8d03078e3722748c8230202102470b4e7984de39e2747c40908161832746c101076d3a2e41185a90c193a26187830b1b913a1e0b488229d0b1abc35a883a9d071f843f282de9d030db42194e7b8e8239ea73fc82b068a0cc473ec2d105a6371273dc7451b9539e61338dc49cef033c0688dc89ceb209c22b8089034d39ce16782cd1b8939c641381b110ea06b26dbc8290e4a36dc3944e6f85860afc6e24e6d905609a47134e6b853e0a946e44e69992a329270dce1b1605399e70d8b009ccb386c57f4e639c362bf2730ce1b15f5) (ReplayFast.packedGroup 6 0x3a5401650e39b9e02ac03a819900dd3de615a870d0e260aac7bc4fcf8c52062c7e74ecd8e4213946e786470a023b32870c6d10b3d437e40787fea1bb203c2dc4ec3901a1a8271ec80d0b353e26109807a9c830d8c02b4e4f9c9e39027bece4f13723df47c489d09cb3393c72c8e3d13753ba67748ec2a143428476150a59dd2429286dd0a12149436660c8c2aa1af306c61450d5983230a2869cbfb181543465fd8c08a19f2f2c6f950cd975a2efa865cbab177d43265d68bbca18f2eac5de50c597122e72861cb8b173543065b38b7aa17f2da45bd50bd96d22df285dce4b16a53f2e7e58b52a1733f2c5aa4e1b958e386a85bcac91c3542d654f8ab2a1672a7455950b1953e2ad2857ca71150d42b65398a889f273e4c53050ab9f26297a720c9b91cb1393e7278e411325393e4c789a69cd331f47344e4d98f639a272bcc7d1901397e63d8c80a15342a45244dffa152291a7c9d0a91f26292a72dce5b145d42a68548dff1cbe395c7268e4f13ed42a672d8a32a14f396c5184e6998fe39a2760cc711d813b0e6308ec2a14b317c7614fe798ba3f9a851cc5b1fcd3ba661c8ee8a14330dc7744f91986a3e4284fcc331f2138e66188e389f0f30bc71c4df397b237ca71dcbd71c75377e5ea8ddf1f0e2f826efcddf17d942765ac909b9f162d12725cb151c953f2e58b8e4a9ca72c4c7294e1d9622394a72acb0f1ca93e365858e5c9f1739847c58f8d1612387458e4f8d9f1a2caa7c5cf8b1671386e56c8e1a9ccf2b5c7334e6595aa39927c7cad11cc5398684c8e611f1e2b3c7e58ade9f1f3e3c57650999572425e5529095951e424e53c909194ce423e5288e49947a39466f88a289cb3273c7be4df19f1237c472c8e5113de27347244df19be2286a7c4c9b71c7b263c4d14e3f924638fa7c2c9211c7d39a67348f851c7a322a7c2cf85192539a67348f891c7a32227c4cf8519213ba67748c4d1f12310a774cee918ad3e467c88c4b1f1231027c8cee918a938e671c8c491f1230fa71ccee918a537ce6f98f8717c937ce6ef8bf09c7738ec7c38be29c77377c5f74e119c223e1c5ef4e119bbe2faa725ce4b1c2238745924e119f1a2cca725cf8b1681394e7298e4b1c3a2c8a725cf8d1661394e7c58b3e9cab39547298e1d1641394e7c68b2e9cab3e2c59e4e5d9cba395470e8b1e9cab3e345964e5d9f162cea70dce1b1cba3f2c5734e5d9f1e2bd2733ce671cba3f2c5724e5d9f1e2bca732ce651cba3f2c5714e5d9f1e2bc2731ce631cba3f2c5704e5d9f1e2bba72dce5b1cba39344f98e549cb737c450f4f7d9efa396c7298e4b13e13df66f88a1c9c7f38fc7be8e111c7637cc71c8f90a11b165c4124fc797a238bc5e74f6b9f2e3c846e384c51ed53cf65d78bb11e7a3f1a845cdcf09c6137a7bbc8230c363dda844c82b05960d6c7d1508790560cfc7d350858fbe20b43f287e11f720e7a7e0c82f08a63f02841cdd106e203a40714fa58fbe3e927b4cdcf1ed142066e7851d1ed141fe6e68f6a9e77208401d8f3aa0fb373c044806e9e1b20b41e48f0ca0f7374c114836f044941e66e78075057a01ba75ecdd1025603f40714de79bce3af283bc7631db941d66e78ecc9c3f387c4105073939615fc4e450718602223c181506f99ce337417f506d860a216c17f506b8a8a22e42a5506983c621ec0f35067904a199c45d86649bcb0d0c6f283eb08de1212832cdd9079203dc0b980ef0231418e3668de70f7a1d8440b4e9f9d3e20b2830cdd70141417e3088822a0bb0edc417505b8d16209a82cc687104d415e3318824a0ab198441250538cce2092828c689104d413e3428826a09b184c411504b8c2a208a824c6071041411e16f88289bc7378c40150459bca1212821c3391055410619b882aa07f0cd4415503d9bae146a81dc727105138de6fc8e36a073374c11250378e5220a281acdd509b140ce1cb882ca0633744071502f85ba20a2816c2e1105140ae1738828a0530b9441450279bb2172a812cdcf00dd408e6e6802ca04305ac411501f9bb6096a80ec39f1059406e1ca882ca0330e6c4165017873220b280ac3b9105d404e1e0882ea0230efc417500f9bb20462806cde10845402e0b38822a013052c4105007828a2082802c1411041400e0a38820a00305244104fff8356209a7fec1ad104d3fee0d488269ff306bc4134ff78c0a20827cac5ff10413fd66f288129c03197c4124dfd9b9e137a7f2cde709193666410882d01e236646ca8e329d5b209c3498eac9c9b39347f289d3139215fc4e54fe59fca37f44da8e011bfa26d47f28ff51f2a269c4c78e3f1efa384471d8df31f2238e44908851124538064d089a51c023e527fac98b01522632779cbaf1de62ec27f9c82509e21f842ca865e9fe3050c4104fef905e116c41781011c153fb605d80b71b893fae35584f10a8d3fa65268623149d3886411861b1c413e467c889349bfb37f44de4ec39d8631a27f3cec318cd3f966fe89be9c2338444b04f7d9efa25c27f1c17b0c62208a7f0c827011608447c14fdf904a13bc7ed4fdd8c1e208a7edc8250d2a198a75cc79f0f463ae27eccc450f66311a7ebcb6b054e2db27eacaa10d322a8a7e9c825104e1a4c3338d990d153f465d787471761348e1418d2305093f3e31781931b963f366ed8dc89f972b746b58ada9f932abc5588aa11546))) (q (q (ReplayFast.packedGroup 6 0x47e63fb882f08ba3bdc3fc8b9f104a2f3c5f98b8109e247c434c867323f23c4490486fd1d7548265b68b77170e431486390cf2412482c1f783f3240e20e2905c233105e20948fe917b0d663fcc7c09018a4132e345cb8ba717722f1c71d8bf921a64684602876917fd481e6fa917b087a3a627bec821007a469408e82011ef94816412869509de47c2901c7f7105e1174412876309e247c434a86990ce647e46e5920307de0fcc8bd8839236e3c0438482eb1b7236d474c843d2075480e9018709236e36cc6d791fd2075480e6dc8db50e1a40ec1198280a403208401e900902a63df28ffd17b040203540f280c9235704ac8d551fd887e41128fdcf0120220bac67a91ab1d9147e625f8ebaa3ef091c8bd8f00a3eb2e4c8f9cba3176947c64129055118a415a8efd1df105d3df6410882f20120544808917b07ea3fc41c690449c1313fc7e24e4f9c9e38247be51ef905e2934527815102a6061c78f9010a2c3209c41580b3237240fc8ba876323ce45843db84c902c205743fb86ff105e091c22e905ca3db1da441651eb9ace3cfa8f4c7df104945b641284f11eaa380434a86731b9614cc8b651dd8bc23b1a8edca3b1bfe208c52d8a5d23a6290c5128e5aa3bf13240b0815d23ae1bfa8f2cf85007e38fa8f3d1e72372209c8cb8dd910461fdc417845d104a1a4c8f28f0323be476c41351dfa3be4754410811d23b9479e8c4919ca3cb209441685911ee214ec82a51e396962d7a8f0ca4d0c66293a8c7c82f1dee2e645d3918ea3bf208408e91cea3bb20841fb8825104200f42788ff101e23d528edc8250d2616343598f709c5716343598e2aa3b330743c38c1ea3af091c82e51d5905201dc1878ec8a3a729340bd8a4ea3a32ebc1908bb0a39f20846e4910b006e40228e6c7691059472e22d824505f6228418351c9905e380c4469010a38f300c60951c5a2f6380a8e1ce5f1c994706526862f149d46fe22e8453233946f653b8a7ea097208c41385a32096369476d4ead9d5a209a8ddc7c30f3946e61a2882aa36f1fdc417917b048e11747804f11975e3c445d84d8d9b12360c81b4d939b26363481b518fa19a43e4867918ea1bb41446ce8fc49d5b168c7564d999b3238dc86e859ca36b104c41151b3905e11341e28e02a31f43445e391a1231e30128d8c197033237128d7c20303c946b67d287e122aa33c482391ab99ae37128d4c08120c1469e38188d70e0946960f9811d03c9465e4128693232d468e5268629149d46864178c0f1d8a435460a8c2522f945ee1e2917aa33f2a8434d8aa2a33b237c3eb5183a19a43e48678bc721a238ec8c15195a32a20ba8cdc76309921c0a8cccd91206d465e41281f903e63dc42c68820a32b090c7805193974e2ee28c8c071204935d66b18d5f1aea3d3a8c7ce3b17f14636582914d160d462e09881e0a24301448905189905602cc1a28ecb04d609947065187840e3aca8c2cd351071460e86a8bf922fa46066028c15184937de6fb8dc8a2ff31142098c46a2fb436c84f8ec12146397c76b8e4ca2f70f0c41c51799aea35ec2b551778d2a372a8b3d167105d45d6415903f112a3b2a8b9ca7f152945c626087b70e0545be2748dfca2db12fc2b4516b8d2a41428b4c58d1c01459e1e18403202145966e98dc6a2c7078443c81e6a2c3209c2d1915f8d26416a8aec573117e15b28adc4f10d66150a8acc5d10bc2391c410515783e207fc0f351458d5a45127f0c82708b604047f051558fda3cb441451539c0236347b851518e221c3c41d514f815a02c46e2514d9c5a08d4414514b87da00f41415149833644028a3c6a9228b173435350099042401c4379008a2872084691910b200d3f0e7e184070dfd450609b81391c453d9e2738f6720e944fe41187ad0c42417a89ec6ff0e0636c47a7513b86e20dbc6e2513981fa40c289bc28511120a2289ac4ed0aee151a899c59120a944c6354912f8bae1a9a896c82909de415c6c99036a2573cb421d87d6a20302cc880512982fa060c744508b89ee422a893c829105a08cc819901d1a063eca79cc8271ff2217c79c5125905e1fdc4135123844e40e2890c0310162047c811511f848640e288ec0ef2001446e353819b0d86209a88cc035220d445e1159038a22b05cc0bb8e88a22708a46e280e906ee067c888c0fb2061443e1c0837f1b89443680288771fe1442e0b981771b91442605e835b0675441e11983f7050544161bb9103887610ca880c20503e604740f64f019e0220ba796cf2d088220b287fc821007605dc80150fd8a5237f287dc27704f2371287ccbb917763b8c5d190f7971a2e4a87ac82f078a113480950f3905e116c07f905c9c73308471c50f198023042708cbf517a63842877cbb3178543b65c88ba4a1d72e445d050e996de2e0a873cb4716b53e365a38b609f1f3e3c7c650e5954e2aea7adcaa7158142468478a90a13329ec5484e6194f62a5a724ce4914d137c66f88a449cbb28ac5224e639be228fa84dca2b147d42767c5909d16e13e2e7c5909b16b93e2e7c58e631cba39845864f8b9f162d22731d0971cc642645695097a12a425c55e5095a12642545545093a11e424c549508fa11e424453e508f9c92423c5354dab9ace35946c88f2b0a3a3d8c6d58f5a9c9339447248a549ca337c47288a409be339646f88a2c9d2b32a46538dcd009e) (ReplayFast.packedGroup 6 0x7dc8bd917f104e0d6c0f9882116ae1d8c7658bcf17e62f045c0919723d646348c4826b04ca09a472a8c59233a30b45a8845d16c640448fd90bd19ea48146e28dcf22a61c1c2628e149f9720ac05991b9207e0d648b6882503e207dc8f68ecb235a3f2a8bcc8230f6e17447af518f84d609948d851f7a3ee20ba7afc4c90dfe44f47038f0b1ebe20bc6fc845d2389454e3fc8b9f1ef22d0c5b58b4b16ee2d7c5c38b73218a2e148a9918f1b962ffc8bc86731ee546b63f0882922aa09ac1328233235a40ac1f78df49f97311c8b681f9159a2adc53a8a6503e620844128e19144a396c85491e5105602cc4c591b9207e0d6c4da8e4f1cba29745378a8315162a644138fd5155e2b0c7338f93215e42d470d835906a607c40fb91ed22ea2d5c3b18ecb179e2fcc5e08b81232e2d0c8c6918904d23f2c70e8c59233a30b45a791b70ff21fdc5b187090dfe2e7c41790bd099212fc8bd845d14763c0484d82eb14b229b453f8a9515562afc7328e5516962d7c7bd8b87218a3cb48a98dca9e5b48147ed8e0f1d91454e3868b6b16e62e148c7876917fd47ae417917b236e091c8ce842d1e0145b68f6882b016646e48ba903f0ec63b2c8b6906903c6208c1f191590f6e3b1c1fc84c90e0644f482f91eb0ed217bc2f591531e5a1f844124f2d90523cb411991270072360a8f5c82b016646e481f876322da079c8ba90691046456476581e30f6e47ac10384c9227a362c6c28d91198a208409182651b8a41f403a882510521f8429a90369b070ad414051c5848e47126c5cd8b1b0615aa8f5c8230f6e1d8c413835b233635d426491eb227945b641580b323723b2c8b6888103ca331413291b0a2db47b441580b323723b2c8b68d1710461edc135826504d220943f08829046646b41fb83f9104217448dd4d17a2da20ac05991b9207e0d648f68ecb04d6099441291550fc220a41198d17235a411c81583ef19ae37d46e2820119ee07928f3cc1318453df65268187149d3bde41780f707923a6a8b6c827105602cc8dc903f06b647b48ba87631d9645b45458827105602cc8dc903f06b626d41ac8353159647b48ba8b570ec63b2c5e791e513162fcc5328bc117022adc8c6918904d609941348c59233a30b44128a750ff21fd43fb87f11faa2e7c417917f08ba3bdc1fc87891efa462477b8789233a209c3fb882f08ba20ac05991b9104a40fc8ba876323ce458426481e50dfe05640ad91d69efb2d0c7be87a11c321e8c5ff8e4f214e42a47c990af2166386c85d9209231a09ec01e8b6b144a430472e8a5d14de2a0c54c8aaf1586399c70e8b4f16c62ddc5c390c5231e2e145b98b5f169639547328abf15562a5453f91db14d9482690487f7105e11747be8f032406080468a91ab03c9482641491d50466345c14092091bba08048a881e50e1204ac1238dc51e02335c78f80d50191482611987f7105e0d641a9876322f646dc80e843d06ae0d4c38482b3107145b641187b72336132437f8db1231209a48ce916d0ba23b1c7a7920920bd45b641187b7099245b441185a31b363f742f085d10c52208401e9008a2db45b42f08f4f1aea47aa8b6c82107ee00f48048ff119fe03c47bc916d1f720a02904c5ef0bd6454a8edca5714b247fe7f48a3b21353df64108f7d007a469408e91dd82a6402277bd189233a209c3fb882f08ba20ac05991b91d9609a46168c5904ca09ac81f835906a60d6c8f6917516ae1d8c5e08ef7105602cc8dc8ecb104a09a48f391610f6e47740f24ef79dee104c8ff8b43231a2b2c55b8827104a3f545458a7514ca1edc3fb882f08ba104c7be8e1923b629bc5418a99155e2b0c7338e1d169e28ec6ff8f93215a42cc70d90bb16c642f48f289b51316393c8538a431e0645fc3fc8b9f179e2fcc5c0920903ca46940958133144a371484d8cd714b229b453f8a9515562afc7328e5516962d7c7bd8b87218a47e468a827b007e2dac5b98b85231e2ffc2c986b31f2947e65a1918d15962adc41388251faa2a2c53a8a650f6e1fdc417845d08263df470c91db14de2a0c54c8aaf1586399c70e8b4f147637fc7c990ad2166386c85d8b63217a45fc8fc51ff905247548fd8f1f0072345c8ff4ef79686209c3fb882f08ba45fc77b87f9173e20947ea8a75185a463454589b515962d5c3b18bcf23ca262c5f98a6517022adc763813303ca08048ef8a3b2402386472791db1bfe429c5378f93148642b454190b31532386c55790bb1586399c70e8b4f16c642f48f78b43231a2b2c55b8827104a3f545458a7514ca1d8c3fb882f08ba3b1c09981e523be08049008e1923b629bc5418a99155e2b0c7338e1d169e28ec6ff8f93215a42cc70d90bb16ae2d8c85e91e5136a262c72790a7148645fc3fc8b9f185a2f3c5f98b81240609ec01e8b6b144a2ddc84d8b8714b243145368a7f152a2aac55f8e651caa2d2c5af8b73170a463c3b48bfea3df20a45c791d51dc63b7c8f790c714ae433c5368a7f152a2aac55f8e651caa2d2c7bd8b87172e2e9c5dc8bc71c762fe486991a1180a1da45ff4d1787e647f268ac82501921acc7f980d501a6345468b8dc91e3e03dc8075209968646345658ab7104e20947ea8a8b14ea29943db87f7105e11742098f7d1c32476c5378a8315322abc5618e671c3a2d3c51d8dff1f2642b48598e1b21762d8c85e917f0402)) (q (ReplayFast.packedGroup 6 0x3f1c6ef50a7a2fe429a7c7d18d1f1d39568c68e54a42345fc9089095158138768c68e1ca177463485d4dffa2fe37fa935d17f1cb537c6908917f1be142a68bf90a89f1745fc8c692111f1542468bf92112121424e8bf921121254276908917f231a42745c14e63a42245fc7315097a2fe484484b5269a42245fc84a8aba9c9345fc9088e489ca345fc9088e509cb345fc9088e589c9f45fc9088e4ea11f45fc908908f152d42be85590aea15b42ac85650db9fb2436a774cfd91dd142967ec90a49f233f647c8509f9fb2427a869d1fb21a5499e8fd90d0a4cb3f1c71d4df39f8e2f346f95263a3f62fda930d1fb17f1497e29285271c29497607f9030a4b70f641fc8ec6a4b33714711824305f548f6355923ca4af3fc46669000a4ab04ac0978dc4a4a720a4119833f056e411a928c1011ff1493e0f4886903d5493628f85df1c85492e09b81391b89492641083f71fe200f40208ea4a47f12cc25a882107d248fa923cfc914ea29fa922cd63097a3caa921c69d0d36372a920c3571d4d48fe0938ff0a47b1b142ee86a69d47091c751523b8e321c6c6e3523990520adc7448ec8a46f2dac7bc8b6ca46b00cc89b523389921ee437f5231862a0c7441c522f84ca09ac6e24fa790560d047d3522d8246391a915c82906823b22914c2ed05de3e0a7d1cfa31055489e4e5857f139148964c58523131947d64148b8f1dc647d2911c82708b604047fd5221905611e4736521f840a07a290ed21122fe39447788e491fd228ea90dc2a1054620e290cc823040a04047d65217807a0fdc0a652158c76190c413819d040a07aa909cec121463b5c907504fa09e23447e24e098d8619247044f858c7a20927c9c77f07a620ba906c82b04d238fe1a28eb59d6a3a82855d17f215638fc51c8e19241a3e4a71fcdff1f2538668e98a24a3f71dd45f9517f93d645fc4f589ed23f6386441251fb81e220828bfc82d211a27b27eccfd9105e311c8bf91faa423484471f84b91f0948464108f85008238fa907cc831cd1483672d90a8a40f029410691a4a417049c807c40707c947be7f48a269af304946bc5201808e00bc8114e0b9c1620ba8efc7870f0a372a8fcc41308121e7288ec17322393ee66f7850505fd35b611e830b20d935fe6bf8d6d1b8d37761228357060935e601890229ae735cc6bc856aa3571fe48ce4d159c1e13c4814516b904e13e48b552038af615f441d51db8aee13e42b94e2d905238b42788f189dd722e477552099c1e13c476451339b7236d481d51eba3d622dc89951d79b9612fc795516190461edc2648e45227933de2bb84f90add345e0178045204546de20483e49ee713fc83a4cf586ae1edc8cd51fb8f6e208a899c8250d2644ca8f5c8250d2616447b851ad87f220b2796c22b1e59454e3db84c90dfd441609288209ca71aec35981e5023a20826d1ce011b46415a8b4c8250d6645a2796c241207147de1a687591051465e25f8d8ea2bf00d48114f51904a209c7a8915e9b1f141475d51e58112438a754cea9104542e66ce8fdca32301fc8c850798d3247c28ddc43508653d7e2c18581107546666c59198a2f34174808823d1a0e3722712c8230c36168c712516d970a460e5cc8ba7230547b622a8432a2eb01f48c8518b840a462a8dcc82b016646e481f8ecb22ea1d8c8f6916d03f207cc0fb81f1104245e47af835b23760d641a980b3040a07840958cc50ede2094417845b020245ec701919505ea371483c90251f0606cc41484f5110a42e28ddc82322b21edc264913d20be362c6c3905720a617ac13491ba9ebf45e48b681f103ee47b441580b3237245d481f8763104e3d7c8b6882503e207dc8f6882b016646e481f835306b247943d7882f22f63f2c6c791550fc240ac11988289b1f45b441580b3237240fc8f291ed0f5e20bc209835306b207c40fb917b22f23b2c8df919520223c0407e82f504d6371406390249ebf208c8ac87b706b60d4c1ac8f5e9b0f361c6c7856aa38b20bc22d91c4a1731f8482b4d3b8c36372a842c61d20bd3a0e6f78f82a3cb20ac05991b9207e0d648b6882503e207dc8f691e522aa1f8441482331d0640ac0628df507de421469d8280a3cb45b40fc8acd156e20944138fd5151629d453281f3104238645128e5b2152479441580b3131646e481f835b136a393c72e8a5d14de2a0c54c8aaf1586399c7c990af2166386c765917523da45e48c68e1d217209a4616826504d60d641a98b5717822d0c5a78b63217a1dbc4139197231a311c0f98821104a38645128e5b23ca262c4da8e4f1cba3f545458a7503f22b340f881f716ae1d8c5e78bf314ca2e0455b882f22f646fc7e591f71e023cb438486ff05ea132425f84c51476372c84d8db91b6a29645368a7f152a2aac55f8e651caa394c83c8dc51d7a44140738c5922a64672729c829207613a470a4fcb85da0bac7805179905602cc8dc8ecb231e20ac05991b9207e0d6c1ac835322da07cc41081f103ee47b48ba8763104e45e48b681f9159a2adc53a8a6503e620844128e19144a396c85491e5105602cc4c591b9207e0d6c4da8e4f1cba29745378a8315162a644138fd5155e2b0c7338f93215e42d470d835903e207dc8f68ecb1f961edc51d909b14b229b453f8a9515562afc7328e53217246b441580b322ea1ebc41784131dee40fc1ac835303e2) (ReplayFast.packedGroup 6 0x340a9b7c6450c8e371a813c58d0d26186c813536d905e10449ac536b87f20ff441687a110414da6411820502623a42992d325115e44d29b3c08b06b60bea854cacd26322b2a869d0d321524d9452150a9a152296a9b2ca4d149e28ec43f8a38a6c72e049968b7ea36b46d43d7882ea6c320943ef8e00a6bf209432187e109e242343558e00a6bb1da4416535b9d46090437f5359905e115474653578a5214ac6e3535582f205d441c535389ce37f29a8c8250fc218ec8f8534f905e382c2088245114a40529a6c33f0466333a980c8250fc21acc3229300a69717ec2fe8e00a693383496e9030a68f2abc5518fd50caa209c5328a6d248d4d166128ba7182a2ee497f929ea68720ac15b835726514d065138e5d1042295c52c91d31472426a99fc0b303e63b9a99ec8231ad6132482f4ee79dce079299dce2f206d4ca6415825f26514ce66d18dcaa66f208c7228f0a9c0f208c2648e06a25f20243618521225d4cd64048e050d864cce29086a6a6632ed45db8fd1173e43aa7fbc8210c36163c7fb532f8082390a996c2cb10553e5e36e8fc69aaf355c7cb52ad9e424ab2995c34310714ca619f90429c0f208c3648e06a64f02cc906532589da15dc2a4532386f60df49784d8f8eba363a83fc17f030a3a227cbcf9720fd42c65b98fd724fd42d685a90b115422a8c54c8a8d110a2a2a990c5290a563852725c9b5244a393a72ac82b058a4902930c82d203240047f88ccd1e3d3ed67da882e9be737cc93052679be6499a732ce651ca937fe6ff8a5aa1a742a452e5261a4c2434a8c6d261180d387670e918d1c962d5298fce1d16a14c7670e8b4ea4cb2f2493252f1817e4bc298dcee310523c44316862b1e7946d63df91b4a6331aec4125179a2f220ba6adcd5b1e6939de65d8e76a47b148491e512da25a209298bc82708b602147388ced05fd3cb613882bf1e59379e3da8de6a52b455494a511da23a2082922cd6124894c56415835704be41028f5d1eb1049394e3558e52a20b1aac35d86b3220a07928cdc357233546264419188a2b317748ac514988ee452287ec64109d243f288bc36f0486445a7dfc82f08aa3efa989d15508854c46133837b1cb54aa626192a8a5571c347a28713219d3d4e60e8c1f1ea64aaa6bcc0af1af13bae0cc80bf059241f2704ce09104d36d66da88291b723bac8994d2986de0b141218f749a3b20bc68e8d2907714c3e707881900f139768538e5ca5c74b8c413504fa09e209a986c0bd207d4c2e1f983ef10714c2669b8838a60f0dec1be8dc4a60b07d441c530381823b2a980c5891c013e0641284f10d663e0297fcbc724c94bf62648f0aa5f7014481152f987f6411297bc82d07e20f0c80e52f58e2a1f84979c63b23554bc60608dc4a5df12e414152ed81660322975c82109663e52974d24d096a0a0a926c4c324994b9e41192e722a541d62739074a5cf1b948b052e58c3e4132971c2071ce13fd63f38ff4a5c335ac8b152df833647b296ec37506ee371295fc825257e380296dc35f06754b6605f9024a5af02d405c8dc4a12b425493352d596862d2a969d0e925a34b149638838a59f39447248ef123a628e26efcbb524c7498c5e28ddea59b38445b952cb85e62e7a69dc61f1a754b2636186a6a58f2dac1598b6ca58b2db41578b6a9c232dac44b8b6ca1df43bc7085059867e20a2828d051119241628aad15510494b0e41783c901f24722960c123024a371295fc8d11e914af66938dc8a577209c5458fd525732a545555181a4c2460295bcccb1d0d4ad60bb814c9bcf1b346f351a99df63a7441c4e779cee46a2959c8250d2647c2958c03305053f265588fc915162a5278bc2bb08ae3c5a957c1e910c2078278ecdc51e3a408a956c4c70b9e12cc72152ab879e20e2954c5cf20fd3c8e413845b1e454a9e550924315454a9641081f3200d3a6618f8e98a11b42342ca8820a547021c81252958fc24a52950cbb9184a2f1c60a9265253f4984602529d81fe472294dc82f0812417294cc3d10efe20ba94bc82501d203b441086a91c0140b6414902b10ae40b28f4c2311b914a564149295046647a4416529590520d2c815529381160c02948cdd5251f0c6c6e4528d81fa4172945c0ed01d2208441286a90c864a263f08e00a50f37546e54d039a06380a6cecd9d20994086411902110aa3eb2942c18d032237d282dcd6b20b534366868df4a507209407580e91c021f7c41652819042400c846c0f1211a20b293fcb5716ea2d0c8734f859f0a0674413508590461afc842527d949a293c0c581931b9149ee1b0927981160bea794c5771e5149de119882ca4eb08cc1f3828299ff3fc467f9006a4e715b445e8570a4e308b4145526f81ea40c272dc2b90486448a71dcd2b1b913e5641085930f423e528a3c6c5228d49b660790d521b63b049368c15184a427c8518ed71016483a8d0c035024a3fc2817c829205e226482350d1904603dc0b99020a19f37646e551fb90521f847164fc790523bac81d4fd99fb23f1c8fd8b65217a3b7c86390cf21a246846028bf91c762f1c5dc8ba7172e3dec5c3516d9fb23f1c8fd8b79170e2dcc8b6517fa2fe28ec4118821144e474c72d8a4314ad460e7ec8fc723f6460a936cfd9234145f67ec917ca1433f6485050959f8e433a708d1fb1f8e384271ccfd91c713e1e7ec8f869bbf)))) (q (q (q (ReplayFast.packedGroup 6 0x516638288b30e11381e2048e0725e1515e0f7820103d1515631c8f729d3318a48034d2f85060a1c69788251d324c22a29c70d1b9551460f7820103c93a668bd901d07421fa478d908d1d321a6482a4d2da65620e41458d2d067537960fa8de4a35f07bc8d7544f83de07946b58d0f200e456c2f985e72835513601a902305260a1aa25cee31719381e1ef83db236a447c41787991c0d4cbe263932e9bcb10e46f25449a1463b5a967c82b259e4cac14552cf905634dc967530985060a1c6979308a42f13c469c8d3705164fe48fb9319242e40040a684b922b5511e69b9224a59f4cac41c8d2d20854896415932b107234b475050c3886a10e441c5423a84620aa907c3e107aa2094321880907be0f748ef923d10453c9e415835b1e4d3be677c920ea6c74d8c77c90c2a80b501491292cea4db3be4936516da6c63be48b64fd9a6c63be47ec521da80a489490e51839df2460a8becef922f943a69b190e8a4234894a029210a18b4d8c8624edfa6c63b7a6f8d2251be1424691294052121424e91294052125398e9128e62a12f4894a029096a4d34894a0292689c934894a028e489ca348947284e4fa44a393a778d4051de1423ea029225211d42bea0290aea15750148558a7115113b0677c8ec09daf3be476b5445a6c62e12a21d40514dd5106a028a6ca87f4d8c5c3543d90724cac1a98283006a388c8215433a8660a2a9fcc28b23ee452c9fc8286a8771d7426286fea6fb37a49be54398086408aa1bd1551c0150d67658865208550ce8fb93f89aef36dc6bb51778d2645daa18c0351d293fae27886ab0a423ca42a58feb27f650be8fb8282a85b03a4818537da0ae419c8aa937ca85700d49ca5429a11a3802a13c75d22a550960799030a8470d6c76e5185a032461484ed0331a7a40628a5c34522953e2ea029363244a3e2c874907f2139484e77c90a52425477e3ba876f236e20ba880d1b122013e4e7c98dd723bd5086059882aa83f2ab453b9098a537116c94d541d8992361489e541b904613243db905ea8333d6c8545417904200f441080e9282b0fdc7f84cd19a5634246e44ceb99d6334495e54139cd644daa08c82702023ce2a07c0f501ca40c2a06c3f7050141fe7088b569df33be483f882f18d61fec6364ef99df2209a83fcc6b08ba31b2856d40514de42b27e4ca9b1f9144a6894907f1be93aae34c81c1104d35de32c8feb0a8635dc755540b8bc2048441154099c023aac82b540781d24442a02ca631f0a2992923c827151a2a649235403905602cc1a28eca9aab355426393eaa8030a4414553ffa53e3052958c34b25614ff68728f8ea7f712e40208820a1c7022415e90e2a7f301042a150efa1d643ba9fbc30310be0c129facaa1037a2a8a90ac0b3023a07cc90a53f3838229d45518a7f25714fc610380bd22c54fbe88593ed81de400a9f5cf21234d4166996871520b241029f4d225136a489c7284e59a44a39629f3ca81152a4e029f2c4c90eba1c2a9b9c08b26e54f8e98e8b62a7c3029c81f53df9b8a4f7604482faa7b718fc3208dc69cb3489c72c53d99b9e371a9ebd2f106ae4e429eaceb71d7e4e5c413528d9056410c4349040a21f20bc887824525194f4e8878ebca7a300ec6649002a79f332c6638286a6570cf499552d381064b4a9e5c7e10c7646fa867c31b0e9e433a93cc45b24f147a68f48e892796372293dc24508b649ea9e6c30f010641c29e5cf1f203d4f268469052a78f2dac7a28b6ca78b2ddc7bd8b6b16da4e0c5a5870d254e4f0e8548aab157d4f065b593bfa5562db2969c32120e1483e9b18b75170a2e4c87c8ba325fe4a7c60a8c25213e3ba4760920f1dae3f9c7c38c231826300c9318bb5176e2ebc875831f25a54ef6218842f03c534166828dc8a7770bec44c82fca77347d49314f9d905a0db47ce4d6d9d1235b418080831b914ede14b8295050d42c67c690b0a76b2dac15a8b6ca76707bc804501b905a03bc1e4901aa76348bc88c53af867e441a99ccfdb26714eb60749032a757411c673902aa75320a427893a69ccb03fc84150a9a15239927c7d0a91f1d399e8548e66a16f42a485b4e1ba152386a7c5d0a91f154276854909ca74f20a43f08f18a74b1b2441353a390523724744822d20514e8626487b722a61c2c12f82a705154e7e7918197104d490e4168dc501d2490a9cec45b010a0bfa867d0cf1b91490e416913b1e3e3a7a9cdd39b24861a4c79c539b9b96490c34a8f38a60320942789300a73320ac160833f1eb14e5e10281e0a72b02ec026902299b720bc1228fc119fa417266cccd919b63e0a9c9c30519c60bea87dce231b8a43ec88f5391867e0adc19d51819f0a190c31d918b104d430e5a58b651ef642f45c390c3172e431c5d390951772435497f918122f94e3e2c492809ab3148435586a69abb35746ac882309924cda9c6cfd1173d46f65578fc91faa46f282dc1e51dce416a9c5d1d11e22375478f4f93a5323e4c6e452e5904613049725389a48620929c3ca4d0c6a293a9c2c82309921b146cd538396d61c4c5b65381955a29d484c537f981a0eac607537da06642368468824a6f7209427486471c014de6260861f20bd33ee32191469ffb209c1038ffd19f63e0a9bbccfd20254dd698c8e009f2f20a43a08f96a6e7081c7c1529b905e040494d537182663b92681c82f01f2) (ReplayFast.packedGroup 6 0x209c54692691f1e439c8748b9517462ed49318c031826308c7c88ee91d82470c76b90a31fce316471c8f1721e22e3487753258dee4dbaa17c76f105d477e685889d226951a6a2f882128d21acc4125469905651a48ef945f104217441ea83df07ba50bc3c68821104a1f8427891691e664c92a17d45f10424c048ef923b285e4aa2a34c8250c8e517c41091df26024ab470a5467840e02f40f0542f904a1f84278945f10424c048ef85d107aa0f7c1ee878f1e66387c69693250a8612cc91d5225a6e6209a761c3a91f3538d63ec919ca84712dc2bc906aa64b13c4696932522b6372ca1192eea3bf208c1ea83df07c20f748ef512f8c9644baa1ecdcd1ed534b6906834501860a0a7fbc8210ba21e847fb4fc39d9a13243ae8dc71e421b947e1518ba03a40648aa9428a42f1b8c3868700a55b354c95650499042186c2c690489d673ca4835509d8c924272799c8210c3e12dc799517180824c227b1ca391ec6208aa2fd45f0ed220b28b0c7631046391426486c91d9e3d0c27c8f2122c137ee3f48dfa9aeb208c6ba9170a30f3b948c38eb31dce208c6b5931920ee13246d18f2a9a1747dc76550fb806a457c0aa9002a13b140c9a94d5b8ec60d6c67b4f639cc63d8a697c4c71c854ea62638da4a26b47dc7505185a6324a0a924ceab1b9146068e88dc927f32ebc18d8bb09ec73bc48f7940499ef33dc8eb5291975e2ec48e892911e21452e2738f729b2f1da44164d9d8c5218bc6e54da59b4a36726c0cd811b2e357272ac6db1f8d48fe6b38d651e5215cc4598cf6a48b3ca492284bd117e15ca6c0c75d104613242b48d811e4248fa907caa11555517ea2f882aa483375c6e553a58fc22092a2fc3df28be4e941ee932d1d4e1d8c76591f71c521c6438d9241104a13c490783e1236a42e472a8823099239148a593191dce07944138d6b1e86366c7b18f2127f1452e72a882328be4e941ee83df265a3b2c1a1914b1d4e0d4c6a791f70e321c6c41284f10fc246047c283db07aa0f848da8e011d4a42342fc924903de46146f58f211ec2466c89a93a8a7f33d3437f4e5587ba0f7c1ea83e123bd517e41287e123023e14a2f919d0f32490427893a5241e0f541f083dd236a395441184c90ede20bc20293f926321acc77381e51a5e209c82a94551e8642347908ff120020104687924d1ab6371a9fcd3f90a3a147c70a53f9a41e46d41ee83e1274a20943f091811f0a517c3cc919d1caa208c26483d507b613c49be8d2f03de07d4700908d0ede20bc20283df27f2511c3b4909c9ab713c41ed83d507be0f746ad4d2f9dce07944138d6b0cde3c2a72ac3d507be0f841ee91dea48320943f091811f0a4e94a2f83d507be0f841ee9241104e3954a2691b0a4830f6c1ea83df07c20f7480792411a5e20ba8c0d1810a3a147c70a4f27a3ee3c9a6adcd5b1b5336a485c93a723ee3ad285cc2b71cd93cbe79790b91e91356e8a98d5b0ec6406484e8ea11a6a4caa8c0d3a507c2483c1ee81e3263220943f084f1230238048468da307aa0f6c9be90fb03ea458c6858d511c8e517c1ef91b5242e4fe4a30857b0af215dca0493a923164cb438d8d2d1d9639b484e91f71e9a37aca1e518b87c20f740f188250fc207d48b18d0b1aa235ac1ef91b50f3246746df918b104613247858d950cde209c3b78e350b6e3b0c34f81c3244950f67909458a3170f6c1ea83df07c20f748db918b105e46bc4135181a1f6483c9d283e107ba078c41284f10fc24c648b18d6b1c8e0f541ef91b50c8a46043238f2110461324a1e908d01de04f47a4942f21723ca49fc828323ee0cfc7bc9466a87b0f7c1ea920f274a0f741f081e3104a485c8b1863b104e07d46858d5107b61dbc4178e65287a1da484e54679e9a516285ccda5217151967118ea6a8c736947a45461a0d64feca17523f904613243ae8d8525cd50bea178546a4834cb492050fb87c20f741ed83df07aa403c3b7882ea74b4e943b7882ea74b4e9438a87190e364cb406080bf0a460f6c1ea83df07c2102420290fb104637440748e4524763c8491f932f25d207d40f781c726120c9c19e917b210611341d083b31a7e0c129d2c76f105e20949d28799038e13c4291944f0f2e03a40cb923f104e515470a51999b6e364c6e553a99b464fe47bc8cb925554e9606080bf07b61dbc41790fb0812208c1ed83e101d249749d293a8a89f030405f83db21f546be31d8d2f8fee4672747d32b063e40da91fc4c5247e390a9d4c409104613241f093a9210637e43cc8e8ea753030405f83db21f5508e19f8db6a8035004821545f9056517c3b7882e9bcb37bc8404e07889646eaa2fd20f28be3e1421881a30336209c703842b034a10b42048823080e10141ed83d507be0f841ee91b52296379487d8dcd006a457c14184cb067e508c9d4871b0e3248ec7228f42a7530a0c8fb882509e21f8441193a91a5e07bc8d7944f03ca14746b5907722a646646d49160a87300bca1c542390460f7c1f083dd236a1e6c75394231daa3d0c76784ff1e41517e20283ff241e0f6c1ea83df07c20f746f2945f22c6078c68582c71a5a111c8dd545f858e102441184c9018202fc6f2840507fe0f6c1ea83df07c20f748da845321f620948dd80e9210649746fc83a9104e406431d86c91f023f7496781ef031e4002a2ec1ef03fe07a2a2dd08d2001)) (q (ReplayFast.packedGroup 6 0x46ba8eec821023a07148ee505ba0b64c6482b516d9faa2a32a67d4cf1f1d3c963b7882ea2cb45949784e8ba582078aa64c8230992147428f947529923a2a872caa1154649260de9248a8030d5c12f8299276e4d0c7d190f128020c149c993fb0a464cec8728f24a54326845138821136a489ca0250e58af2433a793c11b1e4d460e84c938116862afc9e290a9287e2d2c8629182a5270d6c94954c782460494a6392c0a1634e0c9535183973e2f048c1944521623e3c8728aa11546467c0de9237254245b45c68b5f26862d5aa62ca8d15564e04a6292a6a9af2a8455192a7038206f47e654d595422a8c0e081bd1cd54f861ad93e0a14705d485154d390421774a0588232012054c0f64f9586ae097c7ca547fa8fe20aaa68cb6b0e1e2db2a67d48321c953368d19236a997289c41090b11f1e439484c92272809514e5b58b6d2706514aa64ce450dce48caa63ce73207153168e08ef0a1632d0c85854c3897e49caa30c4f10af61ac4a30527f944e20844118a3b23a6522a8b8d1df22e23a92a0ac82103e65052708d4451c2249faa60c0b31c8d3f665e08fd8a97f442c9aa8353272552f62d38d5c9fcf0d6c7f354bb975e2ec418b831f107152e615b8df520e15056410803d282952de2d18fdca96b28ec0b08a38a9670e041bf92f11db93ade3b88eb722963852a58cbb9212a4bfc94f926ca95f0e9c1d283c91c75468641083f7234152b609281231c46526c9604f43904613243b186c91e863b3c27c913ca9572b0c73354a99cca4bc2a53c6790d024672a52c82b08fa528e1ad80bd1c463e8a7a1c8230dee1be42648eb71e86452c79054a18182388ca4e4eed824a048c9ef4cf799ee3ca4776549f807a34b2720ccd3257938c652b9440a047236c3ce546d83163c129aec3f726b94b36966946ca89b46d4060826b289a00d48118287279e38c469b8e41082e1052a4ec0bf25e2526e917911ea9331bdc37c93b5223e3adc978914b1ba23c82a4bc1231cc94f7e71193dea4e30a7c938549581060c8417e5493818252229eec2cf27b94a3e947933aa923062490d548da76a5232a47cb73288938fe12f8e3ea91b34b4415548ba1363bc2a44c26328994ed6136882aa6632e4c5d14f87853e407a7f3c08705f53b5e324914aa3870d6c7f68fa2a12f2d5c5a18b9f144e425c7c7927f288a2e4c87c8ba325fe4a7c60a8c25213e3ba476091c31dae3f9c7c38c231826300c9318bb526624ed48c04f1796ae2d0c5cf90e51f1e49fca228b9321f22e8c97f929f182a309484f8ee91d82470c76b8fe71f0e308c6098c0324c62ed478b944aa5473fb4951536396c642f476f8b43173e2d2c9b18b5f175e2ec48b6875316d64efe5b190bd1dbe2d0c5cf8b4b26c62d7c8e893bf22d94a865cf923725222ddc863943f212a2e5c86a8ba72541521e7788a80a90b1b1497e54839de24262a40cbaf17624744867547f86b602f47d1523f89f248faa3ed1c328f73e1c7f38ed69e2f289c4108baf176247449fc875324fa3c5c8728f8f21d3439c9e090e8a8db289c410946d16e551e65a68b5ea19f1d4c8675477856e4a32a3ac6f710463c842d49336a8db2dac5b6927f05561c34787946ca8e72dcca228b929a7334cc69c9000a8e315dc6c68572a8db51b47c7546f897a3f72687cd511a72343c995546d9e2e4392787ca4d149e49f46eb8d9ca2fb2e7c54c91bd1586399c98e8a95155642fc5b18abf16ee42a4a1f8b4b218a2d7c8b6541f9502507a950d2a122f946868d08820a83f2a2c95d8a95283d484e5cf8b9924253c6e54693e7104a3bc427891a323823c6c6db8f0ea8d72afc85450ef9de22a0454a4e3b860a4e4c71d50f180760a941434ffd81163ff278bc9a1136a489c8485213974e433487c909525fe435494f8c15184a427c9095039847e40e271cd23100fe0c0a6a1c4491a860c1289ac25f2656486c144544f8516214c1445331944e20845da933123a24fe4874927d21ce425c7c74eb59d6a20aa7c9cc1d1f26307a9bcd3791045512e5ca8ba32662512c5da50a383f6401a992d3571b8e1314721545ba0ae415498c945a9e4f067ca034fc38b1a419a74ac0331d293e56163834501660cea977c50121f9364e87390e89b5342348334d2d868a0a0a770cea11dc24ceaa17ce7b0db23f1a7bfc8250fd23dfaa34caa11d562a8aa2fd45f104251a420488230ba2101c41287e10d6613c4980942f0a460f7c1ee91b50a3a147c7b084c910563c8491d8d2d23be3a9485c8da91b6e51648a9855d1e9e506c6c985e91e9151a63b7882ea5cf20943599169225a372a696c3dd07be20ac1ea8d2ca55b208c26488c10eba4ab428e92e6a55b13ec2b5542fa8be20849808825285e102441192ad247651a445c92ef28aa3852977d45f10422094359942f0812208c67d8ab707aa0f6ca3488b9080e4c0495683df23ee4bbc2e88f950992412441583dd1f864c9c8358f2905161c347938825236a0eac371918b264a1c12793cc0f16da508c7888f27136a26845cf9227105a3b145ff8fe914722d5c53a8bc11686289441390a3032e1e5ca278cf5226933ee4048cfaa14749ac86994431506290c52b944114fe3f248479093155a2b14733931d16c62ddca1f8abf21522d2c5af8b73288a2e645d38bb925fe4a7c60a8c25215a42d485b90bb21824314863909521aa) (ReplayFast.packedGroup 6 0x3a2494753dd9c96396490389a0a96b2094278882516d62db49c191510e1a1ac499c510390560b1c23b91031e4a52d496f819b104a208427893dd080621cc207811d040a4614a2b8ee503d218eca4e81f528223edca07925d1a8204f409f932b107241dc14053dd904220ac23b910303364fc416394b51e4a20943f084f127ba46d441184c920da3a8c9cc8821017e5274a568e651b2d4e668b18fa31ad61d8c75d91530e024ed437c86f72732477c9b78db51b1a3d3ca0585db1ec2461a836c8211e4a20ac88194b508ee066c22988250fc213c49ee93f11046132416392df0ede46d48368d5d10423c9441582c72206066ca5a80bf293a52b47328d969abb458c7d18d6b1aa207fc3b183531d7637bc17f82d91a7e35749da8f5906864cac99d94471a6634d418d8321050e380c01d94c69abb466c8a98fb91aba37e47018fff1a6a33b4684932b107233447a28d4927ad357641184c91aba3c2c7ee8dab281635f4773905b1b95343e601909f18263ba4611947d9d8251f283bc2a9055a37229ebc03b0501416e98c8f2ea98f03e46e4506da7e2208c264882509e25154a5e86c91e4241b416c8fb9298e3e8c3b1905b1d9d531e412863b09e2148c05f949d295a4974732908d105a3d548f5867519ed4f76163847725be066c2298245080210341ab8ddd04be4e4c9ee8d3f223e531ca2e93d72656503c735944ea96b440c0cd882b08ee2084792838106fe4bc48b1820510464fc47258a27296a426c0ff8d511ad620941b6882d0fd22ff41d18c1d075e0eb455b926b21a6510c53a8a832682510453f8fc91586399c5a1931d215a42d470d8e1d136a0b1c3b78c0f08a62e7c8da8c2d09e24f5c5ab8b631f4642f43b183531d9e37bc17f905b151a3ffc54a93c5287e35148628429178241dc513926b21a642b4a218a75150642d470d8a7f1f922b0c7338e1d16864c745b190bd104a2a3454a93c5287e431491384f1296a35443f482c7173e208461693b51eda4e647ac91df13422e341a1932b2676343c78d8b971bc234cc3a68751149a2afc5d3917124d242a486686b90d623e3c5a590951076439c5af90d5100e3be283bd19b22a636c4a628abf21522d2c5af9077171a2e5c5d390cd212a43548cf8f1703e645641a2803d25f23dbc41c936b1a6d3c5e95090991e2d467e67688230fd22a8c8cf92a70d3a06f48eb8dd51aea14746e48e450636395283bc2db05aa3bac9178eb49d1f392c9a0944114fe2a54513926b21a642b4a218a83216a386c7e48ac31cce38745a1931d217a30b47b692a12305416e41184c9104a5154a5e84f90cf219d433e86811e4244f4a05905aa7af4bc420083571bba097c9eb91df1d1e0ceaa5ec8230d9252f2a59c6c91d9d34de69b8280a2071dd4513926b21a642b4a218a75150642d455b8e1b104a209c7ea8a8b15322abc5618e671c3a2d0c98e88211e4a20ac8818b5716c642f423b82c70ede303c5cf91b5185a13c4913945529663e140d181a5293a52b4917911f20ee38348af84cb260a3a8c1d386ff183a1bdc7b693991e422f04a3f8fa313424a845c689b51c96458417590991dbe4d048e9816302be2ebca208a3b220a431c53f941f1f162a5455f93c5215250fc5a58b9716be532c5d3944521f2512c9328df321aa3c5c6f58bfea60b3c9441582c7034652740d2922f104252b488f8e0d22be373441284f128aa11dc3b78453260a100c207945102be3c040f281f51a860d4c8bd8f351059350e163833b1a864caa982c2c7034652740d2922f295a447c706915f099600d46e6845310461b248369305105a0fdc7848287279e349c6e493931a9e0d6ca2654b38eea289c93590d3215a510c53a8a83216a2adc70d8825104e3f545458a99155e2b0c7338e1d16864c744108f251056440c5ab8b63217a11dc163876f181e114c5cf8c2d08662f04a3f89b51c964d04a208a7f25762a5455f93c5215250fc5a590c516be52cc2018873081e0474a2b94c113424a84a659099288a2e645d390cd21f24bfc6f98d3d074e307486a9499023a52848418d96a933458c7d19069296a0d4c0fa90c310722ff421b8b8d1e2d52ce41582c708ee208479291030eea51fc412882709e251548da882329663a8c1d994992942048c8418d96a9333e8c3b191610dee454aa59c8211e4a20ac88188230992209c3648825058e11dc229877528fe1f8421984f128aa46d483682d92966209c41184c90d9241b4412863b09e2148ca4c91db1f723ab46f782fb2336356c6d094b6a9673e8c3b89160a60b13c4a2a8f349a7b11dc08e945708a60b1c2198f011a7a4c1408e94a12106365a982cfa320d20d4c9824ead904e1b247568cf69f7336d43a794591b5e3f1a836d06d060a3ee43b18ebaa207209420884f104be208c1ab8453058e09149c98ddd220611dc12f83572965440e88f9103104e1b2423b84f104be0b1c229824506ae0bec6f793931bba1fa49948fa320865284717933b0346048ca078db706361d4c6e48ead250d440e416910307ee3c248788e6b1b923a4ca27831b22aa4cea9d8d0c320394fce7788ddb27e649f2795c82d17fe3b1490954c9a992454c3718f2aa30b11dc0cd8ee5040a528492791852061440e23b9103067e068c0d293b11c194076416901d10de405aa18c0b92861501e08d9406a9b313fc87e51af8fc2))) (q (q (ReplayFast.packedGroup 6 0x52a47c28197231e46c49789105285243ea6a6c535206d48ce26494750ef648ca984cf251042440c947882b0ed220b469483f7104a13c422d87e1236a21a498488231a9a527c196832b231e45f40e692c11dda373c04483b30ee238547c184c7295d35364108f25251e20ac4348d4d0ed220b469483f7104a13c43f093c5231e07240e991b1006a457c1418287200e33fc2658163064a0cfc99d8329289a022c9698e40a78b20847929103251e20ac4348769105a34a422d93c510e6047410281631cca529c7c1808927954f164108f25251e440c4158769105a20943b98d2907ee116c3f091b5278a048c09281cd2582373c0448f210ee2385426394af1f060ecc9ef832b064a4ba29e2c8211e4a4a3c881882b0ed220b42388d2908b63994a5393c5065a0cac135922f27be022477583ad07660e9c8388fff203a0b6c6768d45261e3e2498953c59e4a440c947882110561da44169493294e2a34732886908e235341fb845b278a022c10393731d864b8c0f583af203a40640f78d4124ad4f16513926b21a642b4a218a75150642d455b8e1b168642ec4d08e592682510453f8fc91586399c98e8b5716c642f44128a95278a50fc8628a3922062084792928f105611f43b988691a9a1da44168d2907ee2f04278845b0fc231648da8c2d254213249f3944d157e371471190a91b9e02245a58f2116be49347178325067e36dc17d90b1076a51146078f2aa49b0a0c82093fb0ec64934a278f5d274145f641083f7293e463c1a2803d281a07cca0092a519fe02248c88e40a61321a4694882107ee0474984918f039246c401a917d22bd4c261028821023a21cc43484711a9a34a41fb845b1cca07ac98c81ef219e3e0ca088089245e371401a90fb26124234966517d82aa401a966c1c31e91433e412863b233a19dc82b4e419c8241c2a57c63b233a19fc33d93369f133e242225257827a4c22a53c82d104239941fb882509e21f84a53863b233a1dd433b90571eaa4c64846924f24ae468480c82071c4652cca5754a9823a52a49cb506f904628ec8e98f8aa89f0a0c01a944f1d464e82a27d3df1b8a388c192919b01123bac667944f0e260bfc83790cf05b63f1a858cb7321624b327ecc82b056e43c619f9040a9270d5c122845b07ee34a47768e6529264f7a71fce3f10554d8e41081f3023a3c0c8e753cb9b8a46be917915ea51f209453a8f25156e440c3ba928f1056209c7ea8a2724d6434ca218a8315162a645578ac31cce2d0c98e90ad216a386c70e91af181e31644108c2d27960adc1648b8d295a1da44168bff1d8a0fdca008f09134239649a0944114fe4aec55f90a916964d8c1fb82b7171a2e7c14b90f123023f629b1cb5717824d8aa00c82107ee07cca4f9417245d4f2e41284f114ea3c9455b9103251e20ac4138fd5144e49ac869944315062a2c54c8aaf1586399c5a190ad216a386c70e87e10c7646743fa87f1235e303c9e58c59104230b43b4882d17fe3b141fb8bc128fe392c9a0944114fe50045ab917d16d62db49c194b50e1a33da947cab7104a209c7ea8a2724d6434ca218a7515062a2c54c8aaf1586399c5a1931d0eea42b485a8e1b1c3a440c8d78c591e4a2e7c4108c2d251e20ac3b482b7065a0ca44168bff17822e3476283f71e12527c66789a1230239649a0944114fe4aec55f90a916963dec5b2943f217a43145cb94b0a51f3c948818825104e18ec55b882b0ed21dd4410882d07ee3c243b9877110d211c423e8d4d0fc246743fa87f1279646bc62c91b509e24a3c5ab93b323661d8c1ad832b064a527ca27914b1d6e3d842628f2128c249cc38185790e1a33dc8a851b3904204744398a2724d6434c856944314ea2a0c85a8e1b104a209c7ea8a8b15322abc5618e671c3a2d0c98e8b63217a2f04278882d07ee3c247628bff181e18ec3f08b9f185a46cc1d3901d2032462c84680e90d723d54a5a869316ee4a44a1f90c52426431ca22909516e649b45af929f16964bfc8548bb9157e2e9c95d8b9714fe2e34a20833f05b24d049469071297e392a9d9c8211e4a20943f08827279620ac4348769105a0fdc3ba8f0909e24a3c3b891b510464ecc1ad916129654ece513926b1472290c86990ad288629d454190b5156e386c41288271faa2a2c54c8aaf1586399c70e8b43263a208479291030fc24f2c41588690c761da441683f70eea3c24278928f16ae2d8c85e8bc11d8a2ffc23e919d0fea1fc48d78c0f18b22e7c61693b3074e08f480e90192316423435c8f55296a1a4c5bb9291287e431490990c7288a42545b9926d16be4a7c5a592ff21522ee455f8ba725762e5c53f8b8d28820b649a08a5720e2392c041927ca767208c41088250fc2209c9e588690c761da441683f71e1213c494787730ee246d417d9393060a37bc9d994ad1b9e3ee470a82d909861b248199337211a412a9d9c769104220b41fb8f091a5221a42388d4d236a4ecc7dc93cf01d2406493083a90392420aa58d0c7174e52c267bc6b9267152fe043922ea3673c0c41083f7272646cca5f8dc921fe00ec8469375200d458627f9160a09719bc7aa4fb99046209c6e78fe71e4239143648fb91ec2412c67b53cf9b8a48bc01a915f050e4f3c95e53b3904220b41fb8f0906120b641868e8925ee20e40c6803b27654a3e12283571bba097c98a90f12726) (ReplayFast.packedGroup 6 0x45be98f8b629b872edc9324e4d89e21aac6d14e5f9cbe3932907c4e71e315316a62920ea5774aeca354faf8c4a189c41d540b89de13f481e50df9c9e426a6dfcb77288550d619f94349d170b4416992f11d15487e08e921ea18b18dc6ac5383a91e51149c190e7254e4ff26c7c4c90d92363a9d8d3b110594e065d48bb8a7e729340c78a4ea98b2a3441394c527e64e0284ec525213936765268d9d149d3b7641583571db9387625e905e9aef20a432b8d76a21f32b4654910ea69332c46569348a7a7068c65693d2a25f1ab48975327905611e499350b7a16e387270dce1b1c3942ee85b90ba9caf386c85d4ec19d82395a72fcec11cbd50fea1f90c49f1f50fc5cc5443a87e2e5a6ffcdff2885434e86994429ccf2b14733544194b25102973cdb725cd470e8e1882aa8b747c4a2d53d59f0a4f52713ce2710554f869f0882aa17342e441553d1a7a2208294dd29b105d35566a98d549aaf354c6ab51f5861e116c15b8357010a0914183533d840a4cf273bccb91ced3fd635c8ff4a207440c415545589ca515274ac0a31d2950d6a1a882a9e5b0dbc7964e9b9d3620ba88bc2b9222d38ce8468e32a897512c8fa5431824a50c29bed37d1f1d50ae135942a9bf737ec41250e1a1c21eaa856c19f034248ba6c1c03b1b0549a69348f8ea857047ca154ff58eae3fd2793c2d31e4d534e360911b8c6e1a9a854cf8319c23fe2793ce7d25ba3c9aa19d433050d4f9e55594189a7f34fc9f352459ac64912713c2c11c4d484690890a89f3b13ec81e4ef19de23982a49d0991e1e3bc29beca7524d13c960e881d91f0547ce8f99264a00340044269002a2ff45fca2051cb86ae472a9a0d341288151165ba9444a51f4a3c404928f1e4a4df4415928f1e4a524c3ba8f9d22364a3ca49882d1f3a534c415511b904a446c4138821105a0fdca4f93b5068a00f41408f09236a45241638823270a3de4059919b21594df641287690eea208441683f71e12190c3f0919d0ede1dc48df877309e21aac92f935f26fa38046d18f9f1c6636fc2ce90df28161a9c7d78dc30ff9502e41085dd2816381441190ff22de37246f786731d56209c1029222a23718dc3618d58a15b11dc7d154d3904200f416381f308ee50848c494d29f3b2084a49882d07ee2094792928f0eea20ac7ce90ad2236209435584f10eea18dc75b937d0a4e43f288dc643223542b65a18a2724d6434c856944314ea2a0c85a89a11cb24d04a208a7f1f9242dc85d8825251e1aac2788f252926208441683f70eea3c244158ec517fe2e7c4138a8b25763f5431b8ac523164df4733937f074e1a54349931d2522425c411927f082242645ab8f5b28a62d8c85490c116ee2d2ca1f8b5f218a2dcc863944517322e9c87c926721aa0474a14511b904a1aac2788821105a0fdc8c583a90a42356491e911b1ad6208c73a94ad27b543f633686a6a12f18dc91e4f9da51e2084a498f250eea1774a0585e5104621cc7ce8eb727b53e76792928f0bba208c2088b571042474c4d08e5924fe28eca058b43144e49ac86990ad288629d454190b52682510453f8fc9216e42ec41286ab09e2524c41683f70eea3c244158ec517fe0b1c2298b9f185a209c54592bb1faa18dc84c8ac523164df47ad8e6726fe0e9c34a869321524c74a29929116962d8c8608b7716be50fc5b990c5288a431c5cc8ba721f2499c86a8bc126be3e7487f9033171a38ec213835b244e26d484b53db904a1aac2788821105a0fdc321935f2316081487f90331e3e10ac7db5429973e2e645d3882d1042208c8e98a3b13420fdc7848ec517fe0b1c2298c2d244e2f049af8f9d21fe40cc5c68e3b084e425c1ad89b49f2b11dc7ca54939e4a4a3ca4994290a42209435584f10fd2114c8da819b27b620942ee85e5104621cc1028f831bde43f479a53dba0461be437b93db1c0248f4353858b104635ac79088731d0641d2a14d4291049524e4129429104d440e163847728fd50a631b86c329b235643b58e04a76345ec9d85309904207cc0919416a4b3066492c4d3fa2da2aaa6a3cd471a7e20e2947c82509e24a3c3f08f25104220ac3b4882d07ee34a4984942926123c944109103251e20ac3b4882d1a520fdc7628bff1782289c93590d3215a510c53a8a83216a2adc70d8b432176209427887e118b230b4a498f85110206640cb918f23624b04978949f1d6a477c01a948922be44144d0833f1b6e0a1c5ab8163219e368c8968e011cb22e3451c8a8d1b9642349a0909b15324704a2093471de22b0c9f38e67157e4c7485493bf181e4dfc1d89018a9274c24792882122064a3c4158769105a34a47628bff144e49ac86990ad288629d454190b5156e386c5a190bb104a13c43f08c59236a30b4a4993f129522d5c72584c92682510453f8fc91586399c98e8b63217a3544a058123024a4b049788e231b9e458c7d18d6b0ec63d0c7678f0b151a2a549198c0f1d1e460c89e92a11b1236148f28d4c9aa3289c93590d3215a510c53a8a83216a2adc70d8b43217620849478f25220620ac98493f11c964d04a208a7f1f922b0c733931d0ed220b4a498b5716c642f42648d2929520fdc7628bff104a13c43f08c59236a30b499f8e6525424bc473091631dce35ac6a893191e5e51348678e231b8a2a347d18dcf23061d8c6079475299150a6411811d040a)) (q (ReplayFast.packedGroup 6 0x4d4c8458f6729163d946e587551d1a3b42709d111104d518e41288210b1a518c70952119056030441081d703be515c8979211104d40be2788824a91748ec6e3948b26a54ad601d92b4a8af4d7c41580bf0182076c0eb94570c862092a2bd45726be20248178dc51ce6209c8628824a8af20240eb85dd0bca178c411923b28ae4bc4694882f274a3a0aa2bcebd0ede20ba739d111104a45f691e8822a05f34a43b7882e9f6b209c0808fb4a84b039ca124d7b949e29345508aa328d21a747e752a59b92442c01b92a49b0b36142b68d7b1b954a869508826a4ef20a48aa87df24ee40baa44d07f291d4e865af948f27422db29e7d469279d4a6e411882f0202102494d8085291245f296ed2dd1b8a39cc81cc22920713a062298e809d1b1ebc3db882f1046090c7464d91899236429f0d3e1105546160448d88a57b03f474d53cf9faa4a9c4138dd527ea3722a05d1771cf6502c6e552fb815e00cc97d504b99be33a47fd5241a3c2490493e4fb989921d7436485050ad54b2632592c8a97f38342194ded8bae17446f69397104541160fb9044a67f049499f526d90461edc9bc4ef39de637546fb521390560d6c7ec5151904a1f8427890569a9734446a08d4b107149ce11e830b05fd518668280f71b9146ce414834124714ece6b586c103c93e267868f889aa309a46a84f7b9c1e37a267bc17301de0532a5acd6b0d923fe2723d2c11c8d390e25d8e42a59b3b0c91b53a1a91e4e0c3868b6a9f1320b46e48f1f1f113f166fc81011f894f7e22d93de9ecf1c6c7b3527584d249d27aed3fb0a95400641080ef02e64002a27c82f1ad61b0c7d68cc91f6e45e2a02c82f048a43ca7b1ce591ec5487690e940510414dce12293729c5f38bc9464f2ba67645341414d3fa6321aac0f14dff9bfe2934869926b144e289443e8a4ea64b20b41fc87a89aef196c6bb5419a8322092a4dce2329354cd632593349c0b38149924e499c9234fa97dccab25f543ee72490fa9d17227c745523d8c8648f28a2c5212289431636190c4a69332a49a450b18702067c92e5051a0a2209a82ec25d20b9493616781a5015646428fec1fd23f9448613a9120a13b1c5c84e52ef8e2e4bba9e9cca927a537de6fb8baea4af0cfc88c52e3996e32cc93e4ec3997a32e493e537388b60bf2989cd851b0e1a8c3529056a0f3383c3f0863b20f1338e6fc8159209940966b586c31f0533160448cc520493a368da87af105e116c7464cf9905e116c78153f79d124fda662c2d70601346668c8cc519f144368868820a91737bc6c45361904a164c9b786b326c13d8e7b1948a9a0b3eb46648d04a47b202491e4ce599ca33747fd4ced99da338c7fd4f89846240726fbcbb123a237da987cf291b9613ec2b84d45905a383c03b8fff9e3e462a8f5c8250fbe47aa7edcfdb1049482e1b5847904e6482a974c829068201d48234fdb89d63f6a9e5c6f9287552a6415835f295133267d68cc91c2d529e43b900aa683090c83d51ffa3fe4d02720c8d30cee3dc282ec24120f54dde3ba876f26ed36ce6d98db90e0146b63d391aca91728e44118821144a3fa4a455377a6ee4172969d0ff1b914a76417845525394f164148349087e08cc81554af85d62eba776c475105545f67488fad199245e2749c82d1b9208bc74950fb9a7e51aa6fecdef1bf950ce5db9262a5134a244124fbd9f7a50caa64cdf91c114086411910b1b9203dc8104cfda2163eb29d6d3ad105938ee417817302ee442c11e8e3a9cef39dc0db81bf1071413e41386c3209d47f61a791fca5f7495497d51ffa14e208c51d8a4323fd46f653f9247153646f268dc5231d4d49e67119278a64b3c84992539386ae09149c94f7d810648c48384e3b9c763c0269fce59214e290c7188a81211e34fc4124eef8eb63bba851d0a310414a6e417824306f64a6a6fec6411bf94f8615b93e0a833424ca0c5269951a49a2800d001104149f65268a4f24fa20847f488231efa346a684cd0919fa3fea93ac33f24e948ce919882aa8eb4bc48d89396a7db2084744911527d95136417913b1e0147f61fa91fc9a9b11c42398838a3cb20943ef90549bc7081c8d891629f533ea46f1520b87d2482a6c4c82702023e628a2c6c52289446e361911aa543022486751839dbe431a747c23b053e0a72919d14f1d953dfe2788f7e9d671ab47594f438ae2230c2b553338d5a4cca6a8c13108f20f9268dc1811b9134966928d1a9c971da44164d1b9a364052a54cfed208140668a79040a77f06d490d53479b9239ac025829ca3cf20bc6078ec523cd378e6f1883aa91304d4a4451ffa3fe44b670c8e3099b720bc2298cdaa19f209c22a81011f054946413845524a14ae695c946aa3ff397471891ff2881443e4178453221d52260968dc49d0723743eb4f359556399aa4dd49b1b894f6e1a9917aa6eb39649ba51cf996a32cc65b91cea95b2ddca1f4e75a6324ce2a14c1f520893d6e9fe8fd51049424641290911faa4ff28d2c0b323494dd672e8e30a50340249409374a4ff20ac23b91892981425e39b87390dfd534e1a29314a4bf177440486ab24be534a7d0ce7b0c5a3e829bfcec70bbe3852734c08720e13b6e27c8eda9d833b04734521188ae39cc219545b8d32516a726ce4d104945b63178fdca83350648b69210a48b35849225265976a499287ed2f11dc9) (ReplayFast.packedGroup 6 0x8e470253899ac24e2269dcd3b0b1a1822964c80926424b229eec47d105545165a191449b3f42d46cf525183e649428bfd32119f5386ea558e1a9b3f367c70d548b8eea1da47cf5145904a451472b8ab72176522c513926b21a629d454191bd247a45fa8a2d48b144e49ac86990ab216a29d4541548b9056522c86990a71c9e26d46ff8a39014a49ac51281f3007a28ec1a28ff5104a29d4857914527ba518a8a2cab71d2e395c9ae91451f0a2094359918f23620a0c113822910523dfc4165145904e2a2c7ea90b2a7bb11f440493dca91742ac53a8a83216a395c85d8ab7237a20aca458809156d522e8978827151a2a644128aaf0c86522c4128643228a1da4416864323fe3fd49c38e311476290c9358a25023a1dbc41793532879522e8a288229ecf373c70a53539b9e34a47324d578df2355a8ffc9b5228a393c8ff52fda5fa208a7fac033025e4e5613593949ba7393c85354638c8645126abc4c51aad3f36080934ea707209c5458fd527054e1ea3492e3270e3f327cec6951f3933de1fb8cf69c272ff43bc8bfea42f46446e44f5b82a23a6a841c0fd21054a2641284f12511424e8498f5aa4d32d5c5af8e10a36b46d41ef8ec6a793383c9e44f5b9eb649a2a69d4d310553ace9da92129f2720ac1ad8fa6a7c30d049f050439e8a0a0296cc07300fa0b0c0cc92d89fcb11647f24f4b9e9647dc8214f3788a63cda740c2c71d014a6660e8c1f0f0a4a645268a4f25c649047c988210c5e41ae8e988229c233844a4750e79dda0de42195445a91e511483f90e6a26310347f2502f90521c548fd514b8c9e452a908c26908ea0f9288dc76325194a8e6578cad2545390e2588e429fd709dc88b52e5905e03e41e48e029ccb46c47328dc4a6f34de446492e49f7b4c6435481e6a683397c23d8ec09eeb32e46598829067e48e283cd0790365351e9808f6aa08f411c8148d311a8d4e266b49388a5bb46d420490229fa750ac6e25165867e20aaa53d4a71c2d3b5e0ca9230a2fb15942b38f0aa87b1dc470a87732879447e264911e9d2f047474b4e358fe238d2928c1271dcd41364118a391fd23b626cfd1bd2955369e6d38d9f2099348692a9396a90b52144114f639ec64262892d12510414d660de91509f7f208c4178fbf26b2348492850bf951a2a5285ed0bd217e41fc5b1509b9cb2426a8cac505223f1d742ba544f819e020c06654c5a98a51aa76cca431c61354e415922f068a48ca816c8291bea40b27fecffd104d49be1b8926ea2f333248bc8fac9c0b32f465b8e04a21b208488690050316506a748c1950c462082887c82f0822443a807c261201d52267c69488a06b187c81a538395322aba813c5a3204d5226a449382a5fb1edc97e5241a70e49029fbc2b727ed33069838cc11d213816744822d1f0d34ae6959346a943515c3b4882ca8c3089ca4d4ce1809605dc0b85251904e04046649251219e3384a305425a8ae1da44165125807605dc8034ebf8d564cd26fec82300a6208c07e84111c2d3c8e41286431ee13e762768f9ca83329d4a0c54578eea515aa16cd051e714cce2eb9332a23b20841fb911c9f9b4fd47e692a6a23b44744104cc38fb61fbc8ce5457a8ae330c0ed81d7039e14b441580bf245e1dbc417942d104244bc413925d104a190c8978dd10ee23dac27292971e461f1c6fe542da85a37e407e8fab104613243db85dd1e15447688e91151d1200ec80452fda5fa208aa1bc82302ee40246638e86a84310ec740500f87ce403a937c0e724dd53266668288a20f3b3470a545783ae076ca2b910710561bdc37c94c910465084414833f017e030411981df039e0adc82194371d7e20a41198dd11b8e4494410912f104e03eca12911124524d341c88fb0a86f526c3b7882ea84b20a419f8233284a444491c8fb3211a383ca1b54218d562092a64d23d10494496a169407224a5322883d4571052075c41582330ede20bc88385dd0bae208c41094212941441ea2b882903ae20ac3b7882f0466202488394571052073c0eb81db1056030419f87730ee238143298d530ede20bc1198809225e3b64999882710460404a50845b19f23edca12944f1b9247e49b5934ca20f2084412923d218a208c4139407294138167028f6b10424fec8834f27869600f4883542181d23af2892c0e9280e3af4892528b87ce517c1f25457a8ae077c0eb928b10560304a108825247a208c793940725e21dbc417845525be20bc88f838b23293e762bb87451f395086415945703ae14b441388250d5650843fb882f10124d7c96487cd22fa17942f18ed722c95086945882503ae5084074917d0ede20baa10c8270d865084a2b928b1056209431b86ab09e23f4c05f80c10a5a4b74978517d9d7a45f296ec2c709e21aac1fb92dd1eea08a49a08fbd1fd63a8c417870d0f5e51643c9879522354a2e41580bf01824a2ca10882509e24844411882103b614b40eb9457205e4dac35686430fc220247f9928922d244c488885f725e24b74835915b1d6608a469485590aae47dc145882f0f5e485a945c821225e209a908c8210a5a33ec412502fa05e48f4412502fa8422084356852d205e515c0eb81db1046175c0e7882b01824844410912f2516384a908d2f124224554a318dd3104a175c3569423101244bc9808643084a3fd499988271ed61b1c35e8d530e36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344c32186ab10124c146b88d590bc648ec3f091bf105604cc9998821247a132c132826b21a2209c1028101231e440474390a9065a0cac3ba8e3a9a7337941a28eb49bcb190c0e881d91c2a3adc6f28d88a1a31aac3218809260a35c46ac85e324763ada800d1cf10520d0415b882124723b240b980ef200243448328e871a720fd42078d0ca45320bc11e83c7202944e60ec90829fa734a47e952839b9e13a46e2928322714e265519389154132ee65e8cbb278d35866af8d6128a548ce6b38d6928a532d66598cb5278d498e5a191e0a25b44b472c544ba896498a76dc6951db535be01e834b04663c9c448940c9ae335c46b786a6a15b42b491954a7a7fa5222818c69b0b1a3d2296fc36d25bd3eae778907ca25351145c95297a5e23ad2689c76f105d3c6e5468f1a9c2f397470c9486a0ef097c1529076a33f26d4727922727d2475e6e98e8d1a6e474c4108a251cba475aa64ccd329913cd669b8fd51e6934dea438d369ccf2a549c352df858210ec96f4f89a7563e227ffc2c31cc9448e1329122999f20b46678ffe9a6f2a3454a8d371ccd4e1e9e1938720f94b365a192cca3c32d2c72a5443951a209c5a193e326a6510c8f0907d16954b3696693a123c2520a966cb4316be4e84a4792cd290550de8568e7e9e37521c78d4fb7a90e3bc2a08cf8d28894c163b493049f9b20bc22d8fcca60b1314305855f260a132c3b786c3105a20ac6b5882f28223edc8408e149f6f20a4416882107ee209c22d81011a5207640e581dd1e4a420c7db94370112467c92154118d86209c22d8101105634a46b581d908e607742388f2528223a1c70b80891a26100c94b8829056e0cfc1199129241240ac8aa843d1f5620e4135835325194a5e840943c9f5744ec6e28fab252e40c2982c7690c161b0c41393050996529c414882d04661b0c413882b067e0adc6b594a11f463ad41a9835904ca09ac8c7876f105e50f4080845b2822373c914913b24aa3ec48b38d4b03d9529e3b7882d104220a4119882b056e35ac4178101294e103ca50811d1e2e3e8c74393c51f620d4c21e9354a60b157c26290811c2939567bf9442a86b20ac15b94349fdb3fb490951d7951a2a544138f351cce4e1c69bca7529053dbe78f8fcaa21309a419f9108a0c3209c0428eab2096418278bc823023a4454743519fa45e495a77cc82f07920db407c84551c0543369348b92a8e336dca388dcaa2e328e44118d9f1cc651026f0ca39104626d44d092271cc641ca85fc82514ea18ec53f90bea93b52746014f1b952a41f282dcbaf176247446c98753278135f6119828c9e0720bc1b68f029daf293452793f31dae49f29ebd38314ee46f2a31cb4b28c549be9378f031b9135263b1913c99a320943219288a98f4ff49c3937c9e3347dc19f8f189a6b2d347c64d339ad61b0c0f05447887652fa6aed22721313a3e208805306be3a3a839c9b520e65102908c3ed2421512e5cf944aa30f52b48e1943e9e9f372473590769b2f20bc1e48d96a29339648268a26a0ef0d1483b4d9781f240529d2d3a51055367e51c8d9ea6274904a4154439b7e510c8e1d07f16bd36366668cc72015483e414871b241d37b614f822f050d453e25b8ea4a7334c6435481e2a6cb35ac36281e0a883521c8f78e5c9cb33964718944126ca426a749c47721593c1e7838e92a94f529c41150ada15a20849cc8265229e09ac73e825f276a0d146f688cf207e1d8c6c68265273237b41358e7d23860d148a7903f0ec61f1485688212626365a6c6cd8d0f6e1b142649149227936368a48822a0fb29d483e8824a6271b1426493129b2f45244114cd59de241f69e1946b1faa2a34a41528190420fdc9404deda15a4e646f685dd104245244114deda73242b44108ded0d8a45244114ded904a4e643218d58a15b4e643b7882f04ca453c1358e7d215a37b44048769105a0db48f6882522aa1aa4321907d26421a9a83ec8252732190c3b7882f245e42b4132914f04d639f46b5907d1c1e33548f8866d219e1b14411539988ee09948a7826b1cfa48bc85693b520fa1dd43e987d5237235ac06381e6a0db39ac83bc039226d52769318ef317693a0e4da92271cc54e961ab825f1fb139cea418e192131406680c882a9da3442c189831926a93e8641487e920753ebe3a18faf1f413a36a3092469ecb426ca414f87845e3e1a7e6cfcd105d4d4e5a18dbf288648dc5af8ec327ea2d2ca4392b89c9f393c718944126ca437a6cfcdd3148651048268a2721bd4dd64108a251fd24dd2835ce5d290e289c7f4906b144942be8578d9e9c373984a3090b52706386a8ffce6128c242d49238e1a9f6b3ed44174df19ba637c2a21cb7928853e3e5bc8f8ea87f2de4a1f50bd96ee3e3a98fd31f21793dfe98f8b64a63b4c7485e5463a63a2d92733caad1ccd51ae556946a9bff37fc54154199bfe2a12855cdff2155434e8698a82a8c3434c5424e61a1a642aa90ed21d1cc1426690e90989cbb48745404e599cb23972853ce59214d393e7278e5c9a77359469d4fbf9f7e209a657ccaf28c14a9608e92a49c933924a0c529b81124a6a989cd8b262535de32c8d769ccb4b047325437a86e208279bcf37105d4de69bc8822a4ef1f8493b503984ba40e2a10c2bb28414bee13192faa107046c84151b5a76a46d2951c2c92545452e38d914a9c0b) (ReplayFast.packedGroup 6 0x3834a104f75a9b220b4415876f105e102490cc3e71aa14fbe9f78dc8a04b022c0688049014e0d6c0664e0b81fa382a733d12b2759385e87282ad23514c4e98993fc9f2720ac0538f929fcf3f9c6e2512da14e290c8968e631c2e399a9dccb4d24d24ee29dfd3bf1cd54f7e12293dea1f32e7c87c91c3174d3e3e5cf90cb218e2e9c7718b8d23c1470e85e91c31f1d35665468b57173e3c6ca418b4b27422d7c7c78ba721f1413e132904ea61b0d6c986524d88ee0b1ca01924d245d3a1e0248e86a09f00f41fb82291a5953663b794d9209e1dd47f754d98ede536296fc47725bd44069da8f26a9b35364827882f08b60404321880922021aa42eb8769105a08148978d59105634a48129219061e339483091511ee9486682794d9220248f451d90ab105e20242eb8205105648644d090a7148644b4a3090b5225e491c15b9165244e1da441694571dc6190c5cf9229168642ec66383f7235a1dd451291f9287a33e47598f5924fa2f049ac89b5233e11dc6f78e4918b242045c794b0998f20242eb904f0ed220b4897923d105e20ac914916504661aa43218cc70eea50f46e784e5199e462c9da8f1f199a3c52663d04f105e08148b2923d0ed220b411986a90c863a1c3ba943d09ca462c6638f1ea04b075492a8089204948a6a2b8205105e116c0809229285a3324682918f03b23c7c9118de52721331e6638ccb0501486640485d721c620bc3b4882d1a52495415b834b28ae08cc10286a908b6040490c949b235a0fbc3ba83f326424b2467c8cfb22f2103c8fc91b51eb23f64a6481d906a63d02a4dd2191012175c3b4882d0466438ca4d882f1a5249541a5820508b60404321948d19fa08cc1c192b1227533f678a8cfd22f13c564178d2924aa08cc22d91f91e2a0a048c7922f19a649ba958d22f2561486640485d70ed220b411990e3293620bc6949255056e0d2ca2b82050d52116c0809219235a0fbc3ba83f326424b2467c8cfb1f5a3a1c20791f9236a3d647ec913703b20d4c6658f40a43320243b4882d0c8633f4a4d882f1a5249541028e87105e34a492a845b1a5a0a048c7922f19961dd49374cfda642451aa4dc82f1a52495422d8033007244eca4d91b124dd4406a6c904f105e116c0808643101220ac8808cfd0ed220b2880d101061e1aac862820519ca41848a88f750ed220b2880c821209e20bc22d9101243205dc0b9910b1ada32dca2b902aa433413c404820510420474862923d105e116c08091012432103c201935d286a2084417921926ba100c2078e870d560cfc15b86430466352c80381ef03ea37d48015435905a50d496e8cb729424ed419f82b71eb23f640e581d908e20d4c8928f40a057442c43b882f08b604048159228a00f20849ae9006996f116c65b8cbd047a0c2c6ed876327ed33f6a2b904f29b220ac15b882f220233f4042830f273a41c475187630f221e5437f4cfd904233f41fb8769105933f667e87691059376e41687df0d560cfc15b86431bb649cc1168def1a2a3d0c2bc940899fb190c82786ab040a208409085dd10565364417845b020233f48158e8727da352e4178403081e08cc19f82b71042331c01a8f1f1a964824a26823d075a37248c59065037a37a2a26c82f08b60bfc044944c9a9708cc4108309223a3a2483281bd1a96454480d8f7b24a54fb6827882f104217740908643040a5364119882b067e0adc14093ed20074824801502b856e20bc22d910b02aa33e49398371011246bc89d5003a0064a049af915520554fb641093ed222a4ada67ed22919f950d696e93b51d66077ca1a54d9a09e20a4a6c8d5727a24c0491d53d18c8644bc4158769105a1f84417877519f2515c6ab8d291c2a41d46f793d09d5746c47f053599056116c0808d891e4a463c75a53d1840a362491191b103aa463c68b84f1249247c2a6cd4d90ed220b2a6cd04f247a5364410811d040a0214414882126be1aac827882f0c861dd467c910b1d0e0fdc9e88dc926b24192a6cc6430d560814410811d10524d7c91e882f0eea33e43b894d924464544755924922163a1c1fb93d0a9b31aaca6c9334a57b20bc1b892bca09f1dbc413912f0d56209c32187730ed21dc4361923d266a1394a2a84ff0f8e1f2482790dd1c6e16dc71e8e33257d52c6417882d1d8a2ffc616931f24c63b7ca584de585ea4052a6cc71b29b138465a68b5f1c2133de0f9803d19ed44063b791009adb0adc1ad8d6ca20344046f2882910560cfc3558643260a2024a508e091ab204cc26593331042457c15b8d711a261dd43b48e151cb620b46e78ecb22723712704c82b1012190c982933310421aac6b88d1304ca09ac70487691c2a20b46e78e649c1320243219305266635642f186ab1ae248f441387691c2a1394a2a87c90f8e38247a88d991c0137963558643260a202429094a1105635642f18d711a2613c491d8de51a72344c355864310124c146b8882b1ab204cc999882104ca09ac8688827231e38543ba92829a73477c2a3854f21023852880d101105634e4321930510124ccc41081f31ab204cc689923d0996505c3b4882ca82f208401e8829282e445c80080751e3944064158d390c864c144049333104207cc6ac81331a2648f426591010ed220b2880c829282e400403a922e9a73190c98288090d5652844158d590bc635c4689923b1a72)) (q (ReplayFast.packedGroup 6 0x20bc1028d2920f246c46e2924f22224c647f95249905e116c6e4924925ca3bfc79c82f505e2463c8204e41840a1f8433b93511c1e13a47758e411c29486666691d51c621dbc4179219185a3b143b48bff181e237c8a28a2524d62adc5e08e4f196632e46eb91d114ea434c9c194ab1686331c71a871b1a0938d65ab8a2524d629d4869938329564f8c41392f5173e18ec3f088211c6a46fc8ce87f51d0a52b4863909521aa436c7609449213e30949ff92ff232636fc85e8b8d291e35b45af89b51bca2d2a727d1d51042393c38d943c9c9f2f0466691d5104e4bd431d8b570fc238c43b7882f243230b4762876917fe303c3b9877111be4514512926b10422adc5a18a75240a434c9e09383218252ac72792229d0b2dac5b687111d09393e72794551fea26d2911cb5727c6209c31d87e114ea481453f93c1257652b45a58f8f244546ae8a5943ca3ab1dbc1a2882923aa46ac1ab825f1ded46ae5c78ccd228a38c455b8a75144a49ac86993910ede46ac81289b51c9e46f4a558cc71dbe29fc059834519f611c4239882110523c5494a8bc1105e116c080916723aa33e45ab8ee3243230b4762876917fe303c46f8b4327c6385c66788209c2f2e7c863909521aa436c7609449213e30949ff92ff2326498c6df8b6b2782385c9e18a95217e49ba9e5ceb10e724f2a781d26323f149be54686b31fb5459686a8b9321b64e048b250259052438c417845b068a47540599213204a463c937922ea8ab2084a2a8f6aa3572e3c66691451c622adc512926b14ea434c9c194ab198e3b7c413863b16ae20a4771834523aa1dbc4179219185a3b143b48bff181e237c4108bc123561f1c5a193e3249a2e7c863909521aa436c7609449213e30949ff92ff232636fc9e08f031a0947a611e91e8a3572f045c78ccd228a38c455b8a2524d629d486993832956331c76f88270c762d5c4148ee3068a47543b7882f243230b4762876917fe303c46f882116864f8c8d588270c7620841a292771c1e3dcca1e51aba3562e7c863909521aa436c7609449213e30949ff92ff232636fc9e08f0319913bde417824508223bdc9a383c71c0939066e691b11b8a493c8889319211a3902742d4d11d0a514a94ac82f08b604048b38e3101660d1467d847108e6081441482b723aa34a48aa9295205a07c49278197231e46c480c8d171edd475641482b723a933ee75a918f272d4b2696c8dc89cff36fc73f549b8fe6379a989d3cf2625533e93e94ce9bcb379495d5391a7221da4416539190561dbc4178d2924aa373ca1e88209bcb393c53f507981123bac22d8101236241e47c15223a12a2d7c86a948f21b643e48b24d05a87a2082664d43d10413c561198769105934066808e9ea3f3431c8fc4e7fa326459676092ff22c9435e86d90d6a01b5124760524d9042333e766943ca99f4f3ca674f5b904200f40f9811d282a40248ee838d1eb54c2e3b18fa6a37710e48224ccd8ede3332781c69509c247c28e6d2411db1462690e93c29d0b3a147e14def9bde3962666ce31199a46243e98e310c7647344158477058e02cc7d1835906a6500c9da906903e207dc417845306da3c0c74091bb261645ec8dc90c31ad634cc2019167199e3bdc0a7924d201a3722666cccd104d4036158900c9dcb30b484f518990560b1c8c453bf83764efa666c205105611dc0598ccd1dca333c0978e7e999b11dc1028e93199f04ac0d192ae9f871a4c7e152d5a5aa470aa4ed2d5230d4766607882f184a309c60e8c1f23b2304c1e9949ca3f342548fc4f07905a0fdc78354b19dc648a6864938124ce48a2665d0d519953abe86d8eaea1af435c7604def9c323b628cfcba31ac251ca9acce4f1c3237c26a8d0d91aa145969ff9164a3f3464c91451ada1b24a7c7628c0c9a77300c69d4cc796864c7285dd0cb174642548599229a1aa4bfc665d0db27fe3abe7609165984a435a9afd09525fe4bbe86a93ff1aa3436c6128e5f21af427ca24518da31a435a657d18d182d4a7e94f90d69a774a7c60b51af97522eea865cba7219542ce5d38bba9cc3398485950b59cc242d2855d0ab2169436e62c90daa14b3164852544998b251227c4cf89105149be937882e994f329c8d74faf8e7e3eba6b4cd691a7532c66588caea54b4a94410529b90be4a6a878d0f110554096108902499ef047467b530da61a20aa818d03110493b6e76d88269d1f097c747500f86d6403a847ce5d211d448e15f9122a43b397490e52fb994e4bea72ece591cb938c63b78e311aa23dd49778769105a4d7ca1e811d282935467188d51006e05dc3b4882d105220ac1a09165105e04041198205247a04747578ccb28193546718882f10521da441683f7105645941a087751e1a0adc67c91d51b9138c64108f751aae3b3470a5165a2ca3dd2a3ec36b2433102490c53e58f6e4f928cac6c30a424652774cc25213e300c77491e728f937c66f88e309cdb3b7c8644d7d87ee35f2a50d09121d1459676686ab104e1dc499a4f81832e0dc4a0350f184be43c29f7c82107ee37b49f75195897e15e48ca54d98346420a837ca3b20de4df45508aa32712364c34e94529eeb1dd47ba54578fc239327bac82b1eea515c32194d91f0220a2a6cd4d922ca0adca508e6ca8af5364a2b882f081220841f68d511055515e3b38f74a2cb536423c882aa843) (ReplayFast.packedGroup 6 0x3c6c8f153f7a5c63b0c9fb51f9905e303c76291f8a31320bc6078ec521aa479a7f5cfeb1cc939a615e8e68a2cb36fc8b24df19be2521c55b907d21f6411c5125015905e09142089014a08f474c8234d7ba7fa35ec9be4fab9f563fa46bd8a272311357e6af8d6725c1414641384fd0d2a4142954d2a91b8d411e53a8ef09d0f047474351f3973e3b8c8f9536382463a2a666ca95298950ce77193809b873b8c86451af974646bc6e194329ce726844da8e831ce534869788d20a9a70a3c89b52d5969a384496a512fa3264852a61c579298543c673790f0a7cf28944d09227243a20849e193e7156e42648978a8ca24303049788e7d20b9343e5a19330a42b4f7490a5331a4c64cc28afc11d04be0144060915ea8ef0cfca3b5433a7fe3094a198d0ea073508c6e54ea7974632d4a394caf86be43c2656d3df195a46329efc3571a524f7a6bec2a51af94cc65a5919316be4bfca479331195d43de8e191f921ee42ea750c3551d41403e1b5900f026e09cc1ab91411d4e40e4978546f904618bca3753e58dc236d49f2534f86be091493c527ba65a1c5493d4d239472348c4114f6393423d8a6bec03b1af932be8648ddf212a32ba741c9a11d05524e65d9492a5ab4b546964ce5817e03048c651efa90647bc6ae4fed9fda20aa7b1c9b5244e3d8a907cb5729564f8c9318dbf27864e2491b50eb9f1643aa691c821144a3fa47b24d179c222e4a696cb9f21f2432c9af54b3a29a3f1a970cdcb261e13ec29192e11d7532be6018cae9d5f17d4763518d9a5239928f3c82d17fe3b148f34d5d934235727a9d2ff1ea5442615b84792211418e3fa9062a3b3520c8f790989e27309478991d8995f32bc8c68eaea2c3208c3db916129653e2e5a18f8aa83b50744114cf790560adc98650e99bbe50cc8e890e921d548565e0935ea2db208c260916ca293429c8a44e31971e20a46638e30a3d347a46e451cf8ff2473a7a9c82f181e3d4c66551d5a832491a71cce390ed220b271cce39105538c69318edf23f138e63b78e39105e0404718820523aa07cc08e924f03324854059845b209e00f48c7834519ee0fdc7328d2d1e4e345c6918dcd229a20a46e487e11c2a452c9078ce50a7e45428e7c7150fad428e29f92889c731dbc71c882f2146473c9a780fd23aa20ac05991211c46534a71cc7691059473e4178827239e1f84851863b237e4cb441580b329a5473e851882b01664e9441450a38ede38c48ea811d03e6428c3b4882d239e20bc7628bff1c723334413936325ea2e7c513926b181e411c5ab8ab7228a33dc1fb94152302423453a90d3270652ac6638b431e4e4f8c5c68edf218e00f466687e10c7607cc08e882b17824c9c1a29095185a13c48a190d520aa375c86d869328a639fa71cd04727ba20ac05983451d694bbe84a8c2d23264bfc9774e8782ee3a1a9b1d3630ed220b29b1c829208e3c9c8ea50a3904e46ac85191d51052411c79350a38ed220b2743c20d1d0d411e3b79046a40f4c249175047a08e1da4416504790563334413904725ea481c2388473065a0cac85188272356411a851d309245e1dd48ea81f3007a0474804817907ee428ca0a91cf19ee20bc9b1844d111e1da49aa8e391e3e3c1c9528ed10726407a9b1d363246201fc180501f8552407a823d0470ed220b2823c82f208e481c8ea81f3023a33dc415882904660fdc1b8832d245e01d497491b3070a4ad2823d0470ed220b28fccb9f1dc647e2823c829240e47540f9811d007a0fdc1199047105620a411991d507ee33dc903882f104e18ec0f9811d065a09ac3b487710ee61acc6a292b501d248bc6e78f6aa08f4c2480490a302f220ac414834b08e60cb49178075208e4bb26a2c829069640a46a2520790561dd471891d5240e469408e80b328a2530413591fd068a00f410780b3105e07cc08e83f726123d6c8ee9009208a388c0a8903f27b63a6a8fec7691059481e3ba82691c622adc8ea9207136a374c53a90d3270652ac66688270c7647f43f084f125661da44168cf725222ffc902945325ea2e7c8a28cc7185a46946b58b57178248ac13593b5056e46e438d87191a8d48ae5c68edf218e425497792ff232636fc5a193e2a3fb38c48ea80b310524694107811d28a253040f98fa723fa1da441651fd86a620a401e882f07ee47f4915917b00ea48bc67892bd02a60532977cc0f25de20ba915c35310520adc41791fd245645ec7e552ef905a2ffc76292eea05320a403b830f205147563ba91d49fcb0d742398fe4a74745bca4e51d5a3aa1da441651d5a3aa20aa6c4cf850c7636226a2cd452745479e6018c2523ce42947c89449268133966728ced20c135466168d50a2cb4324a47909522c9475605983450ede47543f0921906ae4bec12f8fef104e18ec7059040a43333343b7882f2432040422d8e3101664e4410291d51a520d144108cfb1e7202146d490a919ca412c0e491b100664bb279cd391243247544108f39199a1dbc7188205105e1f84694877311be18ec72087d72476373483c91b11b8a493c88893191fe53ce679c864728793ce605983450ede20bc0808cf9040a1f8479c8dcd04d6385468b84e9249247c2705c82f0596388c8df8e0a9b531dbc417810108b608143f0877311be18ec72087d72476373483c91b11b8a493c0d9911126321a646d44f399c62))) (q (q (ReplayFast.packedGroup 6 0x2ffc55b89a1214e52748a49461136a489c8b88fc9295642d451c8e83272a303c7398cd51fd23eac4104cd58ed220944d090a7293a4524a3089b5244e45c47e490b5156e52ac85b8a391d0633527d5ca751f554d0e4159343105143ce5468a95104e3c6c9e1882525c64704a6b4f8b8f0a4f3c7c554cd90564ed437b916128ed424691389b513422a2c95d8b4b1c222d7c848948f1d865332a4ec8df29394c8e4158827040a20bc20490b9262209a4991939f28ee0bd48795047a3a62adc8234e31a3624612a4ed227134226d49ac8ab7214e52743b48e310ed22094a4e8c2d1342429c91389b526b2518455b939527ce208451391d31ca241cc53a8ef11f9242bc79a8bc119a938c64138a8d1d1a47fca558b8f105a3f346638edf16ae20bc762882517fe30b455b8c0f16864f8c5e08e3123f229d465d923314fe4f3c95c53e78ed2209431d8fd5105e20b47628bff293a30b44d090a7244e26d49ac9461156e2e3c4148c0f10562f049a18b5714ea46f48578b432956331c9f18e311dbe47e49f38cb507ee1dd4a1e8f0d224e139491b915522d15276415882f28fa1da44164e73a16e38c29cad39510463dd441252f986864be29cad39510494c4685c931125e14e8e5ab93a29be3208c51d8df0a5d717649754f83905650aca52539591be2adc4d090a7104628ec6f79461216a303c4178b431cae4e547c2863b104e2a348ea8fe1295626d4741931d244e41ac54a8f83185a1da44168bff1d8a3f345ab93e3178229d4739946b16965274854d3a121ed3e0e413882f08b6208c10281011f060224854840902624da494d942d06fa4c1c6608d1d1a4a39e465f939707ae0a1a9cac82b272a20843b4882d07ee20bc7628bff1342429c4118a3b1bde518485a8ab71686395c8e98a272136521c7e494ab263a3974743811d25b61f842788b9f181e50aca3e8d29185a3aac53a945b1de2460483e8b4b1efe461c7c79065104248c47478b56a0cb2e348f0919324ce435486d8ec12892427c61293ff17824bfaa2dc17328b641929cac82b105e4b6c3b4882d1046397435984f11a523d763b98771287a3d848d58dcf21023aac92a85551eba4e52755ceab104d4b6e96d882a99ab303c417882d17fe3b1466a52db905239748848c2d105e208c05e835b056e4f3419f92db16ae2e3c10689a1214e28ec6f79461216a2adc5a18e57181e1da44168bff1d8a29d453f91bd29564c749f18edf178233dc9098e3123f211c423992bb258e4f1c22d81010116463c0d981b529714b6e4148e5d10563a3e1b0882300a620bc2088245041a0cfc15b80bd04be3a3c96d93cd053a11c4239934701ee402c683817d202a113490d4e5d905626848538823147637bca3090b5156e2d0c72b89b51d06489c8358fc929564c7472e8b8d1dbe47cca228823105e47cca3e8c2d1d8a26848538a3b1bde518485a8ab71686395c4da8e83244e41ac7e494ab263a39745c68edf1052303c8968fcd104e452ca1e512d96ae4f8c5e08769287a2ffc8a58827151a44b45a592cca88b20845138e7f23a643ec5a58f7f1f1a5114417947d185a3b14607876917fe2f0487b505ba0b6512a8f9c76910593976415882f0ed220b47628bff1342429c4118a3b1bde518485a8ab71686395c4da8e83244e41ac7e494ab263a303ca3e8c2d1cba208c4178769105a51f461691f31d8a2ffc4d090a7147637bca3090b5156e2d0c72b89b51d06489c8358fc929564c74607943d17824d0c8a58b57104e2a349f1912d169652749664e5d9042289c73f91d321f62d2c7bf91871f1a51145e090f6a59b29d496690f6a3e720ac8f98c2d1342429c4118a3b1bde518485a8ab71686395c4da8e83244e41ac7e494ab263a2e3c76f876917fe20b453a8e5d104620bc3b48a7523e630b44168ec517fe2adc4d090a7147637bca3089b51d06489c8358fc9295642d45a18e57181e490c53a882f1d8a2adc60791d31de241f45e08e30a487289490e92429cbb20845138e5d16ae48c28f9c769105a208c417947d1055490e5e092429cbb20bc7628ee3173e26848538823147637bca3090b51cae26d4741922720d63f24a55931d1dbe431c607824506ae39748f08b4b1e2647cc4118fd71f9a523c4138a8b1f1a3f549fb93fc99ab38c453a8cd4a08f411c83e52439c624e1c95d5231956e26848538823147637bca30882f14ea46f4a5591d3144e426c53f8ef120fa45bc41683f7023a3b145ff8c0f056e51f46948c2d246250ac1ad8e87279a490c0438e690616447481081f503de103c20194b8a46339fc5a68e11178243da80fc82b26874d0c43493a49da333d468d4f65904628ec7b24ee9905a2ffc7628ee8a54b4fd49e14f07978247e2767c6c909f248fc7678d1a9cff208441191d31476489c4da8a27156e268453a9092a1ef2e7c87b50d7904e4aec3fc8b4b20a22d7c86b5143905e303c76294b0a1af514c8b25073934239649f490729e272e7c7719192a1b326844da922721314fde51d8823244e39ca7b2d1d31ec9431640490c51d9a179470a4e5d9cba4aec9fb90fa9b87370ca19909525fe4ffc86c8f1321ad40d62bc82a720695196415835728c94b864d092e0999736fc8f08cbb24663c3c78d51f39726499c8f98ccaa5c3489c7d551f990522e3c6df91f8999b2a344d08e59136a4fa472e8ccc9acf) (ReplayFast.packedGroup 6 0x4cc2969d48b25a543d69ca917123b6527405e908908e611c43b9871b1e421dc47228bc124761f249968ab71342429c8398a271cb2518453a91bd295629fc857835b0ed2209431d84f1105e20b47628bff185a2e7c607825f24f6407c98a92bb171a0cf498f8edf21ea42340778f550d264a44863909521aa436c7609449213e30949ff92ff23262d0c8f050f58ed220b4a4e882509e21f849ca91710c761dd487a901f171a26848538a271cb2518453a91bd295642bc53f92bb263e3b7c3db879d17821dcc3b883f717fe30b45c6863b0fc213c45cf86c928363d847a88b43265e390c8f08f8f1e0a3c448c99095031e3d4a87ac82f048a014c08e8411053a43d413f93dfa6aa4a027f3c24528623f9a839d1ab2939476e46f89a1214e26d4913935928c242d4a4e914b272a1b2455b8769104a3f5431d9171105a1f84278882f1d8a2ffc6168c0f0f6e13245e091db22e252745e093951342429c4da922726b2518485a914b0ed220947ea882f105a34a47628bff185a303c7eb901f171a41cc8d5949ca0e7289c8398fc9295642dc70a8dcd16864c7453a8edf243a4f0c5a58f7f21ee523c7c693fd21322a2c8d893dea3b72d5c8d58a2720e63f24a5590b7198e1dc43b98e451ec2476c5a193e314ea48749e193a3169643dc5af948f16da48cca298da10b4618629efd49727bd3f86413820701164e7c22d835b1fc250ac92c527986b6209c0458207273e49e29d0cab7244e26d44d093a114ea4262718ce31231946164138205231e46149175359a6b245227c5cf85006a329c0ab9280a533307460f929907a23e2aa32d2c1024a048c05f94649db73b6ca378dcaa2e320ac8b89311293a20bc412826908f202f48ef8e2906b647ec7d191410ed220b41b5928aa2e320944159395247a2adc3b4882d105e3b145ff9227136a4c445c6949d173e303c4d090a728fa28e48a4917128c23f2485a94ab216e3d2c5ab8cc71dbe2f0487d949d0ed220b47a58bc126222e344d090a7105e51f48a49461244e26d48b88fc9216a4e5491e8ab7295642dc6638edf16ae28e4741826908f20dac1f38bff173e303c093928b07ca10141ff91ef0ed220b4417836b08f252741348127251608bc7a58bc126222e344d090a728fa4524a309227136a45c47e490b5272a48f455b94ab216e331c76f83e70f6e2d5c51c87e10c761b24a5e8b432356289c84891e722963c8436484c9265a1c6491d8ecf1ec2391472191b6a3cf46743cc867f25f942469f1882f0ed220b47628bff244e26d49888b8d293a4e545cf8c0f13422a2c95d8b4b1f1e425486a9091172643e45d192ff27fe479c6ef944b175e2ec48e8875324fa52828f7c827151a43cc9318a75219647bc84a8ce51dce3ad40fa81ef067a09f48d494bb16d62d0c9fe9193169649a46c992ff27fe512c8c450fb904228947f490fb168645bc5a58f8f212a43548d58a8d26fa49a45c990f917464bfc9ff905b23cd3d2e23c900f105d416e82d8dde9e9b3e8c3b1941ca36f20ac23c87e109e246dc1f291611b36517c9468dcb229a47dc7a68f4b1b725162988c82f0ed220b41b58233293a20ac23c8269262204dc945549d9052527488d93dd10560cfc67b511b904a4e5491e949d22360d6c415511b905e4e54414949d223634047398769105a2ffc413808b040e4e7c22d8ab70f6e2d5c5c789a1214e4eeca3b824310424dd496b85d11d1a47fc7598b4329561dd43ce8cc727c64dac76f8d09105620a4417845b185a52746b68cb51e0d39ce55b949d0ed239cc1ad882a9ce720ac4178e73105252744d090a7272a446c680863b198a4dd4a3090b510422d0c72b85d10d6620b45ff87b7185a2d5c5c782b7017a4f3475987750f3a4dac53a91bd2956331c9f18edf178247e465a93c1224e45547ed4cc5a8ee0d6c41554779056116c414808b27763a8c41683f704661edc19f82b7017a3acc264870528ee09ac8c7918d198a406c6c18fb29ce73f54739949d10560d6c414882f105a0fdc119949d056e4f3486987751e11434e68089a1214e29d4869938315163984a5590b7278e2e3c88d89a1214e29d486993832956331c76f882d17fe30b45ab8b4327c63c1a739c9a1214e4e549ba946127ae52ac6808fd515163984416882f1d8a2ffc6168c0f14ea29fc95d8bc11ce53406a4e8829221220aa684c82701f234246808ffaa237407c41454cd905a0fdc786549da93a4e5491e8824a93b20ac4148ab71342429ca4e914928c226d491391711f9252ac5c7939514723a0ca6690f324c63c4c4178ee3173e42d485b8cc71dbe431c3b4882d1d8a2ffc607911b181e20bc3b4882d1d8a2ffc4148ee3173e2e3c4d090a7293a4524a3089b5244e45c47e490b5156e52ac85b9343198e3b7c863939514723a0ca6690f324c63c4c93390d5151a209c15b88251782488497f80bf018229d49ff8feb1ec6479c4108a25298e4ee288dcc2d242a2f0473954cd8ed220947ea93950d9220a47718b9f171e2684853949d229251844da922722e23f2485a8ab7295642dc9a18cc71dbe431c417882d1d8a2ffc51c8e83181e53343db94bd0d9220a415b833f099209a488d8ebb09fe13e47908799227953366168bc1299a335490a919324c64f0c7d587b714723fa42e8908f1d8e506c2fa8a249f573eac4104cd5905e1da44168ec5104a)) (q (ReplayFast.packedGroup 6 0x45c4a4e86b30ba21edc3b987e109e2355c84050bb998e289c84d94c527462f049498b8d24c6432c85d90951726435470890db1d82512484f8c2527fe4bfc8c98baf176247449fc874f299d4a4e15b9213252648bc8c782db25453576a18934e9bc34e548b88769104a2adc8ed8a8d105e20b47628bff185a303c4d090a7136a489c9ac8bc11d1a47fca558de1144e333498f8a751aba52cc9ca8de1144e26844da91db151a20bc8b88769104a29d46ae8ab7214e489c9ac8e8d295647fc666931f178220b44138ec517fe30b46078fd71f9a407c51c8b8d1af63b7c5a68f7f21ee523c5a18f8ca9672d5c9d1916f168642a26f0d395099245c43db949d0ed2209483f877323b6209c3f084f1105a20bc2e886b31aae3784840d0810c8e50f2840c3f722d24d2c94487711c2a1e742fc8f611b9e3d5c84093b51d4a508c2a5918d23ee372c2a99257006a36cca5982829bc3476c4d090a7156e26d4913935923fe3a34a55939522e22d0c98e949d178220bc3b4882d104e2a34762882517fe30b45cf8c0f1f9a407c51c8de1171a3a0c76f90f31f1e2d2c8f090951efe43dc86a90db1d82512484f8c2527fe4bfc8c98baf17624fe43a793cf294e29d47b1507fa93a45c45e0932d105e1da441691db104e339455b845b151a3b144128bff185a303c4d090a720fe0d6c7f0808b211249ec9498a39229229d468f847108e62d5c8ea91ff1dae52ac6639073144e426c78d9483274645bc5a190a8a0ff4e548b8949d17822adc8ed8a8d104e20bc3b4882d1d8a20945ff8c2d181e268485389b5244e4d6474691ff295641cc5138ccd263e29d486c8b4316963dfc8c390f721522d5c83f8fcd291e28e46bd8f8ca1532d2c85450738e3650f28edc825272a48f49ca917123b602f41ad8769104a18ec417882d1a5252743f084f10f6e41cc9ee9089210e51fc8ce82c925824d4473a908d01d23d54a528f83245e1a4c335866f006a477c8cc916d250139d655b89a1214e4e54a4e91710ed220b4412882f1a52476c839863b0fc202f49ee9089233a4d445138e5928c251fc16492c114ea46f4a558a7f215e0d6c8438b8d237e2f047ea83f709e23b145ff8c2d173e303c73a8a8b25764c7c76f9215105a34a4a3f82c9258202f41ad90872112209431d83f70fc213c4122825f2862477c770913b23f636dca4a8f9f1e1148565ab926322de432c96a921527fa464c8e893f924fa520c84d8a3928b643fc8c05351817a0d6c9ee9087211218ec3f084f10d6617443db935126964afc335866f1d8e17b49da861923be13049735073a72a45c43db91db156e1da4412863b105e20b4694949d0fc213c45ff8c2d1342429c8398a271cb2518453a90af14fe46f4a5590f50fae46fc969908d01d203bc95f8f5526321a4c33b866b0cde19cc94892bb263e3f9c15b82c91c464b047e98dcd006a132470a92811fba3da4317853123313f9e5e080bd06b620bc6948ec5173e303c7f393a3218e51fc84a90d521b63b04a24909f184a4ffc97f919324c62e34909922f1d1239a2969d49d0ed220943f0863b21ea1f5c55b89a1214e41cc5138e5928c229d48de94ab14fe42bc7ea939522e220b44178d291d8a2ffc6168b9f181e4b4c51c909b1782522c15b82c9171a4d145ab8cc71dbe39d454592bb24c642ec5c98e1127fa520c9718ec32346460491b8d0ea9174b4c4178769105a0fdc8b8948b293a43d48ed835b272a51fc23884730ee61dc43db914b1d6e39147908f0526fd39d633b8e6522a24c648d05345971a2f043b48825105e45c455b89a1214e289c72c9461237a52ac53f90af23b63f544168ec517fe30b45cf8c0f1fae50c48c68a8b25764c7c76f8b4316963e3c8f08f7f21ee4254a4790d51f1a436c9fe8ec1290651249718ec3213e46049a24f099e1249866e492611baa39d2969d49d0ed220943f0882f22e218ec87a91bf156e26848539073144e3964a308a75237a52ac53f90af272a476c41683f709e23b145ff8c2d173e303ca15811d28b643fc9698d6d23022e345e08e970592463466392bb1dbe3c0a74bc7e10c7646fc3b98771156e26848538a271cb2518453a91bd295642bc616947f272611c4239914b1d6e2d5c6638e451e423a5a87ad1710ee61dc455b89a1214e41cc5138e5928c229d48de94ab14fe42bc9ca87b723b602f41ad8769104a18ec417882d1a5252743f084f11d8a2ffc6168b9f181e4cb438d908924762f047228f2108e211cc6e684c721ea2d5c6638e97250a423407480ef257e3d546e293190d26021c94890711d122e3476f90c7212a435486d8ec12892427c61293ff25fe464c93192bb0cda19c499b5285905e4e54a4e9171185a1da44168bff104a476c839932d0ee648ec3b8871b1c8a3c8405e908908e211cc3db879d21ea2d5c4d08a271cb2429ca308ab714ea42bc8de94ab198e3a5c1ad83f729163c12744c47308e23a2416d803b250a4a8c0e990089e0b1b24a0d8f61265e3c140c9818b031e3a447be8dc89d2f37345e087730ee22adc4d090a7144e3964a308a75237a52ac53f80bd06b618ec1fb8d290fc213c47628b9f023a516c74b835b07ee484c9e692d3211a03a495f922f263244747344e97971a3b7c74b808320e23d8418a831d265e4f7a74bd3c725a6423407492bf1eaa371498c86931d2e4a440cc92bb1686) (ReplayFast.packedGroup 6 0x49c490993b504ca09ac8c78e65292e4b649a684c91e3e469c74f8f45281a04f409d924ea427484c4144f2d817a3cb4a188fff195d49c61fb833f04be3cb49388d7d259244627b3c825199e4e5288cd1191cc94d361fb8233067e360c9a68d551ece48ba67cc82f0ed220b4866882319f244ac4128ccf272944ae410942b1c613aae6948eaa99f341443b48825105a43344149395105e1fe431d8cf922561dd47438821104a333c9ca4e87904620a44168233067e0fdc743942b1f0239bc7c44cf990461da4416882f20a2433441493950e421dd470a8dcd19f24e54667882499f320841fb8e871e1a33e4964918ca0a32adc4d090a720a24524a3093d729561da44128e1b14724e5441387f90c7637bc7ea8a8b105e20b47628bff219a2e3c4148c0f17821dc43b98eb125e644ac3ee87db2212407c414510996ae331c76f9109185a426c6168b570eea2d0c9f1901d2499426e4108a27213629d453f92bb24c652c45c98e1127fa520c5268a4f1fc61b24282875d1bce3d84901911ea03b209c31d8829105a08cc7628bff171e0fdc786901d14ea0f2c53f90271de6435a758c0bd10524cb46578eb0a0a34e5441387f90ed2209431d8def20a220a44168233105e3b145ff90cd017a0cfc5c78ab7181e2684853947d185a2f043ba877320b24e546678824a0b3208451383f72856396453a94611c364f5c53f94ab25764c7c76f905916ae498ca588b931d6244ac9d68e6f27564f04a478b5f16862d2a758c7b70e423ac479084c7212d416641683f70466097c1af90591cce43c26f7cab71342429c4118a3b1bde51849eb94ab0ed2209470d882d105e51f46169395219a08344138fd5151620a47628bff017a2e3c6078a7514fe4aec98f8edf0eea3d944128ccf27293d964108a2707ee3a1c08e942b1e1a3d946fb93fd169a39545e09229172649a41af8dfd21e140d625e9034a19b20948668a8d104e4e5491389b5134243cc9f48829105e11e485c8ccf272942e64108769105a339485c53e9985a1da44168bff199e208451393e914ea47645c78ab7134226d49139359214e3a34a5591ff199a4c7c76f8a8d104e20a44178bc1203e2d5c9319143172638446bd8a391f0238c48c29256a1e72adc4d089b5244e4d6485390cd1d1a52ac8ff93951d9a2e3c414882f104628ec741906b21e6208c23c9322a1e743cc4108a271cfe411c5a68a75263e3dfc8c38e551b8638c46e68e149b8720a45468a3b185a20bc9ca9227136a2e3c55b8c0f134220b45fe8bc1203e49a45c98dc329624a648764e319a52209c1028e30a1e7333c9ca50cd9342429c4da922726b251849ca8d8f14763a0c8358fc9216a2adca5590b710462e3c4178769105a2ffca3e8c2d198e3b7c8668ccf272943364108e7f208e2d349318b8f10522f0480f90cd22854e569ca8825247a20ac46f90f3151a4e544d0909926ea20bc3b4882d104a52744109171288229d453f8a951a522adc8539461216a2d0c72b8e8d29564c74413820701164e7c22d80bd06b63b145ff8c2d173e303c5e09293171a3b7c69186b309e236247ae4d239a4651ac5a591e11f1e3dfc87b90a928222d5c9fe824504be4d3c9b9804f271253549fa8e9d1df60334948829d1a62464c2008d4d26bd43ce84c882123565272a20d09911be2adc4d090a7272a4dd4a3090b5104245c45a18e57136a489c51293e928823f24a55931d293a2f047f4882f0ed220b4762882517fe30b460791ab104e2a348798b4b1efe461c87b8f8f212a435486d8ec12892427c61293ff25fe50449be8a391f9a29d46ac5099a13220bc3b4882d23b6209c8b88de11012339455b93dd08b62a34694949d104a1f842788ec517fe30b45cf8c0f1342429c1ad8fe1011642246f193f1040e421c51c914914ea049413594391f0a44145c691d523fe29fc7708da322a252ac54a8efd1dfe331c87292911dbe4f0c8639263225d42669ca9171105e1da441691db104e37844048ce5156e2f049ee8a8d1a52527441287e109e23b145ff8c2d181e268485389b5244e4d6474691ff14ea52ac85d8a27199a426498f8f8b22e237844048ab723b6268485389b5244e4d6474694ab23fe1da44129395293a209c9ee882f105a339485d8a27199a4c7c5468a75213252248b88de110122adc8ed89a1214e26d491393591d1a52ac9ca882f104e4f743b48825105a34a46728a7523fe2f0454683f7293a1f842788ec517fe30b4607932d0fa23574996882f19ca116c1fb8d29048a097c1ab939305f60224960918d195200d49008ca71bda0a6c6cb8dc89abb3e8c5ab8cc706a60d646ae8a27199a42649d1916f25aa35ec9fe8a391df604741028f811ca6197c773947503ea373401a9355271e48eaa44cbc10fc213c47628bff185a303c12f8fcd203e477c51c8b8d1b6e35ec76f8b4d16863dfca448e551a593e2e5ab93a322de4b546bd8a39023a3e04a3a8f8b272d42ee3db87e109e21744359930121763e1432391631e423abc99e50bba6964a2476385f9276a477c7524d5d9aae4c0491d4de1a72a209491e882f0ed220b48ed882719ca2adc22d8a8d1d8a20945ff9171185a52749ca8b9f181e26848538de11fc2022c1038a39229229d49cf91d523fe29fca558a951aba2d5c85d882f23b6209c6f0820701164e7c6ae8769104a20b49ca84c920fe)))) (q (q (q (ReplayFast.packedGroup 6 0x44cc717547ba12642868948ba321664bfc9ff90cb2142397ca3d8c2321d2471aa6cc82f105a34a489182c708a6209491e847706da0474a6c92f128a23e8c3b1835906a6477c9da826b22a652fc75190c307863c028efd12308ee0b1c417882d1a524bc47d1835306b20fdc414882509e20db43e9929723be0d0c8fd93b122f64bdc8c5842b1a7d398e8918769104a11dc41484f10fc220bc416836d0fa6208c731825f1f823e7489888211c561acc7e28ea51052448c41787412676443c94b4ea5a072372c29184b71d4a342c169843105a249546994fc59046398c3b48825224620bc416836d1f821fe428284110c763f1479b5131a24620bc3b4882d06da3f0441284772262097c41484f10c761f4c84e915f023a0fdca6c91211cfa342ca28905d23f638348348d3f03ea3a948c593fb07860f1489a4d2ba2ee372c2d1868ea0731acc71590389ab74284a3d8e5ea26733d48998d5aa263083c228835d2261336e89185231056097c76e515ba7f6456a7e0c2c7105e10441ab824508a63f0466d841104be37749c98d2aa8f32d0ca3c9128a18f3c4c97f5035896e40d2a2bc8250c86515a7f2c40d04123f92772cc271dc9432e6128ee49eff2d347bf547b985a51ea86dcc2d21b5428661690a0a87f50fc8654edf9dbe432aa56d4ad218d3f26a1f90c6a19350fc8645487a90e3f2294bd29710555196a32882aa15b20ac1a290aca947528c41551d7a6b2475a655ccab1961525e0cb9496a9371d7ca4d4e639cc620ac412882322461f4ca6188290fc2448c3e98f87105611dc3ae863b0ed63e5c97591eb023a3ca48cb940aa98720b4a6188290fc23b3431d86ab232a3934a178ebea987530c97c8820a9873b346ab8e14a5f320bc69482c708a60db423b811d29b24bc4a288fa306b20d4c17b8f0122f607d421c92f8a32f465ca618d6b27a9398e4159123105e11dc3b4882d1a52398ca1080c104d6389a731cb571342429c7c389b5244e4d64a308a3b1cc641ac7e4882510463dd455b94ab1faa448c4178769105a29d477893c322de42d470c93a31a520db47628bff058e11dc5cf863b185a303c4148b8d0fc2498c5e090cb212a435473f86b31f8648147f9945316864f4c5a592f116be3e8ca4790f917264bfc5d193ff1dd2377c5d7938b1f9539fe607882f1d8a26848538f87136a489c9ac94611476398c8358fc9156e52ac85a8e191de24f0c9d192632196425486a912308ee208c5ab8821144e39fc8e9811d29b2384487e8b93151643ac8d74ef1a6b228ec731906b1de2208a70cd0b7198d42bea5590af198d3bc67788e192439427684e86ab0ee24cd272cca751342289c72c8a7f10424b84412542f90522094278942f26714cae9959428a423049c9084ee99dd220ba7c3d103224551a6a3493cf1e3e08ec7c352eb904213c43b592eb26c14fce5268a4f27e63d1a891c825224648f49ca8ecd0ee638543b88dcd1ed620ac41793950ed220b44118ecd1c2a37348628e309ed73dac41050c5a24643149ca4e2b8c761a4c71553d589e2148c28f8f6127aa394c6fd547584ca09aca3a512391be448a667cecd1e42333a94bcd29252d3a86415825f067a3a82891c82b224620928e7c7e10c76473a667d4270dca4aa2891d3952246333c4105123a72a3b348914f2b9e5640ea891d123272a3d9c38a87e11f9a50ac3db8e151aaa37343b88e450ee63c84278876925ea209c7468775105a0fdc4178f61284e4cbc751845b06b6022c8c68eeb05921cc4972830720764cec6739043a29a410a891d3951d9a1da44178775299a3d9c9ca92f5104e3f34a1587730ee220b47908e151c8a1edc6aa8dcd04660cfc1fb8f61284e4cbc751828122463d1496c8e64a4af09ac92b542ba72a3d9c74692f5105e1da4416882328563aaa746cfcd16ae1da441683f71ece4e5497a8a8d104e1dcc4178ec517fe3f4455b8c0f1342429c4da92271d9a1d749ac8f2117823a348ff94ab198e37c43db84c922a64fac75186e10dca3d847228dc7255234bc9978e431b9a289c5a1930f199a4f8c5a58d6527464e848e1877524521f8438a847904d2049c93a928b229a40bc7e385370e5e15c2914cc2d24522e4c5c6833f0466448c1408e6525b24aaa6f8cab71342429c7b3939525ea489c4da935923fe3f3474694ab198e2f045ab8a8d105e1da44168ec517fe3f4460788231476474ca3e8e8314ea37c461693a322de333c5138e7f169a49a48e19229172a2d0c8374fcd905e4e547e687691ece4bd438a87e1105a13c44138f2d2862081c12f808b1a52463416491cb273e4ceca544fcd956e26848538f67272a4bd491389b526b247fc74694ab1f9a2d0c98e87150ee61dc47b08ecd1c8a38545e08769105a20bc9058c2d04be3f5c1fb8a8d1d8a2ffc3f08fd11e4250f49978e43144e37b46668b4b1efe52b49d78fd7156e26848539227136a4d648ff8e8d29562d0c98e94ad144e1da4416882f241630b412f8a8d104e3b145ff93951ece3f4460782050202104408e8ce114ea4fbca6b90d919724ff49388f8d171a45929d7ca39275e489c9ca8c0f13422e348b28f8d26fa4f947874fcd9ece4e5497a8769105a209c7e68822a5d7208435992ea9ecf3d9c41552a99d9a4aa27b3c7750ed220b47b3882107ee20a44178cf90f6e43348288207046602f419f93951e1a) (ReplayFast.packedGroup 6 0x1f4c41792a11dda0de4908945f229a1f842788f1904d2398c4138eb519ca1da441652a1a542398c4139123105e20ac96f876910594a86412882b10521f843b4882d17fe2e349508b9f1cc626847c39227136a4d648538f7522aa177455b91ff28c2491ca5585d1144e2084666931f224611dc413819b105e0db41638e070bc25174740843919ca458c10492d126e228e45468a7521b235ec7bf8dbf1dbe34fc7418ec5105213c44668455181e13247978bc11f4642541ab90d516ae47b4a398ba321664bfc9ff90cb1ab6308c8e38ddf252252bc9725155a246455423b882aa2ab20948918e63104e3dd47c3819b25422e7c4d090a7244e26d49ac9461248e2a34607882f247a2adca5591ff09921edc41582c70ed220b45ff8ec506da3a0469492df14ea45544148b8d22e613c43e98bc11fca20845128fe90d66394483e8b43263e4784a318edf212a43549cd876306ae2d5c6ac92ff27fe432c6ad8c23238e1f548f88e011fe6453c410852325e2508c8b4514fa29e47dc7ac8ec719ea454c9b585eb1b6a3a8c7cf933d1df24c5c0f08dc919c637529cdcfe5104220bc8918e63104e20944158769105a4b7c4148d2903363a041b682c71f46148c978939b04be4a74a02928d07120e2c9db91f722b54e6e7c388251fca208441791231cc6209c7ba92a110561da441692df10520b1c7d18523284634a49788c0f1d8a2ffc5e08b8d173e268491389b526b2429c91e8ab723fe518492394ab151a29d48b98a251ca23fa483e931f1686478476f909521aa518c0cd8e8122aa2d5c6ac92ff27fe432c6ad8c23238e1f548b44dd59baa4e6a8a7d14f25cd45a653a8e63151a3e1c51290d910421acc2789123105e45a47f98f1127a6377c51c94c717453f9641791231cc6209c7ba8825254220ac3b4882d25be20a43e984f103363a048aa843906da0b1c3db84c9247a11546728fe51d0642ec7d191630ec60d641a9820503fe3c2c8bd8df9202247149479153229a3c647ac4ecd9baa4602950c8251eea4a8476687711c894a86415912308ee4a8441791231f0e398c4138f75104a20ac3b4882d25be20a40cd87150fc213c43db875d099248f4766949b1aca525c7f28d951eea20944178e63104e1da441694971d9a1edc3ae84c9224620ac05f80c125e248bc73e907b26b61be470a4d959d06458c102933d25fa44f49da86f70df23c849b78d9525124c6435c86b11d163ebc68590369fcb20bca4b83f706da11547f291211d06458c750820503fe4bf46fc91c907860f148bd90c326554a8641088251d9a355c70a51ed9686478a741cd6b0d8a458a6b2cd651abd508e35994229eeb20bc8918e63104e208c4158769105a20941b68f75224620ac23b8e829eeb3dd41638d290336081423b92df23da4a84690882922aa495475e9083249e4234410931926f650f2a63ce63151a209c7c39227136a26844108a25298e51e2741c8231cc63e1c91389b5134228ec7418769104a475c8b386ab105a32ac29088291056515c5a18827040a448c3e9864322a233446bb91f726da2d5c9f190a726b2518492390b5216e4c747668fd1171a20bc7628bff1782040422a8c0f033650947fc90cf25961a748c19453212a36fc86a919325fe4ffc8658d5b1846471c6ef8ba328e6478ca1e8821144e474c724536da24620bc1b68e63104e208c08084550822097c9b6819b1f6a3634a695167904620bc8918e63104e11543b4882d06da04048b3882b033608147fc921f104a3b34a1e521f9042458c90f811d280e0fdc66c80c11a2207d47df94751f7639f4889840f1a824b3a655d123105e20ac73192df104d4b2e96582f91f45398e4158775105e448c22984771cc60b0419f8cab0ed220b4a238ca904d64a5a731c82b0ed22094891882f105a398ca3e88231f0e1b241348eed105213c43f0914b0fa60b1c807877109921edc8b08e45297a346c9468d9b1b8e3c848fb9471096234baa3ec82d28fa20ba731cf871052209473193931f3a1fe42828d8f04be1b24891847709e21f8431d87d3058e336c1ab9245251a34ac3a0933aa727363c12f91230ed2209423b882909e21f8431d882f105a0db43e98453058e336c1ab8d292726377476e928d01824bc48fb933b1c1a47ec6db831b0ea640e441083f728ca503c07492609b1f1da44128f871cc648f455b86c9224611dc41487e10c7620bc416836d1d8a2ffc8a58b8d1342429c91389b526b251846078b571b1e13243db8b9f1782114c1638d2914ea46f485794ab2356208451394d91ca228e4a5e8e5916863c8493191e31dbe425486a8ecf04d652fc21a84391faa148c7d1876306b20d4c8a98dab27e651ea7eacc0f105e1da44168ec51f0e20a45e08bff1cc6363c5cf8b8d1342489c4da9359214e5184412912314ea46f491e8ab7215e52ac8d58a271ca239649318edf212a43545ab863b104253645a191e322961edca5e8f2114720b1c364847709e21f847ea87d3247e428484993fd234643648998a8b19ca3e8a767cc0f105e1da44168ec51f0e20a45e08bff1cc6363c5cf8b8d1342489c4da9359214e5184412912314ea46f491e8ab7215e52ac8d58a271ca239649318edf212a43545ab863b104253645a191e322961edca5e8f2114720b1c264847709e21f843e98ecf2142424c8e091a31b3a36d476886c928e2)) (q (ReplayFast.packedGroup 6 0x1e7c30d8827267a116ca13949b28361d742648ef5296a1afc398873b0e7a1b943818da71b4a338c2d090311f523e6c6bf8dbb1da53c8e0f08f2327523852906c82b0166483265dcbff16ae2adca558a75198e4f8c65d918325dd42ae71c8821144a49ac8268a3923aa2a3441190ad271242ac2e88fe9105620a45c78fa71dc64f844da87b721be4e1469b8ab714ea42dc66393872906498c9fe8e6d1a2e50cc41588291f4e2d5c77182b706822e3c8568dd916863c5481493c71b2643b49328df31ac620ac1348cee9ac71da476250ada15a20ac0598e3e9f4f0d5c0598fa6a9af535c6b19468a5871dd49614f31a76a3cc2856c76f215a20bc4108cf310560b1c3b4882d06da1f4c8dc50ad99e642b44178e3910461edc41085d1105602cc413819b27320b1c7b692df10521f84a0191031d263e8c85887631daa13248468f492279500e41582c728054b7e41792df105533ce4108cf328ce4214410946710560d146798cf7105638e441187b70ba202cc15b8f6d1d8e18ec36484c92616506c89e8d870bde17ac6c59052a10b20a43f0882b1c72208c1a2863b0f6e174405986c909924214a0d913f1d6a4ed476387a30bde17ac7ef9067227a1a5c7775467905602cc9064f319e623ad2679c821105e42b44138e3910464c9c67993b5105609ac132918f0f6e17443b4882d1d8e4daca33882b068a38e441187b70ba202cc15b90e31f4e3c546a9913b0ec633d4a40925d01ce13249b2913d1ef2375aa33cb8d10522ffc5e0914516862894935904d147247545468fe9016645fc9b28ab728ce45dc93694ab254a26d453a8f11198e39b486f9313212a4e046a84dd79bae47a2679c82b068a02cc75a4cef905602cc1a08eb49aa34bfc762cc0f105e20b45ff8ec51aa142b641090ad19de20ac16387750fa646e641580b31eda18ec71c88230d9245fc8dc50ad99de20bc71c8823104220ac059882703360b1c7b6877522fe1da48ab882d1a5246ec7d190ad0ec60d641a98cf3238a454a96fd2df0ed220b2677c82f1c72208c41580b3104217443db9327068a33bc9e58769105a3b145ff8b9f0c764de48a28b43181e2d5c51c8a2524d64134a0c86c90992506c89f908517823ad49da8ec722fe1e8c2f585ef156e4e0c415834501663ad413593b51c72208c2e886c925fa1324417882d1a5218ec3db91b11fb619c48ab8d1910521f848ce8669265a13bc6a48fa2a7074e0ca558cc727c6435471c882309921b243db882b01664c2c7c9903d227943564148b8d1e22460c84a90d521b6397ca2490cb27fe4bfc8c98dbf29a2514c75c916aa79738e441185d10f6e20ac05992f510520adc7b6875d1d8e1e7c3d1882b01664bd441482b71eda18ec71c88230f6e52f436484c929364f2c89e8cc31ebe4f847dc4cef904238e44119327228a20ac1a28c0f105e2894935904d016628e441391d519de20ac05988211c72208c2e887b7068a1da441688271d6a4ed48c7942722fe496c8ab873b0e72421c41487e1233a19146674cef973e1da44168bff1d8a2f0475a918f04d645fc8ab8ab72956331c68c8cef136a022c103939f294533be5c6882116862d5c512926b209a28e48ea94ab27c62a3441390df270e4d4c8cf8edf25fe499c6a8d3ff1aa1346671c88230f6e20b42e8882b068a02cc75a93b524b6421c9859152a10f20ac1a280b31d6a20bc4168d291e2a0adc84390e31aa60d641a98d1919e633bc8e2843f2065520601c82b50501451e32188092642451a81ec4c90d9218ec34a8d911b1613e48b5903d0fea5202701cdb31b953d266c58d871e91340e41780f91a06380c6839004a0db4744836918099974234a0a4f1ba7c62e345cf8a39104649f478d8ccb1ac335848f18edf1d4e359a7dbcb9f10522e3c7718a7523063edc84a9263218f431c94f527d973e4754a5593e31b7e3b7c93e8d67a12a4bfc94f527d973e464c85991d127f22e8c93e8d66a53f20bc6078ec5253d361641186c91b0a168c7548e991fb93f6e41186c90cfe3aa27ccc0891f3152063f88f5ea3770d441f9846d23753876411861f1c394e1e54688271472208451290ef21be4e1a753cb9f171a20a48c990b31d4e5202a5ac8230c36366c67194b4a33f2e348f091e3171a20a48c990b3233e3c42712c8230d9238927bbc8230ba21ec47bb50ef9b3e28e44118821144a3fa486f90eea2ef49ac76c8a7522e548ce31d8d6124664f048bb8fdb24ee4f247d24cbb944a49ac41092631b7e4f0c65d9233239a45ca989cb57270e478c98950c1a1824c7465d9233248234da989cd1728e632ec9199312a54b52ac95254939a2e51cca4993fca54b498c952920ea15750648554fb79f6e41f29b1d36327794efe9df8ff89f933f24a5691e3258a4b1c8d493c29deb3bd44115303905609ac9814d359a6a44a26b3cd6728e54326864938d287d398e3b78e62a53f4ffc94f900c9a2f2d5c68b500da1b6432c8064d3b9a7646b486d8e5f2892432c7728ec5181a471a7bbcf7711623882731c82b1cc6209c891882f24224b7c3b4882ca423209441592111042355c950882f1052439c3b4882d1a521dc498093d8a1cf4a848918e63105e0de4413845503360b1c87382690fc213c43e98eed2516453478c8769105a4a5c1c980ff26914a2e945876910594f669ec924aa42320ac41288292246) (ReplayFast.packedGroup 6 0x18ec36494bd1fb63aa482f919d0ce21c6c7908ec70bde17ac7b854199c7228e4512926b104620847f48ed92832437ca43882b199e357c9ee847908ee1da44168bff16ae45145a190c1178249f44108bc11c72208c7719147156d3b8e6678ee31056357c23b882116862d5c71c8a39144a437c93588231fd23b64a0c94871a6e4f8c54690ef228a43049ee84790ed22ffc4168b9f08e611c47e49095253e4bfc53a8d58a4fb49f491e8ab6a4fb2e3454690ef1472289486f926b104620847f48ed92832521c69b8b9f16864e1c93e94431ac1333e415882f28fe333ca468d291abe4f7423b91cf104e116c12f83452082081c045939f1d2a388ca545041999e20bca3f8d5f27ba20ac23b91cf104e523483b825f06ae02cc1a2904105d2535c5e08479104238e441191f5171a2d0c8a28a39144a49ac7f48ed923aa451c55b94ab263a3f444da938723c239b486f8a8d0ed22ffc84a929f25fe4e0469a93fd14ea520a74ac827040e0d5c12f834501663a54027923503a6513c14f8ffd1e9d47d641791f5274a39ac8f4548d8ed220b2667ce39104620843b98ccea8ff38e441184c90f6e20a441582b728fe00f40f98345105e357c23c80b3291a1b243b4882d1e4e08cca0691011d5e481c03a8ec901925334675548d905220aca3f882f104e438c92b948ca99b1dd4a664eaf90461744757905ea91b1da44165257a4ae463278acf151c72208c01e935d291a1dc43b992a8a8ff38e4411947f247a2adaa3fd47f209a407c414504d90523b8c5cf8b8f168620ac6af8477228a38e451c8821144a49ac82694191c7e29d48de94ab263a460c15b8f15068a40a441185d11fd211e49ee80b316ae1edc9f1876917fe431c5e08fb7212a437c94f89b525fe3acc3598f130eea3b1c6df936b2465431e3b48bff147250648de8b8f10522d0c4138a8d22e62f0495290c6a74b20bc22d92c2a18f4254863547f905651fc41480b3274951fe4108e3910461dcc6674e3f8ed220b26afcd5f105602cc71f5413868a00f412f94129bff29d46ff4d5f9056357c163947f1c724c0c41388231eee20ac0598f6d0f6e52f4a0e87631f45507641185dd0f6e5072981cd5f105638e47bb80b31eda208c2ee87b7068a4c0ca3f8fa3286e1d8c6e8941da83a454c6d693569eef20ac0598d5f1eee07cc9b18e39104648b42f0927ea45b38e491688230992209c364863b1abe1edc41580b31eda1f2c8b5913d0ec63e8a9b1c43126c548b641580b31abe3ddc0cd922d267e50da6afcd5f1b6238e492f88229b63357c31d8e3910461edc7bb81f3105602cc01e8db110521f842788dab1f2617442f085df0bb64a04a0a93b3247642348ce8f55257e1a4c337916d0a7e46627c9ce3910461edc6af8db11f2636ac993882b1eee0d14059882909e21f84798863b1d8e3ad4986826b1c464d2c9844dab8ed220b27c9cf7703e620ac01e80b31b6220a427887e11abe18ec71c88230f6e1b24a5e8f9307ee36ac2e885e10bbe3b9c9408ff1247642348ce8f55257e1a4c3378edb0a7e36da7c9c769105936ae6af8e3910461b2499384c90f6e52f47bb882b068a02cc41487e11e623b1ca0d85f526123ad41358e231f461d8c8a98dab227936c66d88f93261536c63b4882ca6173ddc01e83f710560d1411980b31e62357c31d8e3910461edc0f984c92616454c3818db11b0635d42e885e122b25004a0a8cff1b0a335c8468533251248e26bac82309921b243db8d751e7d357e6af8827105602cc1a2918f1d69507641186c52839357e6af93f1105602cc71c882322b2209c3db8f771d0652146fc917f040e3e6c3b7882ea2ff20ac1a280b31e6238e441187b71d6a45fc13593212612388c7a653f19c723ddc415882727e226d46cf8ab71ba647fc51c91d52956331c41187b7016645640f981e7267a360479892511d8e17d451390df1ad613246cd922d267e388c5cf8d5f151a2d5c5a1904f27c6391c8718eeb171a29d4707935322e63b7ca6291e3233e408c402880717823e8c98d92ff0ec6466c6f99153227a35d46d88d871b224a9ca498ba31bbe34ec5ff8e130eee47943e88fa0a047208c3db90230ede2ffc9338ec517824bfa6c0ce39104648f441580b31abe209c7bb9251267e4fc471c882b01663ddc41191590f6e13247418d9b1b020fdc01e834528361d746b9922d10461edc26491591d06366c7374d7390521f8438a84f1233a35cc7958fc7276a45348d382811ef23b1c077946c9ae739ec3998d729abf1da44164e6f90463a0c3ae84c90f6e39bc7b68d5f2279360641187b70c8a191c6c08f2125593dde7bb8821215a38e441185d11c493dde71c8821215a3ddc41788272156066c71c8823104242b430d85d1105602cc1638f950f6e3cc499e8fbd1fee20b41b691bb270a3a4c7d180ff0ec60d641a9917f22a6455c8e25385905602cc1a28eb4a15720ac0598e3f10560d144138821215a38e441185d101663ad48c790ab10461edc9c250aba2ae20bc855920d104e20ac1a280b31d6a463c71c88231042174485687b71e462e7c5e08f311d8e1e8c3cf87690c364cf48a28b43144a49ac8268a3923aa2a349c492af2836346436686bf171a3cf465d4f23905602cc71c882310421744856861b104e1edc99e8fbd1e621f842c6937b1e4638e441188210ba241243db8ec70f46))) (q (q (ReplayFast.packedGroup 5 0x45d641185df1c29481ea3f92070e361dcc8ba5207905620bc8d588272696438c1fb904f26ba07cca3f87e10ee645d46e78647240e3994a4f91a11c5a423485151759056357c23b8e3910464f7423c947f0ed22ffc8ba882f2356209c9a590e3292e413c22d935d144e1edc5a18a391c2a3c846e6918d2362388c6ff808914ea2f04a42882710461edc91293671bf23a8c8be9152a90b26d4a428a8d16ae28e44118d9f21be47548b990af2956531478d8ec327c545d6a3f882b0e2a1dcc41791ab104e4d2c87183f71c72208c264845b26ba1edc01e81f30fc20d140598775220e373c164819922ea4fac70a8f2128763a8c3988d0320863f1a9a5c7691059441e415904f1cca3734883535da35607cca3f882f1056357c23c80b31c72208c264935d2696190c3228f84a69738e44118d5f105611e43db85d109e21f843b9871b1e424d2c763535d905e51fc8d58e391046132441588271abe4f7423c87b70ed220b487185d126ba07cc059803d09e21f843b991471f0a1dc478a89b50d66355ca1e8f610f3a41d484593b50ac2158c7958e1d1e5e380a78ad47f1abe20ac71c93dd08f211dc41791ab1046451c55b88271e2a2f045cf8769105a438c5c68bff151a2d5c8a28b431472367c8ea94ab263a3b7c71c8823228e2adc51c8d9f23aa2a3441392a514ea45ca76fcedf212a4a7c97f919321662ebc5d891d127f22e8c3a9874f279e4f04a3991e3278629d48b950e3a1c6495a78ace39104613246af93dd105611dc9ae81f3016600f427887e108f21c5478a8773228e3e143eb873b0e6a509c9da8f2a9f0b208c3db8769105a17444138f850c8e498c7908dcd1d8e3abc8c685f51ad63e6467181eaa3572084a3f91ab199e20bc8a5882b04be2e7c71c8a39144a49ac41188211fd23b646af8477228a0d145a1847927ba209c8ea8e4b20ee47d45c68bc1228e2adca55931d270e209c22d82451d2a49e29c3c9b5270e478476f8d67105e116c961906c9acf1da48c98bff1acd452e410947f229651fc4108e391fb650644da8d292602355a694c82b1abe38e44118821105e51fc7ed93dd08f21edc3b4882d1a5250644da820701164e7c917835b08b613242e887e1068a1dc43ce8773276a1be4790928d24764dbc2748e23246a3bfc35990751e663d5c70f85631b963de46d987011b5e40ea8a5c827229650f2a42cab7290a37e47924d57904617446ab926309921edc91d878b287a41d47ab85610ac644f2931c6471c294f8e5ab93e3171a2e7c8f192632192425494f92ff23263b347534eff9dfe47c2917d0e3245e3fb27edce39104613246af882b08f211dc3db85d10fc2) (ReplayFast.packedGroup 4 0x1f429c8535019239dc8ae8ce91ad639c2735c03d068a097c89b83f7104e07cc2398471282639ac077844f29224012735c8271cd603e467f81cd277d392e413947f10561dcc9ae825f23560d1401e84f10fc220bc71c88231c9635bc1fb91371e56527c8a693a7048a0d5c22d87750ee24b94a098321010a1acc81a853d26e639ec954878b1ad14d768d5947f105e4d744158d5f0c7638e441187b703e602cc01e84f10fc211e49ee86c90992418ca5e8769105a413c1fb8eb7105638e44118d5f08ee11e43db94bd0ed220b426486c90c7613c43f08fdb233a208c364867f0cee4bf482a85e1199546768ce87710e363c8472293371d8e506c6cd86711b7a415a75bceb7265a1c6c38c923b1e4239146e68ec71d5e1dd4a0d8d9b1b7a4c247cf8dc522d6415c89e86910d2e1d6c41d8dc1257e4234a0a900503a646447e74eb79c72208c6af93dd105611dc3b4882d209e18ec27887e10fae1dd475b882309921b243db85d11d52506c33785f10bda19a275bcf9f0bbe3ada7cfc82d26120fdc41186c9007a07cc059941b25fa19bc82a908d234250547cf910d1e76388c6e281d3242d415e82b90551b8238cc8709324a6bb4d7441391ab105651fc3f0882f1c72208c9a590e3240e17842ef85db282a48ec84691751b9e4deca00853f1c59)) (q (ReplayFast.packedGroup 3 0xfdc7958cdf105646ac9ae825f01660d14a3f932d1c721da4416803d226e41dc3f0863b105e46fc122877528263c7c9bb91c9052603d46bc8e232629337e19082fd19be3374064532da65a4c5271cc82b26ba097c8d5947f0fc238e44118e4b0ba217842ef93a71ade0fdca0a949f211a38b429f937b1c294e9e3b4882c9c97392c413882b26ba097c8d5803d03e651fc1a2882f274e0fdc89b949f229a32b4122845b234235e41c783870526404a9d3c769105945360f9882b068a02cc01e84f11ade357c12f83f7293e45349d3913705420a8c3f08f2b104e11cc2388e3910461d1c8838dcf033238542618e6b00e2) (ReplayFast.packedGroup 1 0x4128e630ede20bc4158d5f08ee02cc1a2947f0fc246ac0f9803d09e24d7412f932d1c724bd431d8769105a09141ab91bf1ade))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808080400900000000000a000000000000000008020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808080400900000000000a000000000000000008020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808080400900000000000a000000000000000008020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 157, 159, 204, 207, 218, 227, 235, 243] 0x808080400900000000000a000000000000000008020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
