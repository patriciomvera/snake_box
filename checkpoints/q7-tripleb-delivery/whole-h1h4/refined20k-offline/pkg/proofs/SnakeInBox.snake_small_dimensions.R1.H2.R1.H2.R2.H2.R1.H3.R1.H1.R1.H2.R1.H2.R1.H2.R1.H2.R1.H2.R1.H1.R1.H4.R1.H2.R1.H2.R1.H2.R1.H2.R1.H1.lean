import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xcad8e240)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xd212423809) (leaf 0x133e604be)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xff5f725e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1696cb29a)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe45c124e)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14968b514)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x115623444)) (leaf 0x1aa33462845)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xd9dac248)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13ee76282)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10ae0e264)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1816fb2a8)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf15db256)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x159eac292)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x124e42274)) (leaf 0x1a233c6384f)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 7 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 37 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 43 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 28 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 11 7 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 40 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 18 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 33 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd259d338)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1408d0)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x131832)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x173ee02a0)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe9dcc252)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15069928c)) (leaf 0x3dc3f8780ef1d43985706e))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x138840)) (leaf 0x1b633c668cb)) (.fork (leaf 0x15224444809) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0xdf5b736c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x144e82286)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x110619430)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x2b3)) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xf95eb25a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x161ebc296)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x12c651278)) (leaf 0x1a233c66891)) (.fork (leaf 0x16228448889) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 9 6 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 45 6 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 13 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xced96242)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xd613425843) (leaf 0x136e664ca)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1025fd260)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14f8ee)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe6dc638a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14ce9228a)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x118e2a26c)) (leaf 0x1b232463889)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1be35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xdcdb224a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x141e7c4f6)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10de14266)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1568fc)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf55e3258)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15deb4566)) (leaf 0x2023fc7d8ef))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x128649276)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x11218f) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 8 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 23 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 15 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 12 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 26 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 49 5 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 34 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd5da4346)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xda1742680d) (leaf 0x13be70280)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1328b4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x17a6ed2a4)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xeddd4254)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x10c15f) (leaf 0x148860)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1398c2)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x19623c45883) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12789e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x144858)) (leaf 0x1111e3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11361f26a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1cc2a835) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xfc5f13e0)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1656c3298)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13065927a)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 10 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 39 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 17 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 43 0 (by decide))⟩,(bitC h 48 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 28 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x121892)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x134e624c2)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1005f93f0)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x16bed029c)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xe5dc4250)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14be9028a)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11762726c)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x106a0b) (leaf 0x17e2ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xdbdb024a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x140e7a284)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ce12266)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x184f022aa)) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12c8a8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14a864)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x126645274)) (leaf 0x1de33c6588f)) (.fork (leaf 0x19e27c4888f) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 37 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 15 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 29 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 12 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 41 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 26 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 49 0 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 33 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd45a1246)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xda17426845) (leaf 0x13ae6e280)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x105e04406)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1776e72a2)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x12a824)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x152e9e28e)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11ee36270)) (leaf 0x1b63346588b)) (.fork (leaf 0x1922a444809) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe05b9370)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x145e84286)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11161b434)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x2bb)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xfb5ef25c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14c868)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x13d84a)) (leaf 0x1ae35469893)) (.fork (leaf 0x16a2744a893) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 10 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 24 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 46 4 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 42 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 27 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(start h 5 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 21 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd0d9a244)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x137e684ce)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1035ff260)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x150870)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe7dc838e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14685c)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x11ae2e26e)) (leaf 0x1b234464889)) (.fork (leaf 0x14622c41803) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12681c)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x142e7e4fa)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x134838)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1578fe)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf75e725a)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x15eeb656a)) (leaf 0x2023f478881))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12a64d276)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1a224447889) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 9 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 38 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 15 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 30 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 49 7 (by decide))⟩,(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 34 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd7da8248)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13d673282)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x109e0c264)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x17def42a6)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12b826)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1576a7290)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x122e3e272)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19a2b44688b) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xe35bf24e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x148689510)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x114621440)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x12f8ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14d8ea)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x132e5e27c)) (leaf 0x1ba35469895)) (.fork (leaf 0x16e27c4c897) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 40 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 25 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 32 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 43 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 28 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 37 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xcbd9031e)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xb212422809) (leaf 0x1346614c0)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xffdf825e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14e86c)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x128820)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x149e8c516)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1368bc)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x17a2ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12589a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x142854)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x133836)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15587a)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xf25dd256)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x15aeae292)) (leaf 0x3f43f87e0fb1e43a86d07a))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x125643484)) (leaf 0x1a233c4784f)) (.fork (leaf 0x19a2744680d) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 7 7 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 37 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 18 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 48 6 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 33 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x123816)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xda14426845) (leaf 0x13a66d280)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x105603262)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x176ee62a2)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xeadce252)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14785e)) (leaf 0x1101ef))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11de34270)) (leaf 0x19e3346584b)) (.fork (leaf 0x15226444809) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xdfdb836e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x145683286)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x110e1a432)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x2b7)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12e8ac)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1626bd296)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12d653278)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x16626c49883) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 24 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 16 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 46 0 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(prev h 13 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(start h 3 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x122814)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1376674cc)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x102dfe260)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x16fed829e)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe75c738c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14d69328a)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1378be)) (leaf 0x1a232462889)) (.fork (leaf 0x20220438861) (leaf 0x1b235c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xdd5b324a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14267d4f8)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x10e615266)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x188f0a2ac)) (leaf 0xda1ac2684b)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x12d82a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15e6b5568)) (leaf 0x2023fc78881))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12964b276)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x14224447889) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 38 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 12 7 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 26 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 34 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x124818)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x141852)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x10960b264)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x10616d) (leaf 0x153876)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee5d53a8)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1566a5290)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x121e3c272)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15a2744688b) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xe2dbe24e)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x147e88288)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x113e2043e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21d432835) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xfcdf23e2)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x165ec4298)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x13165b27a)) (leaf 0x1b635c69853)) (.fork (leaf 0x1aa2744a815) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 25 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 17 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 32 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 43 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(prev h 28 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 21 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xcdd94242)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13666527e)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1308b0)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x16ced229c)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xe65c5388)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14c69128a)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x117e2826c)) (leaf 0x19231c62889)) (.fork (leaf 0x1021f43685d) (leaf 0x1da394668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xdc5b124a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14167b4f4)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10d613266)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x185703604)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf45e1258)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x15d6b3294)) (leaf 0x2023f47d8dd))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13b846)) (leaf 0x19e31c4784f)) (.fork (leaf 0x19e27c4780f) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 8 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 38 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 12 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 41 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 26 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 49 4 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd55a3246)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13b66f280)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x106e06262)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x152874)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xecdd2254)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x153ea028e)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11fe38270)) (leaf 0x1a23344684d)) (.fork (leaf 0x13623445883) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xe0dba372)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x146685286)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x111e1c436)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x2bf)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xfbdf025c)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x164ec2298)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12f65727a)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 10 5 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 24 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 31 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 13 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 42 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 27 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(start h 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 21 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd1d9c244)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1386694d0)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x103e00260)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x172ede2a0)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1298a2)) (leaf 0x1171a5)) (.fork (.fork (leaf 0x10615d) (leaf 0x14f69728c)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11be3026e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x14624c41803) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdedb624c)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1438d6)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10fe18268)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x18c7112ae)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf85e925a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x160eba296)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x13c8c8)) (leaf 0x1c2344678cd)) (.fork (leaf 0x16224446889) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 38 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 23 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 30 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 13 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 50 4 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd8daa248)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13de744e6)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10a60d264)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x154878)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xf05d9256)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x149862)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a844)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x19a2744888d) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xe3dc024e)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x148e8a512)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x114e22442)) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21dc39867) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xfedf625e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x168eca29a)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13365f4bc)) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 40 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 25 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 14 6 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 43 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 22 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 37 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xcb58f240)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13466127c)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xff5f73ec)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1696cb594)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe45c1380)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x149e8c288)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13683c)) (leaf 0x1ca33462845)) (.fork (leaf 0xee1cc33837) (leaf 0x1da394568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12581a)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x13f677282)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10ae0e41a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x181efc2a8)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xf1ddc256)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x15a6ad292)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x125643274)) (leaf 0x1de3446788f)) (.fork (leaf 0x15a2744680d) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 7 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 37 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 14 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 40 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 18 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xd2d9e33a)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x139e6c280)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1318b2)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1518f2)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xea5cd252)) (leaf 0x1171a7)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x150e9a28c)) (leaf 0x10d1ef))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1388c0)) (leaf 0x19e3346588b)) (.fork (leaf 0x19224444809) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xdfdb824c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x144e82502)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x110e1a268)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x2b5)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12e82c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x161ebc576)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x12ce52278)) (leaf 0x1a233c66851)) (.fork (leaf 0x1a228448889) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 9 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 45 7 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 13 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 42 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 27 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xcf597242)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13766727e)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x16f6d729e)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe75c7250)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x14ce92522)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13783e)) (leaf 0x1d232463889)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1a233c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xdcdb2362)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14267d284)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x10de14426)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1887092ac)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf5de4258)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x15e6b5294)) (leaf 0x2023fc7b8bf))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x128e4a276)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x12223c46889) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 8 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 38 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 12 6 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 26 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 49 6 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 34 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xd65a5348)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13be704de)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x108e0a264)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x17aeee2a4)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xee5d5254)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1488e0)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12163b272)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe25bd24e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1448d8)) (leaf 0x1181e3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x113e2026a)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xfcdf225c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1656c3584)) (leaf 0x6b056))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x130e5a27a)) (leaf 0x1b635c69893)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 39 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 25 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 17 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 32 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 48 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 42 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xcd593242)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13f84e)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x130830)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x16c6d129c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xe65c5250)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14be9051e)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11762744c)) (leaf 0x1ae33c63847)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xdbdb035e)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14167b284)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ce12422)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x1857032aa)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xf3de0258)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14a8e4)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x126e46274)) (leaf 0x19e32c4784f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 15 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 44 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 29 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 12 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 26 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 49 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd4da2246)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13ae6e4da)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x106605262)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1776e75cc)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x12a8a4)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x15369f28e)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11f637270)) (leaf 0x19a32c4684d)) (.fork (leaf 0x11e23445883) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe0dba24c)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x145e84506)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x111e1c268)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x2bd)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfb5ef3dc)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14c8e8)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x13d8ca)) (leaf 0x1ae35469853)) (.fork (leaf 0x1aa2744a893) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 24 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 46 5 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 31 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 13 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 27 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(start h 6 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd159b244)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13866927e)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1035ff3fc)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1508f0)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x129822)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1468dc)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x10a139) (leaf 0x11b62f26e)) (leaf 0x1d236464889)) (.fork (leaf 0x18622c41803) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x12689c)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x143856)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1348b8)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x18bf102ae)) (leaf 0xba16c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf7de825a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x14b8e6)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x13c848)) (leaf 0x1a233c668c9)) (.fork (leaf 0x14224446889) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 38 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd85a9248)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xb615429843) (leaf 0x13de74282)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x109e0c416)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x17e6f52a6)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12b8a6)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x157ea8290)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12363f272)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15a2744888d) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xe35bf37c)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x148e8a288)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x114e2226a)) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1942a835) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xfe5f525e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1686c929a)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13365f27c)) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ae27c4c897) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 40 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 25 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 32 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 14 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 28 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 22 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 52 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 37 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x121812)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xd212422809) (leaf 0x134e6227c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xffdf83ee)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14e8ec)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1288a0)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1458da)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x116e2626c)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1dc33837) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xdb5af24a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1428d4)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x10c611266)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1558fa)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12c828)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619431823) (leaf 0x15b6af292)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x125e44274)) (leaf 0x19e32c6388f)) (.fork (leaf 0x19a2b44680d) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 37 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 29 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 12 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 48 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x123896)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13a66d4d8)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x105e04262)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x176ee65ca)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xeb5cf252)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1478de)) (leaf 0x1181ef))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11e635270)) (leaf 0x1b6334658c3)) (.fork (leaf 0x19226444809) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe05b924c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x145683504)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11161b268)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x2b9)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xfadee25c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1626bd578)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x12de54278)) (leaf 0x1ae354698c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 24 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 46 1 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 27 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(start h 4 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x122894)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x137e6827e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1706d929e)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe7dc8250)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14d693524)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11a62d26e)) (leaf 0x1b232462889)) (.fork (leaf 0x12622c41803) (leaf 0x1be36c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xdd5b3364)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x142e7e284)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10e615428)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15787e)) (leaf 0xbe16c2784b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12d8aa)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x15eeb6294)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x129e4c276)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x16224447889) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 38 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 15 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 30 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 12 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 26 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 34 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x124898)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1418d2)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x10960b414)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1538f6)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xeedd63aa)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x156ea6290)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12263d272)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x19a2744688b) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe2dbe37a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x148689288)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x11462126a)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1d432835) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12f82e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x165ec4586)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x13e84c)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1aa2d44a815) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 17 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 32 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 14 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 43 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 28 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xce595242)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x136e6627e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x101dfc260)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14f86e)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xe6dc6250)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x14c691520)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11862926c)) (leaf 0x1a232463889)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xdc5b1360)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x141e7c284)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10d613424)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15687c)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf4de2258)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x15deb4294)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13b8c6)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 8 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 38 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 15 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 29 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 12 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 49 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd5da4246)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13b66f4dc)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x107607262)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1528f4)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xed5d3254)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1546a128e)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x139842)) (leaf 0x19a3144684d)) (.fork (leaf 0x15623c45883) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12781e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x146685508)) (leaf 0x3c43c8750e61c630851062))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13583a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x63e)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xfbdf03de)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x164ec2582)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x12fe5827a)) (leaf 0x1b635469893)) (.fork (leaf 0x1aa2744c895) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 39 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 24 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 17 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 42 7 (by decide))⟩,(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(finish h)⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd1d9c336)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x140850)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x103e003fe)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1736df2a0)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe95cb252)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14fe9828c)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11c63126e)) (leaf 0x19e334658c3)) (.fork (leaf 0x18628c41803) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xdf5b724c)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x144681286)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x110619268)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x18ff1862e)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xf8dea25a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1616bb296)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12be50278)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1a224446889) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 23 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 16 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 30 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 13 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 42 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 27 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 35 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd95ab248)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e675282)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x10a60d418)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1548f8)) (leaf 0xda1ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xf0dda256)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1498e2)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a8c4)) (leaf 0x1a233c6388f)) (.fork (leaf 0x19a2b44888d) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xe3dc037e)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14968b288)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x11562326a)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xfedf63ea)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x168eca592)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x133e6027c)) (leaf 0x1b235462895)) (.fork (leaf 0x1ae27c4b893) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 11 6 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 40 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 18 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 14 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 43 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 52 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 37 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186a690c0f105dd347e26584d11a15347609e86ec9a371b9c02a81b3013534662f085db18d5345e1df85e10b6d345622586e69a270b24688c38306a9342e3118d0a9a1f0a3413a8d0d848e09246324c47988e1834685c62718d5342622786e69a0f08446324d0587060e1427c4d0387ee0fcc373809f1a0302ec05e8c6899ff179c2f48c6699fb0a343734c478de21824623860c99f708fc11d8c6499f3013c04b4cbd842632f267bc2450486319267acb5f16dd32e665c89ba99e732e44dc4cf1997226da677ccb9136933b665c89b2991b32344694ceb991a2342674cc8d119d339e64688cc99cb32344654c8999122312671cc891185338664488c099bf322445f4cdd991222f2647cc8f114d336e64788a499b3323c4514cd7991e228266acc8f113d334e657889699a3325c41f4ccf992e20f2666cc971075332e64b88389993328c40e4c9d993a2032663cc9d1015327e64f87fe9927327c3fe4ca98fde32a464987e0998b32a43ee4cc38dca127a660c6e1093532fe37283ce997b0a1c13a4cbb81661ba265cc9af18e626c265bc1390dd932d6027804a9967205440b8cb187ea016c3784c8f913631c444e4c89917222ec645c0f30dd9326645487391155325646a88d71923045c3764c8d918e31e44644c9b884e022c3774cad910e221442c873510b5329e43780a510e132be657888110de21c46508caf194a325c4408ca7105e20fc4288caf192e328c4408ca71106219c434885910b6213441e8cad1059328642187331089329e438886f104a1c9c4134caf995e329c64b8841194a20cc6508823193a204c64d8c8d1922325464c8c8b19122db45b587a2991332243d84c8b99161efa64ccc990f91325664a87d6992332443f34c8d991a1fda64dcc9b1009329e64b8ca51946327464f885510ae210c422883f105e20c44128827103e20343ff8ca71926323c3ef87e10fb61f3c5f487cc994f1fbc3f487eb015a329a657cc97194a328c435886d10b2216c6558851107e20c4656c81d102a1c8c40b4cab90b62164421872f108932a665487cb18da1f32654cc8f0f9d329e22c86e8992f20d463b8836994b328c65088209947328c6528c971926323c3f887f30fd61f7c3f087db0f9e2f9c3e64ca5993e2002651cc9d101d32866508c9f1936200a650cc9d1021327e3fc8c750ff532764038c6f1011326e6468c970fe932366488c8d0fc9324664a8c910fa9325664c8c950f8d326664c8c9b16d62da43d04c9b99121eba64ccc8b0f79325e6468c930fc532366488c8d0fa5324664a8c910f89325664a8c9716d22d9c3cf4c9799121eb264acc8b0f75324e6468c8f0fa132366488c8d0f8532466488c9316ce2d943ce4c9399121eaa648cc8b0f71323e64687c1191e32445b18b610f31324664487a6991f322c3da4c8d991a323c5b28b630f35323e64487a8991b1edc645c6e30f65322636f87a4990f00243b5800a990b00243b4800a990700243b3800a990300243b2800a98ff00243af800a98fb00243a7800a98f7001438a800698f30014389800698ef0014388800698eb0014387800698e70004386800298e30004385800298df0004384800298db0004383800298d71b94370870098d31b8c36f86fe98cf1b8437286fc98cb1b7c37186fa98c7002c36e800898c3002c36d800898bf002c36c800898bb002c36b800898b7002c36a800898b31b4c0054c578da2002a62ac6cd0015314e356800a98a31aac0054c4f8d52002a626c66d0015312e2cd8006989316640034c478b2e001a622c595000d310e2c98006988316440034c3f8b1e001a61ec58d000d30ee2b78002987315b40014c378ad6000a61ac567001530ce2b2800a986312cc0034c2f8962001a616c4af000d30ae2568006985312ac0034c278952001a612c4a7000d308e25280069843121c0014c1f890a000a60ec4830005306e2408002983311fc0014c1788fa000a60ac47b0005304e20b8006982310540034c0f8826001a606c411000d302e2078006981310340034c078816001a602c409000d300e203800698030f940014bff87c6001a5fec3e1000d2fee1ef800697f30f740034bf787b6001a5fac3d9000d2fce1eb800697e30f540034bef87a6001a5f6c3b100052fae1d7800297d30eb40014be78756000a5f2c007075200125f1c007074e00125f0c007074a00125efc007074600125eec007074200125edc003073e00025ecc003073a00025ebc003073600025eac003073200025e9c003072e00025e8c009072a002a5e7c39100112f361c6800897970e2c0044bc9869a00225e3c34b00112f1615b800897870ad40044bc1856600225dfc20700092ef610280049777080c0024bb9840200125dbc1ff00092ed60f18000976707840004bb183ba00225d7c10100092eb607f8004975703f40024ba981f600125d3c0f900092e9607b8004974703d40024ba181ae00025cfc0d500012e760388004973701bc0024b9980da00125cbc06b00092e5603480049727019c0024b91809200025c7c04700012e360218004971701040024b89804a00025c3c02300012e160028021000d2e0e002801f000d2e06002801d000d2dfe002801b000d2df60028019000d2dee000801700052de6000801500052dde000801300052dd6000801100052dce000800f00052dc6000800d0005) (ReplayFast.packedGroup 6 0x77a72dc31b0ded396633f86f49caf13143754e55897e1baa729c4c70dd5394626086ea9c9f1a0c37a4e4d990a1b3a725c61b0de5392630a86f29c8f14e43774e458cf21bd2721c0b10dd1390605786e89c7f0d5c37c4e3d83561bba71dc1ad0ddd38e623386e89c6f31bc1f34e3588d61ba2719c4610dd138c623486e89c5f118c3744e2d8a761bba715c5350ddd389e29886ee9c53321c1c94df786060c243814ca18dea1a5c6e78db09c2700c41e386ea99b33364709888f1122221c4428cad1942384c4478cad110a221c44884730dd221c443a885f1bee210c64d884499431b9c061886f10ea217c6fb8c9d9086020c4224e139c263274438886f194232744378e291c26389c6fb8861108e332c6f18cb3198e324c6f98cc50fb21c6c3ed4e29993a21bc70986e710b6217c7138df69943216442f8ca11bed389e421807b108938965388d9d14e5388e09386ea9c43086410e8c649c3f021c0428c649c3b13546854d578dce0f046ab4e1b816a1ba270cc6e700f2030404c4e1786321bda6f9cdf30fd9327664e88789bd337a45994e159bd22cc2709cc9d10f532ce65988189bc7378c4144e118de20a4c2bf86109c1f2564281895a9c1b29c43148a729c17265465189929c13259c4ac874d12b5381e50f85e314413816139872d04f9380e21685309c0303c417b4dc19b820f343744dff8dee0b346fec33d1951377668c8ddd18d537ee04481ae9bf305043764ca986321d541894cd38c4a18843824ca78bd6344668886f899571b9c04f87190135325e1a28109063932961dc85b29947328c65281d90dd932962af86e899471bbc0e785610dd132be0b9817118c9333e15282a70dd2334620184609ab7356c37c4c8f821a35f2644c25f0c521bc2646cc6d076534ce0728d330dd532662f785ed18cd37d66fa8c99191a322466d88b7191e33446678caf1946329464b8897110a22644218cab194e21144218887110a205440b8093086e1b9a653c81d1062329c4228843110e221441288270146114c3744ca7907e20b441e885310ce329c43e4ccf999e21346698cad10c533466698cad19a2219c43f8caf113132666f388e09beb23d44798df511c632644724df599b622cc6718ceb193f379c46f4cdb99b6327c64e887f1bea33444344c9f912a327443c886f10e2224c4438737110932766fa886510c632ac6fbcccd109137d66668ccf109d33366668df51bee327464f8df3195137de659881a9beb378c4154df39be61ba43f483cd0fd537ce3f48dc10fd537c64d08c7d134537be4ed8c7b13b937b64f485a513d5357e6af86e9154a0aac5534d5f954a357c5534deb9bd61bd45838699160937ae5828dad160d37a65978dcf165933265a78c8516a132565ab8c8716b13346667885319a2378c652882e999f333c64a8cb3199132566f1882c9967205465986e700ae205a6f3c8d51bce235464a86ef0972235a6f3c6eb11ae043c37b4de58de627342c589ce9bc7209469888269bc32214443847908ee31aa5d2c6ed02722e9409e4ddf878219446a24ddd8af216ea61ec5b50b760efc61e8c6a9bb7195c32a87049a2b140427f8d189b331b9c14782871b3234526ecc6e907f2118c60884f89baf1bd433f878f0d01375630386f09ba70d6437c4dd189861baa648cc9109721bba6e7c3730df136d637484651b6a37362388c6a9b9705740af8c649b93153c0de86ea9b8f0c8419687029b8b11343734dc380f21ba26e0c03f0dd936fe17e82ff18d136f616b82d518c936ee191832f0e0536e66af86e89b6f1bc4306878f0c1d36d63748465180a11826d9c6090de136c633d86f49b5f015404b4c4d986a31343824dad86561bda6d5c2f90e760bca6d4c3eb088d369e26984d10e09369627284e31b47169c6334da18a1214143824d9f8a9614ca6cec62d0c5631aa5c3c50d0e092e265c48b870df2360c3764d9b8c321bca6ccc3ef0de1365e68c85b49b2b24444934d9392b2064c4ad4d918cc619226c7c3f909f136363b8846a9b17187c3bc86189b1302dc3744d878dee0b2419d8d769b0b18443784d5d857635726c1c6f70592360619e8d769aff187c3bd861c9afb069c3774d7b8dda34fc39d8d1c9af31bdc1898761062d35de18986f69aeb2c646408b1a9ae70b041ae4d7181721ba26b7cc6b0af218426b6c6e90e4a02ca6b5c2770eb609ca6b4ca4314ad31fe5588c7f1565358659c8d609acf15fc37a4d658eba0d6a6b1c2c106ad320e6418b429ac3320c5a04d4b9a961bc26afc66b0de535761b6835c9ab70d743a483549ab31bbc0d487471a69355e373854b083611226a9c1f31aa535562e485c30b69354e2c186f49aa31bac2618c2b0981353e2c3861c9a9b0dc41ac4d4b84ae1d4c12c4d4995d20c045754d478b7e171c2da4d458b661e4c2d84c83967a320c59f4d419a821ba26a1c5df0d2616d26a0c4610efa118a69dc6511a7534fe0a186ec9a7b17742ef87049827304c6354d3b8cb21974378823d04e934e62e887930b9d34ae373854b1a552f4614d8bd1066534de3c18d36988f311c3784d37891a319c2cf85750b6534d60d286ee9a67039c24c86f49a6310143794d2f8b3e34b62b985b29a571b9c3288425088d34a6107820918c9349e6358d190b0e175a692c05907ee1bc2691c6ed01e20cf465b4d07842a341a620c6151882)) (q (ReplayFast.packedGroup 6 0x1bb27b3c4b7096a319a7b2c3b919193d760148dae9b9731946e58f5c9ec703747b0c0ef1d193d7e373807d1e913d7606e81031d19301e6038c111c713d6e378857f1e613d6608a81090dd615146488e2c9eaf0c9c7a84f5598ca372c7664d9f822a04243758c911b3d32c665886e69ea7084c03f8f3e9ea3398c3a18e5a9b5f1b9c0dc8dae9e9f00a403f81071cf135766ae86f89e9b1be41b8816b1ba53d2e0b7816d18c93d2637381b9009a39fa7a3c1ef1d253d160768e8c9e870b4c1688c649e8305140a48c689e7f00ac08c8e789e7b10a471b4f3b852e196c3784f39843e08846324f378eda1b9c70986530c9639fc02a86f09e6b34f42828d189e67162475a4f318de2192c6d94f2f959a2b72659cac1153a32ca796ca77151134a65258a669daf292c5304edf944a28ea6f6cded141d33be4fd8a0e9bdf27ec50a4df19be237ba676c95f12e533a64af89789dab3b544a44edd926a2522705c935129d335666a89269bcf379c4814ee191d2240a771cde711f93b9647488fc9dd33b9c7748a8a9dcf37947738a789bcb37947728a629bcb37947718a4c9bcb37947708a3c9bcb37947058a269bcb37b46f28a109bdb37b476e8ce919da27126f6cded13f93b7676e8cef1dbe262a76ecedb1dba25d276dced91db6258276cced51db2252a76aced51dae24da76accd51daa24a266accdd19aa244a66ecde719ba23fa65acc6f16ee33dc65a4de799ca379c4754c6d96e62dc463680391a52009a795cecf055932162aa8c850cae1a7435a86ce9e53158c2514f278ac61272792c6bf0ce13c8e36586a49e431b2c2504de98d8e1362664c1db00c937ae1578062999b0e240fb4cd999b233326f1ccd910ea378c6f5888c99cb33646728cc910ed35d66ba8de89dd73bac6f44eef9aea3bba78fceeb1ddd3c765738af69e372b9457b4f1995ce2bd278bcae515e93c565638ad89e272b1c56b4f11952a324a787ca6f15093c365368a849e1729bc5414f0994da2a0a783ca4314b13c1650d8a309e0728745184f01943a28ca77fccd7140d32e64bf8cb89dfb260465c4efb92ae25aa77cc95512d53bde4ab896c9deb24bc4a04df59bea247a66dcdf51239333643a8ce499b33364666884a99b3211c4304cf5968e33d2671cb4519e933ae5a28b4a9de73bcc4834c9f9de624126facef31bea2422673cce711d93bce7798c9f19d6338c66c8cdb11693bce67388f09de3339c4774cf5969233d2641cb3b190537a65958de89ddf2ca46f44e15964e3852776cb251c2935d65818d749dd72c046ba4df395fe37ca6afcafd1be5331657d8cc499272a8c6494cc79542331a63fca9f18fe357c5554c7f98fe2ada774ca751dcf297c772ca491dc728e4770ca231c1728346f2cded13f1335e4e58cd699bf272466f4ce1938e33826f7c9c319d137b66768ded1bde27046f289d09bdf37bc4ef4ded9bda27b265cc991197133ce4c78cf299e326346784df1931233ba676cedf19da37c44c38e0b132d37c66f889a49dbf25c476ec95d1db7251c76cc9331daf249476ac90f19ab23ec66ecde711cd33964458de29bcf37ac6f38ce519ba22b44448cd49bcf379c46c4deb90e63326423885c99971f6c6654c958fb2332a67accf5192a33245aa4c95992a2d7267accf51bd633245a94deb992a2d6a6bacd75162e37ac5864d759aea2c826f9cdf3162a37ac5854df39aea2c7a662ccc5162637ac5844cc59aea2c72649cc931abe2aba649cc7f1575331e6638d5f1559331e63f8ab8996732cc6af8aa8996731fc55a4cd799ae32cc6f289d8996737bc4f34cd79bda27d266fccdf19ae37944eb4cd79bde279266fcded13e533866708cdf1bca275266fcdef13c533866f689f099d333a46708de513a533866f789e099d337b44f74cb9997233a4705899e99d337c44d64cf399e633a4705899c99d337c44d54cf199e233a4705899a99d337c44d44cef99de33a4705899899d337c44d34ce799ce33a466c88b119c1339e6f388dc9bc7378c6738cdf19ae22ba6f1cde711b5332e6658de31966331c6498cc51be53b4e1e18e130dcd3b46587833f16213b3e33486f29d9b31c408980ed01b138461458e109b7331bc026804a9d973b2c1558db89d9718bc13c4ec998de01cc02f804a9ae71be41b68d729d8f197c33486671b8609ea762cc71022203bc06c4da98dce107c6d44d139a261be2654cca90ded321e1a08c8705460e4a684c6e708921dd46844ec38dde35f43a081aa9d830d6c37c4d6d9ada3622620cc410de53afe1ad86f89d7b0d5437c4ebb86ba1be263ecc7d0ad13ae626486ea9d6f094c3784eb598e615c2759c67d0de93ac663d859c9d5f32141c74ead81361b9a755c4470dcd3aa622286e69d4f11243734ea58a6e1bba751c5330ddd3a8663b84189d3f183c3784e9d8c3a1bca74dc6170de53a6630f86f29d2f182c3784cc39916330a74acd310dc60182749cc7303c93a4630686f09d1f0b9c37a4e8d98e20362745c2550de13a2612b86f09d0f096c3784e8598de012a741c0950dcd3a0604f86e69cff025c3734e7d81321b9a73dc09d0dcd39e663680269cef04fc3764e7585d21bd2739c2eb0de939c6640834e9cdf04ec3764e6d825a1baa735cc75008939a609486ea9ccf04ac3754e6586321bda731c3150ded398618b86f69cbf31c42444e5d98fa) (ReplayFast.packedGroup 6 0x37de05f80c11bee3402604c325181138264b48e09128a253283ccde31fce31aa83bc6e70ca20f047535075a09e2b4a839c5490d2a3932838c3ef18d541be19e82eea0db0cf417b506b8de207c48314e439c821ca472150699a6239227b0c1131ec1419e329864b1d1141966998e44a0c71bc474387211d1541862ad84f29d673acc37a4cb180ae32c2759ceb30f06393a82fc0ef05dd37e63768e770e3a37e282ec1b90309416e329864b1d6d34ae37383c11a553fa6212842d1fd21b9a82cce071451415e2dd8bfb189231aa6e6c46f1b992eae0c28bab030d3d3605f80c10e05358e37c836d1ac5415637c905505ae3d346de50558df20dc475f8ebb02d233da7a6ccf71e9932ce66c8ce5205221ba67dccfb1f693eae21584b707963d9281fc3711d6d3c76378901d1d2d3b467688ae31e3a40fc7d54ce79ff623e437686eb11ca3fcc673890112293f6e7688fda9e233b447d54eeb9da23baa7ebcfd71e21325664a8fd7196533167688cc498ff3f5c63f4ef19ff63bc26f8cfd51be133867ea8ce099bf3f5466f4eff9faa3bfa64fcffb193d414e7fd8ce69bcf332c7fd8de69de73fec7794ded99963fec7ea8dec9dab3fec6658ed49db33fec6658ed89bcb332c7ea8ffb1bc93b8e6658ffb1dc53b6e6658ffb1db625ca66ecffb19963372672cffb1996339266ccffb1996336277accdb1de93c7e7688f1e9aeb3b446ba4eef9da23bba6f9ced11be5357e7688d5e9e2b325478a4f13992a3c4a663cfd7198d324e7eb8a971925414664a8ac2a09f32545624b8d883e108c6334d538b02354c3784e239c462e34733504d9cf61c5c7564e919d2e1e2c748504b867a03bc65b5049977a31a2823c6eb1d721e0c6e84d3f9cde1d0c69f50458dee0d1408c8d76a08725640cb895a9d871bbc0d98ec2a083221c2398884993b210c4228c9d083a1b9a71dc6ef022a071c71d503f95e62b6c56f503d8aa6394281dcae920562baa71ec6ef039201dc71e4cd599963fec47c8cd4a073197c32450378dce39f438f8e7a9fe33fc4379503580a206440c54cf599063bb46b08cf4a06713d43c384f29beb167c2d18c66972702040d98ec2a0633b3c32f8d6a99b73fec66d903111ee3f645c98df4a063327c6fa4fd99fe6238a64ac6f7157a0b3c55f4ffb915234cc4554ed19da21bda665cccb1ff61b9c1e28c949fab3f547ec86f09faf2a6c54c8fd7205f19743734cf5969a33d25c9cce71de52e565ca8b931d5940b60408fb4971300cc5c48e78a0571a443478c6a9eeb3dd437a5029910e030c4425027851609fa61fcc49187e3a6a7f1c64b1fc5409635e8ebaa04700a473c502197e62ff47174be997d22f9c719501f9c722fc47194f9d87f23e7280ec7751b09406e6248c451d2d4066374846f07f238e280bc33d063940562dc85bb078a404471150138dde04540e58d58a0231a646d6cdad0de9403e0f7900aa01b16d462285b2a01707ec7494d418dd2100c6a050098652398a7d9cd191f6631aa5d7cbaf18d13f3e68c8fcea00f3464635857b0b753f367e685ba9fbb17847ee4c09863e1c0a69ac6ef038e34d27ddce491f763a646048c6aa00b3524578500395be2bb2800c90b02ae24326f1c9590a16256a656ca4f14ca29ea6c7cd191a2a363a66cccd9195a378a7ffc2e105ed3ff670983c11cfd3fee64a8e1319953fe64ff8a129fef242c267890c9feb2ba43488aea97173ab45c58e7e9fe7242c0a6890c9b17362c3794ff18c4e0fec7254fef959e2b7a7f6c50f18d53fae49889389fd302f43744fe792b2143c4ad4fe581c639ca613c4f9184e13ca607cd85181e36ca7f1c58117f53f862e987910ba93f7e1e485d29fbb0efc34f8fa09fb72b6c6a48f1715c22bc47d54fd9937a354c4df4dc59b8a1bca7ebca991e762a6a7eac9bd0b0226fa7e9ce99181239227e8c9590a22256a7e7cc6b1bba15e47e6c76f0b71349669283f31cfd3f2e4438885019a033c6344fc999221baa7e3ca6914fd3f1653f8a909f871bdc10d8f809f830a943744d35822a34d27dfc33b1cb53ef60fe8e9297ef2fdc5f78e2e9f771bcc2c38e99189217626e2cdc51f73342c7254fb79a3231ac2c385d89b8b1bcc3bd83fd1b893ed614582749f6715ec2db4bf99ca22fe47294fb18d2e345a7d7cae115e13eb61528e04991332246344fab9e3e357c6418eed19d635846714fa997ea2ffc7174fa78a0231aa7d2c2790eae09d27d1c93912993d467a886f69f4316d43c585b69f3f0fb471b4c138dee0cf47c14c418de61ba42018e4b1882304c71c4f9d8a0213e27cdc3f10c253e6628083fd09f137163798d0b18d6161c74c4d998dce0ef42da8d9917fe1dcc6e24f9781020a2c13c4c2d9b6230b47274f95986230a427d4f938afe2fee2d98bfb0b7535be3788c471a160fc46b74f918dd211bc1fd8e389f1f1be40b28f8d86e238fa7c5c329192d3e26378857f0d6e36ca7c0cf810ded3e1e1e086970b653e16373865907821b9c1f985531d553e0e37b81151aed3e0608a83451aed3dfe37a857f092e32827bec6f107e23d6a6cccbff17f63a9a67eccfd051a11bc6cc4f7b80fa01fc6324f7997fa39527bbc16f02da3ce27bac4950d2239126c0c1091b013cd668c85091e693dce06980d10e053dc671387851d493dbe0b581691e713db61db8c8c9ed7071c0d74f699b06))) (q (q (ReplayFast.packedGroup 6 0x3e841de8ddc98ef31dc6354ded9bda3b7a7edc6f906c20df475d4eed9dda3582768c36106ce1c0a898d13119ae3b447ed90faa25f44bc8948c9d18fd32568978c9d2252325265cd12f226232e266ad129193a33526f2d1311fb53c468988f109dbf44bc76f4f07a25e3c1a6b4d12f1ad1379e64e8de69bdb32748948dec9dab32748948ed49db332748948ed8a1d344bc8948c9d21d23792771cc9d1dc53b6e64e91291db5337664e8cdc99b3327466c4d95a252365277ad1291de9336e8948cdb125e250a641d131190535868988d60a29f44bc51f514da25224b28a5d129125545268978a40a28f19647c44d8d9b1a38e28a2c6f91d761d2c71f51438836373422851418dd20a94139513f84ea44f6398827c9f4f13fc7d3513b81c60dbc74751399c3e09ca67ad1311dde33d289bcd93128944d60d1855b1c4d30868808c772055305e60b8c211b6144ce4b289311db933a66748cf09d6b15fc75a5095a12a282a898cb3521862cda897ca35225e28d437985eb146d44be3788241146d38264a98e089f833e7c20d8fc11ad544b60cb819518d144ae06f8f44a25324848928922a24f1bdc1988f50a24b059c27386eea2471be411e8d62a24341d45704ced99da37c288fc2c106de3f9288ec2a500f209da88dcc9d0dd221c48148cdca2331bcc6cd87971d35326e37b82c11ead32ce328865d04f9339664e8ce5196532764218845193a326c3745117a0a2285a88ac6f10cb20fcc6ea511386da0b046b1874b1d753f9637a83291fc94106145807904f133966728cd9208221c275ac6f10c963612679c3311cc13b9e08981191a19332e14f828504ed3f5637c82c92101323e37781b10dde05946474ffb99e2258c4bb4c7fa1d231fc7fd8fd519963b9c5474cf1a1d233c264ad0e9192932e68748efb12a632e44b38eff12f63c146798d6920a23c2450b90a7145a3c5c5208eb51e2137c68748df0a22343a46794efda1d23bf2887d0e9197137b68748deca21b02043734e79810e00dc73c510b86c60da486c4da58b5236927b5c1b11ed544261e086eaa20f1b9c32c83c11d55441610d83451af13fae4b38e091c1e3faa881cd191bba0efc7d05101861e0c446344d35859e1bda71dc6ef1c761cac69a50ff9216135448650fd8de6161c3118d7ea1f72b24567509b97f2426c72950f986d63aba87bc6010bfe391287ac6f30c4e300c7254fbf8dee3efc39f8d86a1e73ae43b78e52a1e315042a68704a0e341c43784c4798f631aa838d071188d432e3788623219543be69884f6a1db03c483750a58dce02ec85250eb86923482874c9852036260a779cef311f224027b6c4231ed9439e11e8fb4a1cb2ff46354e6d8dd6384c0dc8e6c9ab3328c2ad8d58a1c716241e58c66a1c3100c80f50678c96194c8338bbd1d6d33e63738c651ef633e286fc1f91d2534861c18d20a1bb1be467b8f8c9f7f0b247df50db885210ac63350d98296051c38150d78de639243ca8e9aa1ab04540d74eb594a62bc45348ae114fe42d483a4c998ae6326475a4f6b82b63daa869c55b083638e2868cca3038e13e2867ca7b14fa383452e8ed6a19b162c37950cb8afa3c726bec6ef036602046be50c98dd2199c6a050138dde022480950c792b206544ad4ef78ab6389a77dcefb1dee25644ad89510e9a2512605cea718163aaa78ac1b302ca06ba670cdcf2101413e0408f9f1d453b160708ec49faf3f5c8274c939926413a789cc931e2533c66788ce0993f327c48c4ef39de6246a827d04f1e29335e8278ad49dd331fc53b8a8e992b32547ea8ccb1ff63ba266fccdf1faa335c50450c599be2812828ccdf140531fe63f9050998f2a4c66350b3811a42ca861c6bd0de5430664d84310dd1406e0de86eb0382155c3734f9f993610bc3744f4396f23d0a5eccbd91f3d40760d98081022a3daa807c2170476403a825c113209531266488f689b03360437b4f3d89c20fb479e4f6382063d8a79fc2151e7d3d5e37b82131ead38061c18e009a371b9c1458d1a996b2dc465a5023806e408a83dc2d120f53d861668f609d233a443784d3f9a7e1bb2622cc450de2312480e901a9ee33dc43774e5f89be122c25a8e5ea17f354c36f81f49dc33bc47704e1b8dd2017470d507d89ba41f285ec6670dd142ee37c8dbd1c7d42e61de85b8a16f36f47494d7f9afe1bca85aca91198d3d0e7a1900aa167023c63250b18dce020475650af8d6a3932856c2c5058e319283ec3ed20f942ae152827e9937020c64d86e6a15315fc7c34d898dd2386c38e8d88a14f3f5c789502380ea041c8114fcb9f961bcc70686f0a14b1b9c0288caaa14729ec850d051151a31fa84fc54b212d3876485890d1fee387284ec4e509c6319a84dcc2f18d53f2e538826114e52e065c18b81110e22147e580c50dce410437450998ab61ba26e4c6ef1b92425e71587891d453f165348fc5198d425650f875914413cb67968c94a12717d43794da38b52368a848c0c308ee1b9a847c42107d2137483e504da09a1b9a7cfccff1f3d36fe6df8b99830a2e640c4508d928a383c845c94d12c540f637583c1207932ce373885b196542260168149025d421e11e837106bd42161778bb905ed3d76373828b0dce01fc7ae50838dea124c6d850818df20e0c0b08ec0a0ff407c6138c40a0fb17cc2008e36a0f7090c0f682092015) (ReplayFast.packedGroup 6 0x10b46a983450de61794330855b080648c41b78c9b0c963f0c6bb8e5b1b4a3b9c8088643204a451471f8ff11c96449491752318de61984201821b1aa60d1437a9231085a1bcc330840304360d141468d771dce356c85586bd19a2173486b52318c961a5c6bb8ee71ab61af490190d6a45f309c82b522d985230c427a4da59ee236943244cf3821233ca710c16902d63882915d01b0a9639fa914c251049a38fa5ddd1250ab63dc2845c939211645d264bc331192d45a61969168990332046694cd18ab6334278ac0771e294576089816901de45725dbcbb7177608e2913c69b1cb548966488d76a4470d1482292211aed44e6152913897c31bd45f08be50926426c7225221822631927a9c03b1ea5487e7b08d0c9e2b04540e58f14a43b0b0472d521b9cba48660a7815318d1386e37480bb1c35485e751877f1c8d48564b19110a25b142c623912ca27b30546d85213a426088c119913ca427088c1198274a3a341448e8521197ba12546464be98dd2156c5f4520f8ab213ea906c33f0ded446e373885b223544563ca9114a41728b48a451bf94ca46fa5f6cced1c1e44da76ad1371daa383c6764c3b98762fb2904d0110662481e2bf85b2a40b15fc2de52038b4217042dd52019416381c76f51ff8f02391a8fec28d227d47ee8c18e80a3f30dbc0b28e3ea017085c80551f7843e0b0c7314d25a30634928fad07918ea32728b2c37722c947ce1fc84fc9b37392c3c88d9aa3e332bc8cc51ef9e7e343a764c16104423b2479c508782c2421a8b9d173110d458635b83f122c1303e60790571b0947b64fb917e9b2310b46c851eb94f6331a8ccc077233147a61099126a3cf378c6f050ab80f242aa8f2d0c5142d478e53e8cc6a3c3058416b8dbd1d93343476451df9dae3ba27cdc6271f3547161b591c4a3bb1dec27e51db821644a28ecce1f2155475e0b78d12a14b430421690a50dd1323626d8fa709d1338e6e78e3e9907320c67151bf94fe29ec85a91be985f30bc722508da11a45d25f4c6e90806199c5f48c8ca3ab3e343b18d4c99931d8c71f4f2b9e5633241585199836a04148cc51d399b23b928e8ca17239f28b48a651cd94b63b5a8e5c23d050e44fa8e4cd0d1a21353611e8d4ca2d701e48b58274a38f0dc402a8186a38b0d947a651c3910e3dcc442516386fa458a8e0ccc7192537ee0828dfaa37f42848984f2f95923cba8dec9f7236946ee5358a7ea3733f845f78fa0a36f43346d551b59bde381c8c4508185760dbc8404edb98f2340289bc9311db233b489b8eda9e0f1ddc74f4cdf8c4e3a725f6cbed213932661be83651d81402e123900aa26b3e7c89291349c6b38d43744bdb8b4e2f6c64c4d7d8dde05946be4ec5857e058c7624efd9dfa337a887d10f19bd3bfe77e8efe99d7443c77f4c83990633aa8a4d1491e0d46ce8a48a54a29b45245294c9f993e4532779cef3229944464be9110a297245c8a54ef79dee1bba8a0cf9f228142f63258ecf0cb6196413c86e700f242f2701ce030ddd456e8ad86e69e67179c7994fc1884a3f02889d1130df1359e19890110652359c6a25105a20a1bda869d0d30dd12f665e98bd89e872dd47a151b1857204241949016a03b056c80e51af9a6a19ba8c6d18d0ddd451e8a386f0a23f447c37a500f857a403a7d5c5a31f55412e82586ec998334cc6604e6b805a02f40a480351cd546b611e9040a357192c81c51a982d601340c24ec9809a3b228d3c23d05163e92830c40320c137c61b78e3e9ed704147b54edb9db637c288ec20b051a44728acc6bd22b142b612490aca257136c29e50ad9a1a42b48954ce992c633a28d2ca5b14c9468e1b790ad1c7d46865f58c669f5f3c5c7d7519f9f7a435a6cacd951c1539a673387171cd1339e673914aa29f28ac8a7518d8836156c8c6519d9a0236226f2d0751bc9466e44380c7110946660e581ae9c4f067c7134ef7a1b63bda8b9c885019245ca895c103225532b665690a09c07156c701519799ae2b8265fcdc1197d461e47286eb0dda23e47f99186a0b341648a75099942646228cad19500f242628cacf9f0102389a8c9c6f506ea0bec73a519192f644428c7cae922022baa8c6c4db0a8e3a928c5c91522954626514914ea30f3b946ca518582d205ac63251839c2600bc2d950fb8cb243ea8c0cf0f14fe429c85a9170a2ff25bc65c517d9b2a24ea6b0cd951db938d61fc8e349c2b38546b0517b9452453c5275179993a31ec83c513398f6378267ad075164633d2678ccf1127625dc4a2908d129a44ca8bbca65214545d64bb8cf099eb2b845788d5f19e945ce0658702a1f306ec87c50b3a16606ba8b8cf1720ea3ebe7d78f109bf706c40b28dfaa1f7346487d516f877a16d28b6cae918422baa79fc03700ea3cfa646d0db18ce0f2c646516ba0463432895c16d225545a60df829921f1459e6338f3d87fe3cf289dd13b0de945961488eaea2c70d9475f4edf99de3b7a8b0c6271d21390e72186e8a2bf1be411e9112a2bb0384746515b877611c468451599a62435a8abcdcd1a1145562bf8dd49bf7072c6fd4db79a160fbc6db5141883610948a051538bca37128a8c65d0c9a09da799c5771e65451e1f9914698ff19642bf85b2a033303c68c5071a19641c271acbe317c2373471a8771203132764ac912d12b544a606e8e8c9f1b1be411e8f8ca1f7)) (q (ReplayFast.packedGroup 6 0x490412382492445447676986e90dea4474149857f1a8942a632c90a8992f404472d52419aae1ba410d82a504e6021482b900b2445355e1648d569f17086c7a98d0e9aaf355c64d8f8b0436355c92083451aee3b9c1a2821b0dea489c64b86e70a96106c8ad86f3244a415c6ad90bf0d7a373c1b890cb22ae0ed467e8c6b17c2124c2bb8e53184a475c7f8d09d20c133f667e8ff11d9e09f28abc6e70836152c6a891569f17086c7c582470492488a7c5cd5720ae467e3798d5b0d7a086c7a983451aee044c201919e9aaf0d1410d8d571f161b9c91482470492488a7c5c21b1aae3e2c1a28f07248248941b78e59048e09249114e598de6086c7d68e051ab6451471f8ecf0d7a4494830855b0806309c72c92371c9610a421585190ae6342c6338c1517f1355e1a2821b1e0e490491286f50afe355c1a2821b21d63b9c6bb4d578dce152c20d86590782355c2d88d7702123b9c6a890bf1b9a373c1b88c44a1d71bcc1a2821b1e0e49047d68e051ab63b3c35e86f30ab6100c86b90cd21d61bd42bf9237224a14a4671901f245a31028ebcf4323ae4882920d2410496086c82b834524520dbc3738e3f1c0a05ac3798ecf204a100c86b8fbd24454906125821b24821bcc6ad86bd0bce0d1491290570ab6100c7e190451aee044c8cf86e70a96106c7168fab2139467e7028d0f1d9e467c7bd524184360d1492086f50afe092c6ad922718861bcc201855b04360d146bb81130dea15fc35e85e7244e092c82b8e051d9e435c7de92211ef636e47d2818f05262f4484e85290772333c61d85b298871b9c32c83c11a892f468308c1d245d490637a857f0496086c920913f1f5a196c37383c117a14906379824b1ab6179c9208fab2139490637986bd0806092c10d8345244a49043738e051d9e435c866855b21d63414613824b0436415c7a186f30806156c37a857f0bce0d149138e051d9e435c6218ce302d6488a8abc6e70a96455a920c55b0a96106c7e18e2c9c6338c43bf8e2ea47f19641e08d44a0af415c37c523d81e241b291dc15118d148d618683070e05369e3108d0b077e369a652c5a91949321e1c381d3190d37660758d009cb33b3c152907ea3ff04548ff8f589fc70744691507d886641f2801cadb1a92400a91ccc911af135062168d409e0f404472d4d6f9ade342c7834d4189b6156c7ac516799fe459a910c1192441415e10d9056996f322c65b4c37899a334a82bd05705820d1461b87511cb530de61b8bb51a8130de61b86e920ae0b0491c864b06de38fc0b5803d1aa60d14152922317663f8c3b78bd0a473415c1608c371aa648e437482c11f5a2ed41249222a4731b9c1e0865917a30d146a290111cb5415e10d9056a2c70b248b14ccd989239426a0c2c90492488a82bd057176a092416492229ec705a47b14f879fb2462a61fc5591c8d467657c8d5e976f0eec6848bfd208d415e164821b186e1ba482b83450dea489c5db8d530cb20f046a24da79b4e374282bc03d068a0a946bb8e5b022608941148239176647625dbcbb70dcd369627a878909ed3f8e11c85a10bc616ea6dcc16b1b71371e1bf837d1b8d2ede61b86e91f5a3c546ad86f5007a354c1a2821b054a42ac9138bb70ca60a349018d530de61af47f1865f0de6179437480791d32435c3138d311c8236246518d0118f2369432190569fc71bcc2f286e900f2191431d8fe31d32435c6858d3118f246727d6c21b1f5930de1a28c370dce30fc9148bb50582086c1249222a4530dbc160841b0a9642fe71f8e210ab642fa61fcc3f176a0924164821b244530fe37a8c370dce354c61f864d245216941068f86a0e3368c7c35229986e30fc1a286f30bca1b9c326841b0a96456c2ad84030dea354c16492271ab642fc35e83832452338c9169070987f0b2461f50bfa46232446bb4c3f9ab60d1410d86f5244e30dc373841b0a96456c6a98c490706430c379855b080648c49148e3f19c60dac9168d0b187e3c742f390bf1d9e09f41148e5aa17f1bcc201855b04361b9c1a290d7217e045418e8229227e17346a050bf8ab61b9c20d854b1c5a42741da8d090b0e373261fc6f5244e1b9c6a991070cb20f041f785b118d631ec61f90bf1d9e333413e829d066a396c6c08bd0a45b48b437a5231a24a05947164c37843630dc16092310492091c9115231986e0dbc16092310de6356c8a28e3f0d7a44941a2821b0582381476786f30806435c866906119160bd416f8e5a986f0b2410d8c370492091c9114e5797ee408472b4c37859248c410d86f30806356c70286bd1d9e0a9486b8c37051a3e947cf85cd19a130de918821b0de60b246ad86bd0806381476790d7054a0e0c1a286f5244e156c6a98c372462086c70282a50de60b246ad86bd08063b3c86b90cd07060d1437a92270ab6354c91c912520c2322c17a922f091a307472c8db10bee37641df92349bb340ac2e68dd8a47348c410d86f30bce0b246ad86bd1c0a3b3c15283831aa638fc91992390856436c84e8c1d20c148e6379840321ae17346684c379c9648dc89284e319c63ea4685922d892648b47224fa9877e3ea480f8fa1186e436a91bce4b0de641fc6138f9f1a163e941df8fa9052616c291acfa90b6148be7d58cfe98871bd46d88eb3091a310c86d901f245d48ce37a8ca1091a3eac67f522f980e31aa918c2c90436) (q (ReplayFast.packedGroup 6 0x458c37c4cd199a21ba28aec2d322b933ce67986f69a9b353437c51d5a3aa1be2852c425214945868b086f0a3d347a437b4c9999321be2906d20d0d41359637c8d651d7947768ee84fa9e5f328c7974eb59d6a1bc2718ce310dd1425e84b86eea25b143c8965217a42e1bba840d0810df13cf62f48f3c97b72f5c5ed502fa05e3b2a644cc8914e1472e10991ca96fb2dfc5be9000989b48ec7004be997d2319a6f2c6f515963792733ce131cfd39c62f18e709c4739cc7118e669b8f1bdc6bb873f1cb547666638a7b14fa38345238ed69caf395c37851d7a442360a731c5a51cc5308637c91851f19468679c90e69837306c8d050d985120a0486c4dc39d9e199c6e18278991329cc7e58c889897312c74d4baf82121baa711ce23175d395e0f68eb6973b1bac245903ca09b1bc4145804f1dee41347448b9d20913bde378828b009e3ada841c1e921bd44d63b685b6a06b07bc73a4e6f996e1cf473752359fc22f9c7d04e339c66030c2364d3f8dee044c16b8ca8974f1bdc19382c11ea142de85b8c64975b2bc45709075216a46945404dad8d3636b2731d0111cc52e8e5d18183175a2e9c69f4ccb82ca0dc45d54d579aae3af28f3ced523ce33b25c4c081234d3d160f390de9eff1bcc32f8d7e9753410c8005069a0d235c25d1cba3175234fa7a0c6ed1e8231a40758df89d671b9c0a28f411a02014c8264c87809e4132670c5a122053fae49c89531fd548be1f986590c25480e5788d5f240547de37b8109065247da855c28b21553ea637c836f057638fa91bc6f7067a0b2470b4e119bea3cca7d2c6f70596360285cc5e1217139a673486eaa0bb013482e4c1785520a8486c4e7998ca3ce473c4ee38dd221c48148ee298df1b9c32c8da89d8b1bdc15c8ec51e72304a5ddc5071e69456637b82b9067a3992900c9f72401480e7778eed190548ee16486f6a05f0a4c817506f859241ba800c90b121a1bb4800923a9e5f34c422e8e409f83086c7e04e3d8dde06cc0ad8e3ca007400c7978aee9f731bcc6138fb8a25710b4895519f8d2e481a7a9c21b1ea53aa6373865907823aa28d5c5a12355459619281bf22c94176071905c9ea73d4c37c4f8b8cba44fa730ce0107060b7475f4e2b9f563d0e2c4909ca0af12446464f539ea60d146bc8f5320ae3d0a7c0c4251b3d32de6518cb69aaf1af43794f43858204647738f42a257156c8954c418cc231027a9cf530df131b60b08944a46735a47844f539ea61b9c91982c918da355c1a28f810f12367c6bb4f81868a4894636854b1aae3e047154c6d868a3e7c20d84250dd245041528ee7049209dc6bb8dbd18da08c47304f539ea61ba49198f3f1f1632965bb8b7b19493e2e1468d0d21553f0e8c290dca017075c7144f53859248cc7a986f32016355c325842d0cc23f0c2d48648a017415c8058f8b16ee488a7c5cf7b1f15310680f8c409ea748cc7a9828d0de6415c12585e504ea01f46de919e994b0b5c9115233a4661bd434b857f0dce19641e08d449f2b30c48ee8f94a4671be416486f90de61bd434b92330c9615fc6529057068a402c7e186e900f2480c6bb92231dce197c8ac4fc3a0ae402c1a292250bca192c37a86970afe355c21686610c923f0c6bb92230b4e2eec7738c6f19c6319c60b8e02a46748cc37c4bd19ef609d2919c2c9068a48cc0b08d131dce35da919c2c9068a48cc7d68ee71aed48ce82b82c920161bcc37a86970afe1ba4201855b24662f446c392231dce01f46ad8e0519c63e9435e8ecf1c2248b491b91591a16138c7d44bd182d6488a919c6e90de648cc164824b1ab61af45e884e3245d2f465e886e8a467415c164900b068a48cc16486f50d2e15fc1a28ce1190e3f5470081611b623acc1b58f7f1a2634cc77382491e8a3d547bd8b891996440491a81b7206948ce9198fad1dce35da919c6e90ab61bcc20190570592402c37a86970afe48cc89a8d8724463b9c03e8e051f4a338c7678e111b62420c8ac8d0b091a3ea289ad0570592402c0b59222a4671ba42ad86f30806415c164900b18921bd434b8d57068a092c2f38d5b1c0a1af476790d7219a48cc892816502d6461489a90611dee488401d8b89191630547a782f51cae375a919c6e91c7e1bcc37a857f2465395e72b8c209ca7151424b8e529da70fc464650778ab2334a75ac5e50d5e189475a4f438df23d0c89c524191f224026abc6f90592355c10d87810c8618e4319863f068a325c92092250dce152c6bb810920ee326c7698ee70226396c37991d7007a0a9470f91d9044e0a0c11c90cd1ab6371c86686f31ab61af420190d69b8f1af486b8d311c8207146e351d7868a489437a8d77192e415c8eb8c4c9da7415c80550778dce441c1e0907707de35446e8900d21c949066ab821b0c7218cc1a28c971aee490476992231dce42ac1468079208a44742bf920322b1447689c86f4a2b31bcc6ad91591b713b4e82b900a9b4f18946d3524184360d146bb92410dea3b9c8229057201644e68c28df0a483355c10d83451aee3b9c64b92250c7e18e482b91d7189b1bcc37481090f021b0c360855b080638e480f8d5b0d7a392c83f8c410c4a14542498e53099a31326abcd570dd20a9410d834524820b0416a82d70dea387c89c82771dce343434b8e791da64474373915122b608c4730515b8dea15fc6a252418436) (ReplayFast.packedGroup 6 0x14c0504de58dd221c48148de697db327c4988cdb127a3bea5d7cf53175d30266048f509db33b645f64fc595963c2c8538fc51bc9353e6a786f29f7734c48618d9aa1e743cc3754e9f8dce3cec7564c058c4e30146cd4e6f8dda328c6458e6ea1eb43d474f4c3b98763eea834ccbb1d9e41a2687c2131a1d431e8638f10a0bb2de45b8918520b939b67368d671cd12e5668c8b95200d442680883292212351282dc5b70b6a354c82d4e29868638a2867cd29219d49ce7fb90ff1f9d40d681a86f49d1f2efc74751558d6e4552746c0db01d20b5c746527188061984724526f8652042470b51cd948e34a48e64c878dce3dec6434c3b9876173a936c3f10a02189c75050df8572087c0f590dea4d71b9c1e08c0aa4d32ba4575868f061e31dc3758ff30dd946e62f091b899fb0cf467e51438a8e0fcc8a14cef86e20b241af514fa312453c84a8ceea14333b45becb7d21fe45e292ec6f124ba4612859cb7916ee42ca787cadb14d23c3c54090a7216a44c483a90a11f5e29ec7fa8e24a173196485c52678d2e3eca74dc4031d35499654390a0a4c73674379520f8dee04248ad4c5d98ba483c69e4eaf86f206ec1448eae97a7084c18e512985ae44a284fc6ef084a427a5ebc6eb17ae2f4c34b83b9217d49861258e3ea4bf1bdc37c81611a25480e83a9202a4bb0a5472b5023817a00b40504b9397261bba920d241231541de7f591909a233d2c68851dda3ba157483b4ba1866e0ce43814f038a8615443824f6385a63d8a5e8c28b17a13afe1b782bb1d7d3c067808f03212a285a636c96718da2542772cce51dc938867108fbea30f461c5d086eb1b021bb28c3c16b02d23ce437b4f358806199c2364b878a8e0fcc35b921098bb177c2ee8c5d170e3cd28b7c4ff1a2a45ba6f1cde31fce401a678c21f04424612921d0c32485401e68c916fa2de401a92dc23d1ab92e863758ba124b62dc43768ce719e2461c66c8ce510de21648118f390ded48a685c85e1077a48a292dc6f705aa461292ccf391c09495e480918aa4ab0a345e85253a32205944b74cf182ca05844b78cf0a4a308447494e978de2361432d8e96a49f1bc42f28d84a49b197c2c48e48a49725444b352498d121a343825247a33645e284cca0b1c0e426263bd0ff18ed49161f984509c9b1b047265243991606348304e239c461baa61dcbf50bb13106374855b08063102667c6f70676333a6c3c6f70436361a667c21b1aed309e2ad8403184d3a0e0678e8298871be41c18d64a393472437c4fbd8af631aa72bc6f100aa0dc472b4d2d8cb234b2622c6eb1ece44ce34b849720792e065c08ff7226640026e6c3e91d5543ae37584b51739388e1e08e50a2af430c75f4c378bd637c268fcd1f186d31be37386eb0a960f046378659247e34bc2bc8f6722ad2e665cc8e229cb31a5c7224df79bee0c141858f4c9f93371c7e48d769f0304547c086eea4531e342da51b7a36e175a612c497217d33f615c8e16a4072b8478c920298a3173c62885d69ba703845bd918506de2e62795c6e90cce334289ed18505aa356a90ec6f7042648727fec28b1ff93d963738f850aa60fcc3be8ea8a43b1bdc193921c9b472f4c6d18f649c731ba420186610ab610b471c4c779fee31dc8004b9382ca2e4a60ac2a91e9930e6379858721ad366e6cd86f29e23389463a8c889ed71bcc68585870bca3dfa665c0551995358e37c823d0df232bc6b14f999f323eda858c10d21620ca48ac50b18df20b2485882491ed63d8c79c4f6b821a360a65ad1f11bf7088481150b1a16237ec37450b1821a1bd491b90b10de215fc1648cb51ed614ac0b28ce31e220b2461c82c9182a44f261ccdb1183a356c37990c320c13c4686d8f11059230e46ad86f321863caa788c6f317123cca795c4030cce392289ec6f31aae418265ac10d0dea32d437486f921621bc412592370afe10ac1648f6b0a5605946ad8ce30de6430c8308cff183a44f265accb50dce3c5437c4cb58df2106c6fd86e8971316946c15237a02248da816c6f9195e33225cac78d0b7142c637c90b11f3e1be45ca823d05923dac08681b5205a2e2410f822123e232bc37481af083607347b18cb5234142c6373841b1bf61ba25cac42d084a1ba478a86e69f2f0ca48ac4f6b9f3e3daa65ac24902e61b9c1458cb5009e3e5c5ca90b11d2a2f147954d1b9a6a3d427efc5e11fbd39fe32592069e3b1bdc10d8fbe9d2f3a5c78e8cb11cfd44368868d1a975b293c5358f0f214e3c5c5d68f10a39b473453e511d843644727b2c4b71ec9332637c8cc91ba5481632c83c10d2e4812865cd07174d342637386eb0782168437384250dd6152c6378f670dce19646058d511ba2346468485790b7942fe3758f671ca134266848c0b21c9411637b821d2089393632c86b10d2a1544726515b8dee0cf41648e64a2a33b9c6c1511d847a42aa679c21319e544d689a85baa02f042480b4df19be21be2765c41b07de196423783c10a96114264fcc9f12163bcc82988e511c61d144864da79b4e1baa826d04d0dcd398673086f8a2af455c3754bb7976e1baa6b7cd6f0de140567e690149cf3488473c5139a2721be28d1d1a30df12f865f086eaa447488c37b521197ca48425ddc5a10b4a09ca6e1c65f1b85317662e8bba9fc73f8c3764f9598523e52652cca50ded46ae2f291aaa2c7))))) (q (q (q (ReplayFast.packedGroup 6 0x35945c88d711c822f148858ebb06fa36ec73250d9867a1be4805814b028e0b2411e9007227e0cbc140906322163aea94fc21b253d40266e686f70df21bd489181091ede40226b2c6f9047a359471f837d06d2436460b4dcd8de6328c6e086eb07821bdc6e686f10cb2445437a8f8b0a3e14745f584b5190a3e149228cff1866115c3748079018635c465d8d311d9e0ae45ec8f571ece37d46a1858921ae3a7462c8cd29f171bcc6e686f1222a1bd432c86eb0a8e1be47c58bf317e243cc20f848b19362e346fa90b89f171bcc6e686f1222a1bd437b86f905822c8c5658e0d148a3e2c50588f9229a238c8e98e0714b649d4480918b1a8e10942908a8712de35bc37588f91b46336c7e88ff71a922be464d917d13ee2b6c65c4d6f9ade31c487590111ea2087c1108d0d2271351e3798dcd0de2445437a86f70df20b0437583c11946151c6e08f85248a115c3748079018632ec6a386f905821bac1e08d5120223d4410f822104ce44e26a3cd0b1a8e40447a8821f0442099c89c4d479946115c6e086e900f2030c65d8ecf1ae234c43798dcd0de2445437a86f70df20b0432c86eb0782326c3798d4721ae3a7486185eb1ab535be21186f10cb22e3467f85731add37366e686f8997b46248d94dcd8dee3e2c50588f9229a1bac1e08a5b0de6336c93a89012316368c77d8547047a2be45918dcd1f3e109420f85210a3a32f4543896f1d1627dc37a8ceb2226448c73492ab0dee151c74586f5058240447b78f50a55743ac9558d51171a37d47128d2d148e4ab26e6c6f70dd63734624821f04424a6a6e6c6f70a8e3a2c37a82c1224637348088f6f1ea1373611e86f70a8e3a2c37a82c10ab61ba46e68c9b22463e2c6b990c306da1bac1e092ab1aa233c411e83c10a8e32cc69d8d4707821bcc2a38d3b206235542d98d9718763edc6a98fb50bca0ff488c8e8699670f0439880791966365a6e6c6eb0782151c2d285a11ea244fc808865d051643ac6e65119a4c644627c5c6f90b96171437585470dee086c7a98f8b194a1bc411e834504360f0488282c119360db408c8f070b6a44d432e8d3b1966354c11b8eb7171e42da7c5c6f518923a2a60bcc1704f145068a08f8aa0170dfc154900a9d5727fc93c4f8b9f163aaa5c0d17d17023b82956d19120a2445c6b48fc5239e287c2f18a20a2cf0f2c8b352ab97e62fbc6e852a9921624340ac91729b2b45f46ca52a789de13c47244e5597e62fbc72a514d90e2117c4375279a4f24532922c659248937366e68df4a17315cc85c4bad948e2eb2952cd511b2d3a2e74586ea9bfb1bdc1648dfc9d17125c8a54cc58dee412c60650098dee0b048044bf197e22fbc92251279a0e449a901ca5114d2480a70ace1515f23312857c549215d47063798a5b1c1a299453f8a7b2381477e3798a5b1c1a477a6c9cd931ff5418e1bf837d0e05480e69490cf1502331c7899202a07f015481f4e879d0e418c74586e7196219742a38eaaa5471b9c6558e811d3e384c90352a19cd224c47f5529f8dee0d146e34ca58dee086c652529d93fe49da922c54724894a6e37c918523a9361689291d4a08341848929122a17b1bac2a28bf921360fc46464e599cb21bd26c5cf39236148be379922f1d32362c3738ecf0cbe42f437490411b094a668ae8f3923ad4a5e8089158a52b3e7c13a4f4b96e63d2c7664d97a4d6365a6f7ca011bdd47365f785b6a2770ca489d50cfa19e4732949c2f10ec60bd27b4d09725223da2870c55b21c14a4608d86ec9b6b1ba420d8db49cdf13e473784f6a3fb084c8fe4de7a052379c8c59191242a494c4b7894d2332238c770528f86622f4a946d20b212a452267dc07d19f545368e7914d212b42545094cb789f232dc6d2514b8dd61a5c7114c0d8dee3ce46c14daf8dce0a2c6d74e27a24a328c7134c03980630346d24ce599ca452c47c8ee4a5173b3c13b52818de6100c9404d4f9a9e31aa7fec0551ff94a266ca8ffb22ea4a1e6c9927ca0933a245c59048a317462c7ec8cd8a50b35847ec8edc99bf1bcc1fd8cde984b3d446c08c13202230943774d3f8dee0cf469f528399ee33ba729ce530dd533be1c1816119dd4a06379866721ad49fe2bf864b0b7549f64a28d60a4f7253490a4e119c22319a66cccd9229623e48e951478de244562bf86b7222a451a83bcef520ed45be280916e9bcf49d46f3514d945e45328d9ca2f2365452651791489e0328b48d950c5a18a3c0293cd0c5143141468288f00a4ef414450c511192ca44428bac96522e9327e64f893c9b47327c49f4cdb993e336a779cef31279318e779893e9c173bcc66d4cd599aa382a76eccd51db93b8666a893a99cb33947704ef199ca3bc266cccd91dc1310662086f2a3ff046c8ff4c5b98be316c6318d3d0b423f32643cb79190d344668886f89d373b3c74d50cba1961bda89ed13d0df12ede5db86e6980b30143795109864e44228aad1550de13a360898e8ca4e349c4379526fa4de1bda859c173216533f667e86f6a253042c894524d8be2493275fcebf0df141ce35990729ed72f947b54cf399e61bda5eacbd51b4536366c686e8a4db0ff49364dd396e6374a856c6f9215a3442887c6f30c4616146bf50398b4240e28f7c21323dd30963758545184941de77d9077221d49d666c8ef0a00f0b2480b4e69928a383c9254d678176) (ReplayFast.packedGroup 6 0x49e485a8a451926496c7d74fad8de23dbc87350018dee33cc7b78d829f0f3e1c6724c47988e40028f7ccf31bba1bdc6a08f6f1b0537766ee816119e5377637486f719e61b9c6ee91ef068a3eb410d83531dce35da8f7c6e719e61ba46ee91ef1c0e216c77888711bca462c6318e691c163bec9298efd13ee41445059117241601e48148af90dee42cc4b78b9f19e61bdc1648f6f1b012e7e4718ee1211a27fc509918923662e7c3788f6f21cd2e7e4fb89ff00f22a1c3798e0d1e162c8c93c8a451ede439a8f7c0790dee47bc5cf8dfe9bbb377467986e7237e1a5c37884970a8a1ba437b8ccd0dee0cf41648ddd0de246fc3748dc10212483c6c08125023a048c6fc80ef20ad333603c81771ede3ff466650b38dee05c40ce8115039642cc60650578dce0a2c82b821f19f14976378816919ee49726eec6f3237e151437486f719e61b9c35b85e520fa37743738cf30dd246fc89386f71e7e1bcc83e85e50d6e197c24b85451bfa34fc164833d252243f45f98c8d02d646141f88d07219631cc6358c25244e16bc5f04ddd8d2e1684325857f17f6481c03c8f9b1bba384c63c8be5196205a40b581771d0239e468180c118e62dd412390df227a3d9c5f04bf397e62fbc5eb51278dee3cfc37b816902d636f489351bf8dd61bdc67981091ede360a7d3c1771ff941ce3279072a00f318c6369252a27b0cf480586e700f205ec0bb8f6f227a4a8c803837d017e36ea92dc2bb06da496c8128fa6a4f3296c93c8a4f14d247048df4f99984e3e627d7cfaf159241d28f9c50123e545c685a8b2322e13e9e6828c391f4d2f5e3758545208e32446fe50e1a1c21ba2947c33d05924a3a927c64b249d39be808915a99e71bcc707885b1de2382c67988e319ca318c77d86f71cde1bac7a98e07092e1a5c2a28a0b17ae395486c8a450afe1adc164833d15f21b9c70692351c2239bc86c8cf30dd6151424b86971caa1bdc6b28bf50ded35966b28ac910b63bc467988e319ca318c56d8e6f1c1a383c37584970d2e151437b8f531c0e282c5eb8e5521b229141648af91c161b9c6e08b2314b632fc35b857f1c8a136c2ad84030ee23e546258d0b1aae092c8b08d4e997f1ba44388cbf20520f447708f251cbe09241258ee722a209bc66291611bfa2a1c0e5903b23d9397e37b86eb1ea6381c505885b1de2238c6728c631c16296c59186970d6e15fc24b8e4515922b6c7068e0f05922be43738d571cbe17942f485e7150e47f47b389f7217a2f8c81d8f1522fd397e37586970d6e15fc24b8e4509b6151472f8c1f235e162491786231a163e9c646868918523e542fe91dd0a3e41ca72fce450dd615145f090bd1a16161c9174e119b621a147088c9b060212d472f89f71c02322c4a28e6905ea41b477f90cd14b6430c78292811ad21ba44388f091bce445c8e78a6914fe30b44ff8a132312293c8e08a6514f6331c59190bd22623dac9324c2d90b6339437390291dc2423478a896e97eb3ea48ae82491e724542679c6f309b639bc2bf86f7067a33cc90790110592371c2d28bf51e3a042493790d90d6e1b9c6e08c2d1cde15fc37b833d19e6483c80882c91b8e16945fa926f21b21adc7f98383194e348491e916120113fce42d8ef11c16383c4a28ef915b639bc706857f0dee0cf4679920f20220b246e385a517ea3c74703926f159227dc197832314163fcc86c8a450d6e2be43738dc11646296c7878d33092a125c2478677243e342c4728aeb1aae3af47488ce506fa0dfc63191c31cd23bfc7828d691e124734374887123323b846f3896f222e35ec84691cf140246d490092029e1f1bdc1648e6f0afe0cf4679920f2022371c2d28bf5043e0cbc191926f21b21b9c6e08f0f11ca048c0908d23243e3d843748ebd1ef63ce4805837d009a3d349514f0f8dce06e486c8a451e3a381c505885b1de2382c70789451df21bdc19e8cf313ee33946318e691dfe3c146b482c914b62c8c9378ac91b8e169490790111cde15fc35b8af90dce348c374887100f240a48cc8de71dc225bc88b908d239e27fc5099189149e29947878a870c96179479882651a4930b66d88c2d1e6634cc2478d0b22ce487c74886e91aae38445f38fa11fc6170c8dc4d6587060b2419e8ca722c215fc35b8d21247a4026866902b1eea342c6358d191d614736871928097eb2fd48e64d23a0221adc2bf8e4509b60b246e0855b0ee23e546258d0b1aae092c90f826d023e3a5a86cc6f705923e32737d1d50de1312e2ad8403184e3e74635857b0b0e312c72251a79f3e469a91ac3ed1d22188c64651b9a3721adc6e08d0b1d22319c5f392351f6634541fe8e6e9d230fb42f48e90a43f415c90f4d7b928a23e476a50ab843642aa947c109251d415e1108f4e97cb2f745f29056a22b136c37b8f591bf941c637b85a50b3e37d47a88f6709164044194903c9d174a440848e8aa29f453c5274c458ca21bac62290eb0aea41c2825cee11fb245f2766c0dd1d99373626d8dcca3931be416491c89b9b3734379904b0de2445437a86f7065204248ac504b9b9a328c6e086f9047a1bdc084833d20960b246bd81470ab61ba480590d919461bdc6e681091b82348c2ad86e9067a1be4804923717120b24825823d0ca23594109826b04e23ce48b78f2f1c8232dc5c88d569acb1be41648d80a1b3436410f8f391c3e)) (q (ReplayFast.packedGroup 6 0x30967ac8b890df144568f791150dd2156c37984030cce136c612841b21a63e4421e8441172a13fc37c8d05059208f46ad4c25a3de1bcc6368f2b1f3e423c37c90e70442087c94d4f35970e106c7cf852d0a3231b479a828d04263e7c13a86f90426454279ac6f10afe1bcc3748667080638c479e86b70ab60cf426d86f905923cd42d2859f0f2637d45c48c971ea245446128d81091e394c5dd827517ee2f8c72a8c3517822f346858c6b0b0e3ac469c902b0d0e315c62986a31bd2135c5e4813102aa418c8364f358df20b24378857f0d6e1ba42ad84db0de63cd408492372286125472a51438dd2199c201855b0de238c45ff84db188e430c69391610bd6356a79ac57f0d6e156c379866709b61bac79a84970d2e39525ffcbff2285311e37484030cce3e746c78d2722872fdc7d04b878de21adc374855b0de6100c3338f2b21c23634636843b087a11045c391431a16311a88ac6e90ab6423c10991151f3e439c37c5115a22a1be28f7c6f923de47a40848b89246e1bcc62a8fad1e4647bc7038a0b13ee47a41648d81043e32d44b78e0f128a216c7788e0b1df233ac7828c55241e0cbc191833d15f204245c49237201601e48478a870de62c8c6bb8323043e04245c492371bf60cf48058079024604847b18f6f1f5e3434664804d238a4a8a6bbc8e519ca318c73491911aee461c7b181b919323ce47a6804d25453eb67d68c7f087a49b26bbce0d148a35a48e88f0b13ee27fc84c92789e4747a484791ad190f0a2c11e80791ec6468464380a91b71315637891e90592360410f8dfb253547a603c91e91d9e31542d29151177531563758545092e423c8f48ecf235a1bc435b91ef0d2e15fc68b8be30de6451c6368a450cce19943c88af91dc6342c7e78c6b1a3231547588fe10d8a1a1c3648f23241947a657c8e0f128a238c8298e0b1df247bc3758697092e15141648e0713ee282c19e8adb211e2a1c26d86f323d2100c2ad8d770d6e15fc7069033247e291442d8ce518c639a477f8f051ad2395479a85a5189245447c1913f14b62fe44b78f3b17c640ec635919118722c8c8e890c314d246cc8c04d77859201e484786f121ce088410f8c20a3d32be48f49033148a35da8f4d08f00f21bc4873821f044247a28c0cac923013cd62bf86b70dd61a5c24b85451a2e2f8c79a4e5588060b2427f8f951a0a39146ad8ebf1ede454279ac6eb0d2e125c2a286f31e6a395467983c11f653cd62ad8d2717f23de42968f349aef1bcc70691ef1c0e282c707894511c6414c7058ef913ee21c466c8c631cd23bfc78286eb0d2e15fc91f885b1bce445c90591d11e16423c5438b23185a3b4e4ff909924f13b8e59186eb0d2e15fc91f8e071416383c4a288e320a6382c77c89f710e233646318e691dfe3c147fb88f91dc52f8e5f18ed2a0670b2403c908f21ce088410f8c20a3d34a6c37851efa11e47f437c821322a1423e37c82c9211e086c66791511a822ebc8f786e8a11f0cf437c82c9211e371c8f486430c7e18cc81982650de61be408492370d6e15fc7cd91831f5a3d8c7af8f38a0671be4164908f067a371c10f822118421bc2847c6f30df218e43758697211e1bac34b86f30df20b2419e86430c7e18cc31c864700f240cc2018d410ab637f46bb82651f120cf437c82c91a8235dc10f822118413e2637891471f1239fc6368cb11c2638cc73d503380f2383c4a288e320a6382c77c86eb0d2e125c2a28e0714161bcc37c82c915f22c8c321863f0c6618e44388cd918c639a481986b70afe3e6c72c89f71cfe338485492731dfe3c147d38a4511f23b8a819c6f10df20b2419e864709b640cc7ac8d770442087c610508f8dd237fc6a08cf31bfa423a771ca5b10b627dc3798e0d11c6414c4388cd918c639a43758945185a3b8c8df89ff24f646f49009277251a42545278d29219e477c7858a6923822a0466391309cb31bac164833d04262e9c7e48e5921fa426a819c6f100f21bac34b84970a8a1be4164851f1ca23e9e7d38f8c9a3b37046ff4f71885a156c7b84e779cee34746458ca32065314e629920ca11f423c6224f798dd60efc7bc51bf8dd240a44388ed51e2a25ba724c4eb09da3922766c16d1d9937fe374842d19a149ee4a28e0f24f52eb67038a0b222e482c56d86f51a922b2c59189ff213242545d68e0d14b63f125cfd0111cc9494e42d8ce4a3a327dc5058e0723a1462e2ad841b170e38d487d4de58c9633828d9d1b30d2e396c2d291029f5f46147b08c649dc73fdc5c3917d10b63b8a92dc9ff21313eb65c390faa0e71b048394c478afa375287fcff721fe311a8d9c2e305b23aea84acf01212a46ca825c88708f222127c3ca0b23ca3e1a7ffc2db1ffd41665008a1320b137b67038dec987f14fc61f500192b6142c4ac4c6d99e61be27c3ce07239d47be85586f09bbb1bdc19e82b924dd33ce67981611bba1bdc67991250dce156c8f78f870436360c8d3cbaf1eb2469c3784f879c1e216c7788ddd11f224047c38c6319e631b470589451df2401c77e87710792282c8f7855b15f21bdc89286e70de640040d08113021204647ac8ee712de238c7cf845508b63b94687888710de412c4fb908d1c0e414488b920b141627dc4ff8a13222e381c8c491b30dce44945438fad15b627dc4ff84030ab638349368f0b2076296c5348b2314fe) (q (ReplayFast.packedGroup 6 0x2be47cc8ce510b61964765907124e649027ccca0b1c0e27dc7058e0f128a3be46758f0518c63e627efc6f923c21bd437b82b91eae377447190531c162be4374887119b2318c7ef8f1512dd3f7e77d8e0713ee282c37a8ceb1e0a42047cccd691cd246448e88f98a0831be437b91e10dea1bcc145823d1ae6457c26d91231b86430c8e790411fbe04548434fdfa39e156c3798c270dea377437c86f70dd6151494a8f591c5a2e2425a8fdf1986315c7908f290d921a9c3628c5f2419421e0b9817118194a5637c92950442087c8c251cf8df21bdc3748cf1227d3f165918e0f128a382c77c86f518c639a477f8f051ad23f148e79117200e3ea2847c6e9017a00d4834501786523ce480b4f9996462a1c52d8fc49fbf3f7c7cc51e1a3c21bda92dc9f724b547868f082c90df147868f0929f211e1ba48f0833d210e47bc37c8d211c02360486681090df22e243798667067a2e7c2bf86b70442087c7bb90ad194e310c7ba8cdf228e34646368ecca52b10b494a50878df247bc3788383210d47868f791e10df21bcc37591611dce45446fe8c4ca2b33b9c8ac51e18de247bc37c823d19dd3b3633385d6a11f1be48f7908f1d9a37ec8f04ecd9d9a36048474ecda11e47bc7668ec8a11f1be43758697211e15fc24b86b7247634d41608db0a47748ec375908f23de1bcc626915122c305846894c4d8d6e0cf4626838301e21a5c2bf85a51eee088410f8d17194e344c11e8d0d22c23d2c8158fff20c948ee91d86f300f2423c3758f53051a084c9458697092e15148f78f8f23de0b241c190869f1f0cf462491471a42394463690cd0b5a16ac2eb528b8cbe4a2a847c6f10df208f467791efa3de423c10d8baf1b061be2847c6f3211e47bc37c8f8f0dd2199c2ad84030d6e136c19e82c9225604242bf928f173e2e248c58c6d1c5e2ffc69381090dd2156c26d86f3092a3e547cb8e449a4f349c623847523e6430c35d86b9191641bc86685d718a234f46ed90aea2571bcc84791ef0df23e3c37486670ab6100c35b84db0dd644ac2a28497170e106c6368e2f0afe1a5c7bc8be317f2156c35b84db1caa1bca5fccd270b4a2e2462481151c8d3e3e50586f323de3834707894515b63e3c5228bf9021237ec2bf928f13ee451c7038b89246e216c6368ef11c163be488188e519ca318c7348eff1e0a35a48398a871e623e842f085e31cd649248b691610c4e0fc42f5915516463cec89f8a5b043e47c44b7919123a229a457c8ddd230149265fc86f309b647bc35b857f1f1e451c084923718da3cc42a48fa10bba14fc164833d1a321254924926f1c8949267ca855d24913e8680d8109251e2e2403c8fa10b76384c79d8e191cfa456c05f8109171237ec19e900b059201e4191832f1bee418c8db906d205e03bc6864f31a3de3e3c5fc857f251e04245c4923720e61bcc8a380791e6247bc5fc857f021248dc6fd80790d6e136c24a84ff242232c47b18d0d1ec604241648d811bba30347b78e451d0a355c61490ee9e633cc4936862707e242448aa8f6303723cec951924f22d53cc68f78f8f17f21bcc9478109171248dc2bf8d190b763cec7d08e13228e04247b18f5f1819493e0268f38a0e71adc26d86f30bca192c839924f1e6249fc60785df1a2a12548ee8c291bba43da881c6f31f1e2fe4947914718da042491b8b8923de15fc6fd80790d6e423c26d8545092e345c5f191030a8a042491b8b8923de37ec03c86b717ca32c47b181b91a1a4a8c7b1810905920cf46c0920f181a3dbc08e8e851aae34c40538e76a207440c6938d191a1631ac93387910cca40bc7f08eb10976091c627868b23e230fc6ed4bf99f1e291450586f323de383484784db1c1e251437588e30a8a414c7058ef9228e381c42d8ce518c639a45fc89f71dfe3c146b48f7d150e45f42d28b891892045457c921714b625bc4388f09232230b45918ed2a2fb3df48f78f8f17f21bcc8a38c6d0dd61a5c2bf84970a8a01e435b8d1717c645f48818d271a16499c79d8dc31c264a2c2f58249048e088474b81811f5d45f657c91ef1f1e2fe44fb86eb1e2a25bc47186f3228e216c6728ff711f23b948be908d13fe42647068a451c0e282c707894520a6382c77c8c631cd23bfc7828d69232247447858f7d150e2c8c93c4f7da3de3e3c5fc86eb211e1a5c52286b70de6179432585a11efa37946c88af91dc52fe63758697092e151403c86b70de60a341098c4917f22f8c7df85e50cbe39627dfd1fd251617ac72c4f8f851608f47c786f323de423c7df857f251e042491b8daf235a3eb46434daf80f2192c8d59183084a36ba7dfc2c900f247bc7df86eb092e151437986970afe0a2c11e8dc3059201e435b85e50c963e6c72c8fa71cfd3efe7df8221043e308272cc6eb0d2e15fc72c4f8f8b4a168489f51ef8df247bc37486f105923e3c2168f9f21ce087c110929a9f1f08f437986e9211e3cac6368f8f231944ae16486e9067a423c37592250442087c94d52258a8a136c912912b209e439a7dfd0e70df147be37c82c923de36048f786f10df21bac2a282c9067a489491384971ca201e47d351ef843e088494d86f0a11f423c8f78fbf0dd21be42ad84db0592469c6674fbf843601e41528d6b0de23d4c3758fbf0df147be84791ef0dd23cd48f786e90ab6423c26d9115184a16947cf90e70df1) (ReplayFast.packedGroup 6 0x430c80891091a5e15e430285fb1ece3aa46a88dd1180a43926b5c2a11ad5404e80986f6a54b1b9c37583c12549335649888e319ca24e43758cd519ba3fec821893125123fec64ecfe721fd367e37b8d9f2209412e498887119b224e44a2894d10b23bc47798feb0dd21b9c90a911120963b726f0c93110e2336449c894d0dd221646f08ffb22ea31ec64e919b1db9378666c893910b21b9c4a68ffb22ea40046f0511f9de63bea6b5c28104fd387e1528e1f1ad54186892816120c144ee37a82c10dd644ec88f8bbf0652038c1b78165021a06c45cc51e7926221647728d6123ce1b9a6dbcdb718d54a1e90a9287222137b66f68ed6a48f4164527504ba096491a8f3d1e717be3b6281dcff52076346491483bd1cc616c25d0c57f0d2e48fa765cad11d9536ee6dd8ba11cc937b65058deca0ff2b6c78d4de19bc23b72863d001218d3b664988ced248e3b62788d1e51e2132b637488712052335292dd25b19593f667ec8ce49be737cc94b51e1a3c22e4a812d02520fd4a5e77792969e03381c7804f119c0e482a8f1cadb23c6448478d8f1f19063bb46af8af115e62ba45758ff515be0c445678f111dd1316e5658c5aa3c31be48f086f520821bdc6e082c11a82360c10f822104de44e26e0d1e10dea451437c90410dee478437a8ddd0dd6151415c84db0dd2370465d86f72082391c85991e10dea377437590411cd21bdc26d8dc1190a15148ff855d1ae1391e6c1821f04de1ba401b91e10dea1bdc15c9138997732ec7238c49043e088413791389977478437a90411cd21bdc192831f067a1ba480582b9197639a485991e10dea37743758dc1190a410437b84db0a8a47fc2ae8fda997732ec6c14e698de642cc7068e070dee478437a8ddd0dd63d4c505887124ea238c66c8c631cd23bec64d89f71dfe3c1437489451c1e410415c84db1b8246ac212885b1bce445c905854520523b848af89ff213242547858c85067a402c57c85e51596399472d811502264a448ff8ee704d625bc79c8c3f0aba23e4797813312163b5476f8a5123763c4c52d8a6523d633d26e0c6f723c21bd482082b909b61e0436086c31b8235c47ed8ca31eb2360c10f822104de44e26e0c6f723c21bd419e82b91cca396c08c8ee7043e44e26b8d1e10dea37748208c9b0dee1ba415c80371ae241043758dc117aa42cc2d08fdd0dee4044379907d0a8a01e48f086f505720cf432f85e525223b9c09b8da71afe43342c4906f05ea319c16e90eb1cf233226b8cd83043e09bc89c4fdb8dee478437a8325063e0cf4374900b20820ae465d8d830dee40448f086f5064a0c7c19e86e920163774375854500f20ae482086f30cbe42cc2f292911dce369c7ed8d7f1e9a43346b88fbb1b560b7475d4cbb8dd201e4135826f19763f6c7a64f2f99461ba403c8f2f1c8632ec5c880bf0182355c6648d9b19023b4273cd0410de61bdc859865f0a8a17948f086f521860d446e28c791aa245740bb816b02f6384c7408e7921be340267acacb0dea2b6c6a48cf49c8f328c0e58e46a167478437a90b305721bda859d0b30dd61bdc08491e10dea0ca419e8e169fb33f6492b52979dda320a8afc6e9211a3c544b750b38de21be411e91e10dea0db482086f3057642cc37b8c9b22be136c6a090250ab6360c94b8c271f3a169410f82211b1e358c7b886330c7e30f493850b38df2478437a82bb0de208f4145836d0a8a410437986e900f21bdc89184db216642ac7ed90251b86168460a86f10df23dbc8914c159ea2360c13f831f064a47fc60a8ca31dee433474c86410c7e3da277bc6f71b060aec7a8833d0dd201e4378823d06da3d1c8eb8ef717220b7c6b8813705e93a663788e991fa641a48478d4b20d5316e5678c5a9a971bc402982611a9541ae6e085d71a3231e4634825f20d545c67848fc7214e45c26d3c6eb1b4e124468f90f299eb41d467a4c5b95961bd462d90051abe3bb46418d751a9241d27efcacf18b541068f090411fbe403c37a91458dee0cf415c91450df21bdc15c821f04423ddc8ac8d10a28b451472d500f8de2291437986f90dee1bd46ee86eb1ea6403c67e82b91eae0cf46bc85a51fba088410f92971c0e3eac4fb855b09b63cf45058e0d11c6414c57c8a871f3232bc52d8ebf0bce33fc2f58f67173a494c7e24ebf8806199c7dc90c31d7d403e37a86f71bba1bac7a981151f3139865058e071e093dde19e82b90df23ddc73051458dee0cf415c86f91c02454416e91449fbf478437a86f320821bc470686f7148a37743758f531fbd41068f086f50dee0ae4820900f0dee086c8228cfb2445410682086f709b60a2c8f086f51bba1bac2a2833d05721be4891836d047a473c2ad9225043e088481692951d4943a68748a7d225d3ba653d8ee899af335c78c4ecb99ae2b8a83ad0751e31316e83a8ae29df329ac5404f0d94d23c32705ce0b1df13bd677a8ef89df7382c77d4cdb99b63bea78fcb231e3d3bbe5918eee9ddb2c8c7764fc39f861be28ebd1d70ded33ee5bb8cfa987f136c61f4f9782123e5a5c0ccd917014a7e94f86f6a27744ec37a503fa07e1bc2630cc6118b545468a886f69d1b05a47464cd59dc23352757c32f1d5d44a60b49128a49b49343794f6b97be3daa5eac43517a93b866728ee09f3325bc3798f3d1c1a1bd437b82b91eae377447190530dd6)))) (q (q (ReplayFast.packedGroup 6 0x2df46ca4d93a2423c3266dcc9f19b536566ca8d9324fa45d26e9cdd318d1476652d91889fb33f1c8d28e0d1fb146268c491a514ca47626f7cdef229d491e5059246982737bc8a78a649fb3291c8bd4e219fde46728a4ca5b22913e0e37c8f830dee388410982c90dce3f6437486ed251e1bac60986ef0ab6106c2a58c491b0a38b27c1c6f70dda0cf437886f9059238841098f831c421bdc37c928f0dd6084c1648fd90dd21b9c377855b0836152c6248e2d224a138c27286f32192438c8a88d5725014676579919c9ddf2bc47774f0d95e2467278fcaf91e3d3bae57c8eeaa417482c7865149a2923c32784d20b1e113b867708e08a3134624528501ba03606cc7514e679cce1b9a6ddcdbb0ded4a1694286eca0170d1c8054e619dfa3982948d0771cc13f6637686f7067a388437c82c9195204247ec86f91c421bdc37382c919524a4490e91330de93f6642c8ef10dda23e47ec8c630dee0cf437c8dfd1c42472c16486e7126246c47f58ca91a7e042408a811925221bac47186ef12de33dc86e8fc320aa4a0c84f854b084a41dc8c8923102d607b483d92510422430c1bf837d128a156c8658a0b1cc243341768e5b10e237845648ae906420cb48f38f1123ca45cc82c8f01191e18fc37986f91bfa388437b91cb0cbe156c4388a5b0dce10942a58af915b621647e98f7f1c92256c8f18a4f148e180c88351e3a34a299478991e31e2e357c578912123d63f2c70690ff148e37b2801cadb15a22b7c57990031be537f637686f71c421be46fe8119067a34fc1648ba7042634349098e5a974f1bc437986f71c421be46fe8109022a1bbc37586e70a964a4432684250bca3dac1098ba70dea2edc6db8493229536de6db86f0a3cf2514471885923ce4aa4850529794b643a28edc2cd01de058c8ed4f1194163c42710c6ed1c421bcc94b86e7207a451c8a286f4a52f1bb437392970df208f437b8e21217e05b40b7874b207a151c6ae86f51d163032710c6e71c424a5c37986f90dee2be481e8fc1228e1bd437883f31c1e216477889451c1642fc4fb86ed11f2421c7cb8fd912de1bac471900719d634ac7b28ee520a22a1c4388b81211a2eb27e0c6f71f8233c437c823d1ae61bb481e8f47217d421e0d090869e8f0db4164817902d63dbc7a392989f831be43739297207a1bb485f85471d163dbc6c14cf1a07a1bb485f86f90dce4a5c2a386f51d1633c46c152978dde42fc0b286f89c43388494b86eb1f821bdc7a986ec9f831be485f81650ddd388637c8e21217d4a5e37b86e7207a1bb494b86ef217e44943788fc10df23c74605929f220a3d646e686eb0782151c10d834505823c1c8758ca5047a156c3748e1f228231cc1f48df4a53f1bc437c92971e3a1bac60586e70ca21bbc7e082c1078240f42a390bf224a086c3768345253e367c78386432019302e78e86f50df21b9c81e91332522361a78ecf1d0df14a5e37c8165217d357e6af92969c43388437b503d8dda40f460586f90dee0b2485f816b02d2168419e86e7084a19446068f6f02124a4464b86eb0a964a92605c6f70dda42fc37c8f6f23621b9c1648c0b0dda0cf437c82c9217e3dbc0b5903d23621b9c11e91d71b8e3d447e48c730dd640441e0854b1aa2411c711848d171a48c42ad86e9227e19746a28ea724d62ff2605c6f117423604375503da17e1bbc0b286f8a17f42fc37c529f8dee441494f821b068a4a443758f07092240f2806d00d181636646354df59ece319c6fa8f6ca17f1bdc85f8bf50dd942fe37990bf0dce1bd48ea9146a26744cc3754ef99a922b228d2d1a51df1323e52d8f0ca17f42fc37b82c90dda36047b182211a1a344c37b90bf191e3c7437681091ec60b246c082211a1a46c419e8b9f1bba2b242d28e0714162be44fb88591de224c488f8ef30dce25148ea86f1148a15fc32c8ba118fe338c89a8de311ca177c2ee924b19ca3bfc49c8f05129a35a490a91d10de6296c7068fbd21f640ec56d9171150e109475a91ab1c9a17943618da11b663c0c69e84390ab231f46158c2e9f7b1bc43138fbc9fdb142c7f64c8fa17e1bbc37b8c8f021a02343768f63181942fe8ea86f10dd61b9c5d091b09a6f1bac34b8d451a6e15d485f5043a08632727dec3ef1ba92ff65fe8fbca14324c447189451dba1bac8509136a36346c437686f50dee0ae47ab51b18dea1bb48d88ddd0dd6404c2ad8c6f0dce1bac809841b0df21bdc8ae823d0a960aec6f8923102d632446064c6f8de231bc6d68cfd0ded404e37c82bb0dde05946f882491d8946c637b86ed0dea46c43799013180a296c7068e070dda1bac7a98a0b13ee21647788931223e3bcc4718ce51fd63bfc78286f52102412c88b920b1e1224e44a2894d0df20cf4374900b0dce0f0432c854b1b520dbc15c887115962be47548a4523a23f1c7898cfd20220c7c19291091a5e42fc6a985791a1234cc8c98e75150e45cc17e90b51dba47d462d8ce924b546c637c915d057246c480b821f0442092489c4cfd8df20ae467e8f5102323b9c10f9138980b1bd437686f10df2301437686e720261bd437882b90df208f41bd833d0dd60f042a5912302d63dbc6ae92391e0e39446999035253130168918f6f236140d637a8f479e8e0bb481a50138dda404c3744ea98dce1bac2a58659078236a437c82c1224608f47b78d5b1ea2) (ReplayFast.packedGroup 6 0x1bac52d8e0d13ee238c21684252236216c438905312623bcc37490291dc232b490a896f19aa3aac7e386410c7643f494e8e071df633ac8628f090c6a0b246f8816b1ede35244a28e0d1c0e47d44b78cd512621bbc4fb88e30dd61bb447c8f531ea2475c8508a0b1fba437c9008def1fce31dc69490e9192a47ac7654c138dea2b248cf857f077e43d456d8fe71fea304c70a50c7a4024622874ced721d2431c7744fe59fca1bbc8fa86f89fcb3f943764edb9db640da7f2cfe50de543e619790f89fcb3e0c5d281b902121be47f286f501c60ca41b782c121123a3c32f8dfb23ee34347468dd2a3ef1be47f286f50cbe37ec16091f722713f9637c8f831fca18fc31986390c8637ec8e38d1d1e9e39fc904844305923d6a904c1092412456a73fd1d50de13d6e7c68ce31eb53d3e37c8fe50c7237ec8e386431e9e3e0c37c810904ca3d8c8ea9237181a1bc473f8f5e9e9f1be40848d829a3b09bc8a84dfb9f0608846fd8d1d1e9d471e7b791c723093f9637c91f51f062e940dc8fe5212617942f986370c8217c43788055051638e47f285e51f0618f431890930de21be41458055179e0dc47448bbd1aa60a2c0dc807900aa408c37c8109067a48dc8c18d671e8138e63748e391bfe156c752843f1d063d7437886f923ea3e0c82a90c3175644948308c1b1c052eae37c86f106e201540dc90bb175601f48264ea5a12e3a945f5909c9fcb1be47f28f8302123d247b182c90b4248dc8128dfb1a1a356c1be90391ec63e0c6fd8d0d201601e494785a1067a06e432986510c963cdc37880551d5e0dc45e190671bee3d3482d8eb3064639c2812c6f90dd219842ad84030c92192c37891d5047a0dc489290249e933e0c21686e91bf6109432290c10df204247b192371e921be48ea929b1ede3e927a4c6f11cfe30346c182651e913f967f281610df13f967f2826f1a253f960848d830df13a3e37a832901c63a3c7f250f58de6342c87a8c6a9b9306cc6e45135a26a399a81fcbbd207d399e73385b6a38f3e943764e7f9c2600bc73f4c758b124a028fac6f71f0647840b281b3010247d463a86f1047a0dc414591c700aa332c8868bcf1736412263ac6ed18ea328c7c181650366020478a86e91726407408a90d50de6100c33382c9227630dc74e824b24c217a42f38d5718722e242bf90d10a4e138c5f450d18dd2100c86884f3184e31ac60390b121b61bac2468c1d19413a7661b913b1f06407478a86e905921bcc333840302ca045463a8ca31d3a3c5437486f30cce3e0c87e8c3722760b242018115172631d40b285270a56139427185171e560f2c871909d19be435c2bb8c6b1aae455c8a8915b1b9e088480891db17c13a767dc90c31aae092474e90cd20be303274ec6e905921bcc33384031f72455c6e78d57049243f466f8e9d18d6319c6388c0c98cf3e5463385771c55319e37484031726436c79583cb18ce38dc2ff8e2ba2b6303480890651ec130de7c1901d1e2a1ba416486f30cce100c5c98c75194605941b78c3722ae3ee4940852b09ca138c8718f2aa2773e0c8f0901d1e2a1ba416486f30cce100c5c98c751946059437a913b06de30dc8ab8fb91c564a0263acf8323c21bb45c98c75194605940d98f150dd21bcc20190211e2a3e0c3768b930dd242c433390e0a0430f243338f2b20422fdc297851b203e3ae46e886f51a6640441b782c11b7e39ca80fd01f17ee146c8234ca39f0605940d980811946435437651f58de647d478a86e907922f7c5ee86671afa04543764d7d9f06020478a86e91afa35646da51f5a3ea1bb437a82c123f21bd41248ec4a3eb1bb48fa8c910de23e0c8f08f15010206cc376811502ca435480e85a50442084c85486590dd6476c80d8e351cda066c09a8deb22523ce40268db903162e5c74a4e358b4a3244378821321521bac2bf86591f064784376901d1e2a1ba45c9841b010206cc08a8d591c6a059486a81c32036405468c85db18f239b409a91291e7201346dc8fed235147d608a8d82a3b7476c6864fed972e062a736ce6d0dd546a602691a903160d947f68198a037084c6488f831e2a1bb42d286f121521bac08a86e91726106c0408d590cb2037479c8db91a62363421e920922b5324616481651f193c567c186f71e2a1bb274fc6591d3d38a615483811c51490e92182f4974b47847c14ba397462e94648901aa4d32ba457592690d1e495c8fa908a97533bcc7f5924b1752495a82fc33d059a417a7f3d0011fce3f3a90ac931242a410c9435019a0323f32707cce51f4647844984e0b9c163bec70789311de53a0e0168e829d5b014405d8eac978701e41458eaca0bb0dbc82e4bcf8de20a2c81f4bcb97962f3c5e1507f858237c26c2c6f515923fd46c24fdf9592282c7c38fc7216a3fe48bd8a6521463f7c83f8f1f233a320a765cecb1926453a70acf131c2943267558ff91f8e45ec85a8a652191382656d8d491b09432685190c89c2b3c5c8f58e14a193324c8cb914f99ae453a6c2cf171c2b44848a7cf1f229d3bae7758e151905453e7868eed190545d6374842d188140ae66f902aa3f347e437c527d9742216a8f0d1e10dd9396e37b8321066e396a5e1cbc30e05454e32f9152a33b3bb48ce8adb1fdd47868f086f89b2b3fe44388ffb19b23e8a74dd1011c8936766ce8e9a982733b46094b7d9ff6)) (q (ReplayFast.packedGroup 6 0x3a2282ecba522ba41746c54d81859236047b18f389a8b1a5c6a24e059d9e197c7024d45877e35125b9cb7316ea08845e84d8d982236325b8cf8316e22ddc03e8d0e9f1b1bac0848e6ea4bb1be4378925d1f193c2678486f923ea25bc5d28b93126243047f286eb0b422b6c164833d0de6356c86183831ece31241098221043e086c7b78c21227238fc3788a450dea2b246e7864b1c1a46ac34b857f24fe3ad480c86c10d8634f424990010ab239142928f9498932e9437c8b931e12168419e86f31ece0b246ad838306fe0df4861865f15b647d44b7893121823f943758c491e0e3d4c37c82c91fca1bac19e8f0717263c242d086f31ece356c1c190c30cbe4304145837100aa4754892816b02d2310403c8bcf0c9630347a891d70232420c85b825d1aa608b468b923f1a8a37147098eda979f1be478490c117261bcc1648d5b21860e0c2d0833d1ece47548928c4100f23c245d286f9179e1684145837100aa3a245de8d5305923f94375833d1e0e47540b58e571bbe48845d99125172631243798f671ab60e0c8fa90c1204e40943198f511a8a384c7fe9037245606fc0db8e2d1796156c5e386e91bb24a4a812c6f923aa449402a837105160b248608fe50dd640946e48e271d5a2f0c5c58c6901562e8a7a9c6f1148a3d4c3258e0d1ed6360c7a881191fba0a348b48c9b1cb608d437a8ac90afe40048ba90f500f23d342f09205206d3f764b785a10cbe356c86186f9070625143788a450c9638347ee8a0b14b62b6c70388e320a624c47798efb0dd6354c11689f71a2e48fc6758dc51fce216c782924b1c1e48cc8c88ffb23a23fe47e3917b14ca47ac6498d851c120b945654fdd9416296c56d8e0711c6414c4988ef31df61bac4fb8fdd19d637147f38f05249648cc8c891d11f8e3f342bf86f5159635247d48e15224a29946138d9522f53f3637589f70de246ac36186c11c1a192c52286f91892356c1c189452186197c52d8adb0b42381c4b788e3247e3f34630885b0bba383c7fd8ff922f629948f58c931b0a38247d49139159644947498eb5219a317487892a71c5940064a28a5b11c6414c7798efb0dd640047fb84931fea492c8c88e612466495c7fd8f871f8e3854532924719da3584711911b1f5649c47a18c269c471bac2a58e22a4af1bac7fb88e320a63e8c47c9256a16f093c31490b7219a3dfa620c6e9184e3102910c6f923aa05ac8eb4e57979e395c116922117a53d9e37c82c923ea43047f286eb0c6218fc2f285f30be21bc45e78f67051601548ea8d53212e37248928f6f232a3c1c7fe922b045e16ca784c6f904de4542860d0c11e1244946568ec3085a10d484e86e90df2448c8b282c106de1bc46f88ec10de609bc13490c30dda49342c48d311b1202fc0608bdb1a360c7c8314ec3a1823c248928ec30dd932b6784912523aa1be48f0893123ea1bbc2168fe511c6109442d8cad20a63bcc43886e920523b8471e894522364a14888896f19aa336483b90c5086a3c2484e85230a262b2437a86410c8a18ec37586f1148a2b6c3798a5b221e16247068f331afe48cc3138e1d0dda3d4c7c38fc721362bac70a8a65248e23e476a509b8cea19dc84d4e3d9e12449471e842d1c761bb271ec6e90df238f47f286eb18c644743788f530dd9318e78486e91c7a14ac4b78fe511c6414c4388cd918c640a4212885b1dc246448f08cd51416479477d8efd218a1be48408a5b1f02381c4fb8ff9197a482c37584351802144c37a86351a6e0efc70986f3224a3fa4378823d24bd3fa67038e0d1f8e3fa41c18d4c9fd32b2437a8425218229148bd8a6524be098c81b8fe922da2b6c70a4f819e121be489282131a2645443764f099e12430c37c82c91ab609bc123824923ae1bb2784c6ed1e12084c7c08d830df13e0608a86ef085a1ba43238f810232044c784828d0426430437c916922a20b24805827f1ea2396c1508d5b06fa418c7a681c5036e32ac81b90a504564614026817f216e488472e81f9243146160e282c9230a2de47a290bb02ea486a8c2d1851c7d3c2637c86f31fca1bac78491e10de208f45e7828b06e201547448bbd0c8a18d46a98fcd0bb631dc4fb88e323ea1bbc21684252236216c438905312623bcc37490291dc232b490a896f19aa291c7558e07223a282c7fc917b234a178494e8efb19d643148a486410c76430456d8cef128a41e476e8ced240247646948c931dd60a2c70990371a0231e4635926307fa392a775c5b30d2e1bd45658d49224241d47868eeb11f22bb494b8fee9e133c240b08d1304de45443764f099e1209bc8a886ec9e1347d4377842d10e21ba481491e11262109442d8fe511c6251476e89f722361bac8298ef31dc232b490a896f19aa4a743798e0d1c0e3bec67590c514b63c2416486450c6a43046ad837d06fe43f47c6911d1ede282c6b58ff9197a3f648638f130c8a18d48608fe50dd6467c7fe81b718121bb2789cacb1e26454c703900119da48048c48e08a2a7454c7ee8f510dd9431e7038a5b1fb21bd4564857f1f623c4c56d8fe722a6361467690c6a1fb296c3798e0d13ee3f9447191f50dde10b4212911b0dd6216c438905323c224c477986e920523b84656921512de33545228eab1f8e251476e86410c7643f494e8e071df633ac8628f090c8a18d4609864523c21bcc8fa86ef1fca) (q (ReplayFast.packedGroup 6 0x2514690896f1b0632a410f822113ee45747038ceb0dea2b247829233214e327c5d0885b1de23f7c3768ba51b063dbc8b1833d0592385c7c18d8121f206e4124807d009a3af41bf812502423a047af8c6517620a146dd4fdf9dca2ea48c88fde993f2b245058bed13ee33ac7038f052466429c37a8ba51262327c47c894511ca339c82992a1232247447ef8fc724d242d483a912123c12ebe37691f50dde2ebc6c34f099e123e0a8f0c94523c224c45d491911416381c66d89f719d63c149198ac9214e3f7c78f92691e19348637986ed05920cf4690907f043e08848ae86f5207e1a5c7c6503f974a0b2419e8d2120fe087c1108f6f042645747c1903f0dea15fc5dc8d0d19c63d846dc8d311e7201347bd8d5719922e0c5bf918f13ee16944a290551416296c56d8b77148a24c494d8a87170a32247038c7b23ea25bc37791012526322c6d291791862393c0dc817d0dd6238c4ac90a920a63bd442d8ef319d633949258f051f4646449198ffb2191393e6988da50afe393c6358d0b180630446ea865b205e3a7c13c913521ae02a42df8e30a2f30b2419e8d21174a41fc7b78d0d1aae47d4377821f0442084c8ae8f83207e1bd42bf8bb919c63d846dc8d3122024a4c6458da51e7201347bd85a516fe41948bc81b918ca3e4c8964e4f8afe3e4a880cba505920cf4690907f043e08847b7821322ba3e0c81f86f50afe2ee46868ce31ec236e46988f39009a3dec664836b1ab60dfc6ab91630b4a2e0c5bf9101060641947278e4522f206e46328c19037215fc63d8b7f2152345c24984bd23f644b46358d0b240e3dcc6cd85f91d4130667c98c190592355c8fa86ef225a36946118d0b1982366c79385e70ce646ba7c9c5e11f26196c89a51799f062e9481f82c9067a348483f8213043e08848ae86f50afe2e0c5bf918f13ee16944a290551416296c56d8b77148a24c494d8a87170a322470391f512de1bac47190a91a2e414c42d91791de633949258fa3252246447fd923321913d8619e8b8316fe3d8407781131a664a4c7378e9a9a1b3e0c5d2903f05920cf4690907f0426087c110915d0dea15fc5c18b7f231e27dc2d2894520aa282c52d8adb16ee2914498929b150e2e146448e0723ea25bc7738d0d1cde3d8c37588e32152345c829885b22f23bcc672924b1f464a448c88ffb246643228aec2c922ba343489c4bb997722ba48668ba505920cf4690907f1ede084c4fb8221043e16944a290551416296c56d8b77148a3e0c81f893125362a1c5bf8b851912381c8fa896f0afe3804084905d1ec639bc5648f7b1a1a36e46ab8d312502435c438902f24ea2fec7798e0b22f2492c67591911e0a47449198fc7214e42d478b91211e1a3bba700cf83174a40fc164833d1a4241fc109857f17722ba44fb85a5128a41545058a5b15b62ddc522893125362a1c5bf8b851912381c8fa896f0dd6238c34b90a91a2e414c42d91791de633949258fa3252246447fd9233219134866908bb91c0141fe83f9151174a24c46e388e320a63bcc3758b8316fe463c4a290551416296c19e82c915b62ddc5228f83207e4a6c5438b851912381c8fa896f0dde356c86190291c0a489c63d855b18ea44fc94090cd18ea156c2018b8316fe0a3432d857f1f56351484e8ff11f72490c67f910105fa123460e8dd6a27f09d489f8d8b21c22dc466850298dd221c48148f3f227e33644fb8ba10cb63fac948857f10b646449198d4519aa3b748e891791ff141fe37a915120fe437c0b591d69ff33fe46768fc722f6480485a91771dae324c8cb8cd71e5a400a6e3c33d0592371a82acf83207e47d4377821b175e360a94dcf831e121bb25bbc6f716e73e0c5b98f090dd92dce11e8f8305162dcc5bb913f043e4a6a5bbc6e9047a3e0c5b9828b23ea1bbc1b8805516ee41548618cef19921bcc892816b1ede156c7638403184e49648d08d8b21c236346358c390b0e36725dacbb505aa08445bd8b75051a3c24686913f24a2356c37490cd21864a025dac2d5176a356c86182111c0a47d43778b7b16ea3d441148f091a1e44fc9478d8b0dd244940b08c27250243842ad8587180e31aa63acc750de531960c18749031536e66868db918c947ee74f91fa9d9f3b3c7eb8e1b8dd207440b080791c3607547144e1b9c360b247ea8383067a03c4836836b210a37dc6b68035006e31a474691c89faf199c37950a39ff245ec53290a31fae465c8648f1b1df2388478f4d4995961bd456d8d491b253b9647186eb19ca3b945be503f8de201541b8823d051640fa6cecd9d1d1143e67c1829121f1364e78b8d929b733e0c03e8db89b27364c78f4f3f9f063cfc8fe8f9f251d2df67d18b7c96ef2ddc11e837102d242ea82ed05d1f0536066c086f69ddf3bbc7764f1f9e3e3bb2947d28f1f05490e92182f89ddb3bb46414f9f82d234325f6c8f9174a2fb264fc8f9174a24c464f51e1a3c23e0a5b8c3cb213a36346138c6aa0ff41fc37c528f8df24a3c10991510dd94a3e94786eb0dda1be47848b7104260a348fa86ef23fa09d413e86e91f3e01fc7678fab1b7a497485d91a31d7a373c37a90c30afe1a5c3798d1321c2100c2ad9281187248b42c48c6b213a301a947c6f9251e1bb28bbd1770de5362e7cf80910ddd363637483f91b1a13e28bbca5b1c1a45da603c6e907f2301c27c503fa07e) (ReplayFast.packedGroup 3 0x1be437b8ba502c2360c6898ee70dd9360e3768d8305922e941c186ed1ab6091c12490810dea3f546e786f316e61bc40b08ca721da4334078923d1f061694109822104ce3d546e58ecf1c3648dc2bf90650dd63ec48154ba5974a2dcc3784ba58dda2e944988bed11f2251469091f512de3e0c7848a870de6296c7068baf16ee29146548ee702260424471905317524644730923323a2084c5da9254a3a31bac56d8a0b13ee47447038fc7216a324c8518d4924fa3b92654c6ed175e2b6c5bb8a45141647d43798e0d174a296c19e82c91e122a1c4988bed11f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404400000a000008040000000000004000080084000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404400000a000008040000000000004000080084000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404400000a000008040000000000004000080084000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 91, 103, 122, 174, 183, 205, 207, 230, 234, 242] 0x404400000a000008040000000000004000080084000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
